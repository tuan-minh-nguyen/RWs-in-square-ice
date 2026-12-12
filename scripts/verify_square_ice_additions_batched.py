#!/usr/bin/env python3
"""Run safe audit groups in shared Lean processes and all others unchanged.

The registry in ``verify_square_ice_additions.py`` also calls this driver. Only
imports, comments, options, ``#check``/``#print axioms``, ordinary one-token
``#print``, delimiter-balanced multiline ``#check``, and scoped
``open``/``namespace``/``section``/``variable``/``universe`` commands are
bundled. ``#print prefix/sig/eqns/equations`` and custom declarations or
elaborators remain independent. Options and scopes are section-scoped in the bundle, and
per-file outputs are recovered from explicit boundaries. Bundles that fail or
produce unexpected boundaries, and individual files whose output differs from
a supplied reference, are replayed as the original independent files. Use
``--reference-dir`` after a cache-free full verification to require every
recovered per-file log to be byte-identical to the reference.
"""
from pathlib import Path
import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
import re
import subprocess
from types import SimpleNamespace
import json

from square_ice_module_artifacts import (
    artifact_paths, complete_artifacts, generate_module_setup, is_module_source,
)
from square_ice_build_executor import BuildLock

ROOT = Path(__file__).resolve().parent.parent
REGISTRY = ROOT / "scripts" / "verify_square_ice_additions.py"


def audit_names(registry=REGISTRY):
    for node in ast.parse(registry.read_text()).body:
        if (isinstance(node, ast.Assign) and
                any(isinstance(t, ast.Name) and t.id == "AUDITS" for t in node.targets)):
            names = ast.literal_eval(node.value)
            if (not isinstance(names, list) or not names or
                    any(not isinstance(name, str) or not name.endswith(".lean")
                        or "/" in name or ".." in name for name in names)
                    or len(names) != len(set(names))):
                raise ValueError("invalid or duplicate audit name")
            return names
    raise RuntimeError(f"No AUDITS registry in {registry}")


_COMMENT_OR_STRING = re.compile(r'/-|--|"')


def code_only(source: str) -> str:
    """Blank nested block/line comments and strings, preserving positions."""
    out = []
    i = 0
    depth = 0
    string = False
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif string:
            char = source[i]
            out.append("\n" if char == "\n" else " ")
            if char == "\\" and i + 1 < len(source):
                out.append(" ")
                i += 2
                continue
            if char == '"':
                string = False
            i += 1
        elif source.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif source.startswith("--", i):
            while i < len(source) and source[i] != "\n":
                out.append(" ")
                i += 1
        elif source[i] == '"':
            string = True
            out.append(" ")
            i += 1
        else:
            # Copy ordinary code in one slice, stopping at the next delimiter.
            marker = _COMMENT_OR_STRING.search(source, i + 1)
            end = marker.start() if marker else len(source)
            out.append(source[i:end])
            i = end
    return "".join(out)


IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+\S+\s*$")
SET_OPTION = re.compile(r"^\s*set_option\b")
CHECK = re.compile(r"^\s*#check\b")
PRINT_AXIOMS = re.compile(r"^\s*#print\s+axioms\b")
PRINT_DECL = re.compile(
    r"^\s*#print\s+(?!axioms\b|prefix\b|sig\b|eqns\b|equations\b)\S+\s*$")
SCOPED = re.compile(
    r"^\s*(?:open\b|namespace\b|section\b|end\b|variable!?\s|universe\b|"
    r"noncomputable\s+section\b)")
DELIMITERS = {"(": ")", "[": "]", "{": "}"}
CLOSERS = {value: key for key, value in DELIMITERS.items()}


def delimiter_delta(line, stack):
    """Track only ()/[]/{} opened by one #check, in comment-stripped text."""
    for char in line:
        if char in DELIMITERS:
            stack.append(char)
        elif char in CLOSERS:
            if not stack or stack[-1] != CLOSERS[char]:
                return len(stack), False
            stack.pop()
    return len(stack), True


def audit_path(name, root=ROOT):
    return root / "tests" / "square_ice" / name


def log_name(name):
    return f"{name.removesuffix('.lean')}.log"


def original_batchable(lines):
    """Check the commands admitted by the original grouping rule."""
    for line in lines:
        if not line.strip() or IMPORT.match(line) or SET_OPTION.match(line):
            continue
        if CHECK.match(line) or PRINT_AXIOMS.match(line) or SCOPED.match(line):
            continue
        return False
    return True


def extended_batchable(lines):
    """Also allow ordinary #print and balanced multiline #check."""
    check_stack = None
    for line in lines:
        if check_stack is not None:
            depth, valid = delimiter_delta(line, check_stack)
            if not valid:
                return False
            if depth == 0:
                check_stack = None
            continue
        if not line.strip() or IMPORT.match(line) or SET_OPTION.match(line):
            continue
        if PRINT_AXIOMS.match(line) or SCOPED.match(line) or PRINT_DECL.match(line):
            continue
        if CHECK.match(line):
            candidate = []
            depth, valid = delimiter_delta(line, candidate)
            if not valid:
                return False
            if depth:
                check_stack = candidate
            continue
        return False
    return check_stack is None


def invoke(path, env, root=ROOT):
    proc = subprocess.run(["lean", str(path)], cwd=root, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return proc.returncode, proc.stdout


def prepare_audits(root, audits, batch_size, work):
    """Read each audit once, compile its local imports and plan Lean invocations."""
    # Validate the exact conversion to independent imports plus scoped sections.
    reference_simple, appended, complex_audits = [], [], []
    sources = {}
    import_lists = {}
    for name in audits:
        text = audit_path(name, root).read_text()
        code_lines = code_only(text).splitlines()
        originals = text.splitlines()
        if len(code_lines) != len(originals):
            raise ValueError(f"Line count changed when parsing {name}")
        if original_batchable(code_lines):
            reference_simple.append(name)
        elif extended_batchable(code_lines):
            appended.append(name)
        else:
            complex_audits.append(name)
        imports = []
        body = []
        for original, stripped in zip(originals, code_lines):
            if IMPORT.match(stripped):
                imports.append(stripped.strip())
            else:
                body.append(original)
        sources[name] = body
        import_lists[name] = imports

    bundles = [reference_simple[i:i + batch_size]
               for i in range(0, len(reference_simple), batch_size)]
    bundles.extend(appended[i:i + batch_size]
                   for i in range(0, len(appended), batch_size))
    items = [("bundle", index, names) for index, names in enumerate(bundles)]
    items.extend(("single", index, [name]) for index, name in enumerate(complex_audits))

    env = os.environ.copy()
    env["LEAN_PATH"] = (str(root / ".lake/build/lib/lean") + ":" +
                        env.get("LEAN_PATH", ""))

    # Build the local test modules imported by registered audits.
    local_import = re.compile(r'^\s*(?:public\s+)?import\s+(\S+)\s*$')
    production_sources = [
        *root.glob('SquareIce/**/*.lean'), *root.glob('Carleson/**/*.lean'),
        *root.glob('PicksTheorem/**/*.lean'), root / 'SquareIce.lean']
    production = {'.'.join(path.relative_to(root).with_suffix('').parts): path
                  for path in production_sources}
    required_clients: dict[str, Path] = {}
    ordered_clients: list[str] = []

    def require_client(module: str) -> None:
        if module in production or module in required_clients:
            return
        if not module.startswith('tests.square_ice.'):
            return
        source = root.joinpath(*module.split('.')).with_suffix('.lean')
        if not source.is_file() or source.is_symlink():
            raise SystemExit(f'unresolved local audit-library module: {module}; expected {source}')
        required_clients[module] = source
        text = source.read_text()
        for line in code_only(text).splitlines():
            match = local_import.fullmatch(line)
            if match:
                require_client(match.group(1))
        ordered_clients.append(module)

    for name in audits:
        for line in import_lists[name]:
            match = local_import.fullmatch(line)
            if match:
                require_client(match.group(1))

    client_receipts = []
    with BuildLock(root / '.lake/build/lib/lean/audit-library-build.lock'):
        for module in ordered_clients:
            source = required_clients[module]
            modular = is_module_source(source.read_text())
            relative = source.relative_to(root).with_suffix('.olean')
            final = root / '.lake/build/lib/lean' / relative
            private = work / 'audit-library-artifacts' / relative
            private.parent.mkdir(parents=True, exist_ok=True)
            final.parent.mkdir(parents=True, exist_ok=True)
            assert final.parent.resolve().is_relative_to(root)
            for path in artifact_paths(final, modular):
                if path.exists() or path.is_symlink():
                    path.unlink()
            for path in artifact_paths(private, modular):
                path.unlink(missing_ok=True)
            setup = generate_module_setup(module, modular, work / 'module-setups')
            command = ['lean', f'--root={root}', '-DwarningAsError=true',
                       '-o', str(private), str(source)]
            if setup is not None:
                command.extend(['--setup', str(setup), '--json'])
            try:
                proc = subprocess.run(command, cwd=root, env=env, text=True,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            finally:
                if setup is not None:
                    setup.unlink(missing_ok=True)
            log_path = work / f'audit-library-{module}.log'
            log_path.write_text(proc.stdout)
            client_receipts.append({
                'module': module, 'source': str(source.relative_to(root)),
                'sourceSha256': hashlib.sha256(source.read_bytes()).hexdigest(),
                'command': command, 'returncode': proc.returncode,
                # --work-dir may deliberately be outside the repository root.
                'log': str(log_path),
            })
            if proc.returncode:
                raise SystemExit(
                    f'fresh audit-library build failed for {module} ({proc.returncode}); '
                    f'see {log_path}\n{proc.stdout[-12000:]}')
            if not complete_artifacts(private, modular):
                raise SystemExit(f'audit-library build did not produce its required regular artifacts: {module}')
            # Companions precede the primary so importers never see a new primary
            # with old or absent companion files.  Failures leave no new primary.
            try:
                for temporary, target in zip(artifact_paths(private, modular),
                                             artifact_paths(final, modular)):
                    if temporary != private:
                        os.replace(temporary, target)
                os.replace(private, final)
            except BaseException:
                for target in artifact_paths(final, modular):
                    target.unlink(missing_ok=True)
                for temporary in artifact_paths(private, modular):
                    temporary.unlink(missing_ok=True)
                raise
            assert complete_artifacts(final, modular)
            client_receipts[-1]['artifactSha256'] = {
                str(path.relative_to(root)): hashlib.sha256(path.read_bytes()).hexdigest()
                for path in artifact_paths(final, modular)}
    if ordered_clients:
        (work / 'fresh-audit-libraries.json').write_text(
            json.dumps({'fresh': True, 'clients': client_receipts,
                        'excludedFromAuditInvocationCount': len(ordered_clients)},
                       indent=2) + '\n')
        print(f'Freshly built {len(ordered_clients)} local audit-library modules: '
              f'{ordered_clients}. These build invocations are excluded from the audit count.')

    # Bundle source includes no original elaborator declarations: the strict
    # white-list above excludes them. Only #check/#print commands are shared.
    for index, names in enumerate(bundles):
        imports = []
        for name in names:
            for line in import_lists[name]:
                if line not in imports:
                    imports.append(line)
        chunks = ["\n".join(imports)]
        for local_index, name in enumerate(names):
            token = hashlib.sha256(f"{index}:{local_index}:{name}".encode()).hexdigest()[:16]
            marker = f"SQUAREICE_AUDIT_BOUNDARY_{token}"
            body = "\n".join(sources[name])
            chunks.append(
                "section\n"
                f"run_cmd Lean.logInfo m!\"{marker}_BEGIN_{local_index}\"\n"
                f"{body}\n"
                f"run_cmd Lean.logInfo m!\"{marker}_END_{local_index}\"\n"
                "end")
        (work / f"bundle-{index:04d}.lean").write_text("\n\n".join(chunks) + "\n")

    def run_originals(names):
        outputs = {}
        returncode = 0
        for name in names:
            code, stdout = invoke(audit_path(name, root), env, root)
            outputs[name] = stdout
            if code and not returncode:
                returncode = code
        return returncode, outputs, len(names), True

    def run_item(item):
        kind, index, names = item
        if kind == "single":
            returncode, stdout = invoke(audit_path(names[0], root), env, root)
            return SimpleNamespace(item=item, returncode=returncode,
                                   outputs={names[0]: stdout}, processes=1)
        path = work / f"bundle-{index:04d}.lean"
        returncode, stdout = invoke(path, env, root)
        (work / f"bundle-{index:04d}.log").write_text(stdout)
        if returncode:
            code, outputs, processes, _ = run_originals(names)
            return SimpleNamespace(item=item, returncode=code, outputs=outputs,
                                   processes=1 + processes, fallback=True)
        try:
            lines = stdout.splitlines(keepends=True)
            positions = {}
            for line_index, line in enumerate(lines):
                match = re.fullmatch(
                    r"SQUAREICE_AUDIT_BOUNDARY_([0-9a-f]{16})_(BEGIN|END)_(\d+)\n?", line)
                if match:
                    token, boundary, local = match.groups()
                    marker = (token, boundary, int(local))
                    if marker in positions:
                        raise ValueError(f"duplicate output boundary: {marker}")
                    positions[marker] = line_index
            outputs = {}
            previous_end = -1
            for local_index, name in enumerate(names):
                token = hashlib.sha256(
                    f"{index}:{local_index}:{name}".encode()).hexdigest()[:16]
                begin = positions[(token, "BEGIN", local_index)]
                end = positions[(token, "END", local_index)]
                if begin != previous_end + 1 or end <= begin:
                    raise ValueError("unexpected boundary or output outside audit")
                outputs[name] = "".join(lines[begin + 1:end])
                previous_end = end
            if len(positions) != 2 * len(names) or previous_end != len(lines) - 1:
                raise ValueError("unexpected output after last audit")
            return SimpleNamespace(item=item, returncode=0, outputs=outputs,
                                   processes=1, fallback=False)
        except (KeyError, ValueError) as error:
            (work / f"bundle-{index:04d}.boundary-error").write_text(str(error) + "\n")
            code, outputs, processes, _ = run_originals(names)
            return SimpleNamespace(item=item, returncode=code, outputs=outputs,
                                   processes=1 + processes, fallback=True)

    return SimpleNamespace(env=env, items=items, run=run_item,
                           grouped=len(reference_simple) + len(appended),
                           bundles=len(bundles), singles=len(complex_audits))


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_output(text: str, name: str) -> int:
    """Check both current Lean diagnostics and previously recorded output."""
    if re.search(r"declaration uses [`'‘]sorry[`'’]", text):
        raise ValueError(f"Placeholder in {name}")
    count = 0
    for match in re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", text):
        count += 1
        used = {item.strip().removesuffix(".{u}") for item in match[1].split(",")
                if item.strip()}
        if not used <= ALLOWED_AXIOMS:
            raise ValueError(f"Nonstandard axioms in {name}: {sorted(used - ALLOWED_AXIOMS)}")
    return count


def scan_sources(root):
    local_sources = [*root.glob("SquareIce/**/*.lean"), *root.glob("Carleson/**/*.lean"),
                     *root.glob("PicksTheorem/**/*.lean"), root / "SquareIce.lean"]
    for path in local_sources:
        source = path.read_text()
        # A match requires one literal word. Strip comments and strings only
        # in candidates, keeping the exact line and token checks below.
        if not any(word in source for word in ("sorry", "admit", "axiom", "unsafe")):
            continue
        for number, line in enumerate(code_only(source).splitlines(), 1):
            placeholder = re.search(r"\b(sorry|admit|axiom)\b", line)
            unsafe = re.match(
                r"^\s*(?:(?:private|protected|public|noncomputable)\s+)*unsafe\b", line)
            if placeholder or unsafe:
                raise SystemExit(
                    f"Placeholder or declaration at {path.relative_to(root)}:{number}: {line}")
    return local_sources


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2, metavar="N",
                        help="Lean processes in flight (default: 2; use 1 serially)")
    parser.add_argument("--batch-size", type=int, default=32, metavar="N",
                        help="maximum safe original audits per bundle (default: 32)")
    parser.add_argument("--audit", action="append", metavar="NAME",
                        help="run only this registered audit; repeat for a targeted check")
    parser.add_argument("--logs", type=Path,
                        default=ROOT / ".lake" / "build" / "square-ice-audits",
                        help="recovered per-audit log directory")
    parser.add_argument("--work-dir", type=Path,
                        default=ROOT / ".lake" / "build" / "square-ice-audit-bundles",
                        help="private generated bundle sources and complete bundle logs")
    parser.add_argument("--quiet", action="store_true",
                        help="save per-audit output and print only the summary")
    parser.add_argument("--reference-dir", type=Path,
                        help="optional existing logs; require exact per-audit output equality")
    args = parser.parse_args()
    if args.jobs < 1 or args.batch_size < 1:
        parser.error("--jobs and --batch-size must be positive integers")
    registered = audit_names()
    audits = args.audit or registered
    unknown = sorted(set(audits) - set(registered))
    if unknown:
        parser.error(f"unregistered audits: {', '.join(unknown)}")
    if len(audits) != len(set(audits)):
        parser.error("duplicate audit name")
    logs = args.logs.resolve()
    work = args.work_dir.resolve()
    reference = args.reference_dir.resolve() if args.reference_dir else None
    if reference == logs:
        parser.error("--reference-dir must differ from --logs")
    logs.mkdir(parents=True, exist_ok=True)
    work.mkdir(parents=True, exist_ok=True)

    plan = prepare_audits(ROOT, audits, args.batch_size, work)
    process_count = 0
    fallbacks = 0
    reference_replays = 0
    reference_comparisons = 0

    def verify_item(item):
        # Only this worker owns the logs of this group. Return the counts,
        # so completed futures never retain the entire Lean output in RAM.
        result = plan.run(item)
        process_count = result.processes
        reference_comparisons = reference_replays = 0
        for name in item[2]:
            stdout = result.outputs[name]
            returncode = result.returncode
            # Shared imports can change pretty-print name resolution even when
            # the checked declarations are otherwise identical. If a reference
            # is supplied, never accept that silently: replay just this file
            # independently and require equality after the replay as well.
            if reference is not None and not returncode:
                reference_path = reference / log_name(name)
                # Integrating a new module has no prior reference log. It is
                # still fully elaborated and axiom-checked, but comparison is
                # mandatory only for entries covered by the reference set.
                expected = reference_path.read_bytes() if reference_path.exists() else None
                if expected is not None:
                    reference_comparisons += 1
                if expected is not None and stdout.encode() != expected:
                    returncode, stdout = invoke(audit_path(name), plan.env)
                    process_count += 1
                    reference_replays += 1
                    if not returncode and stdout.encode() != expected:
                        raise SystemExit(
                            f"Output mismatch after independent replay for {name}")
            (logs / log_name(name)).write_text(stdout)
            if returncode:
                print(stdout, end="")
                raise SystemExit(f"Lean failed for {audit_path(name).relative_to(ROOT)} "
                                 f"({returncode})")
            try:
                check_output(stdout, name)
            except ValueError as error:
                raise SystemExit(str(error)) from error

        return (process_count, int(getattr(result, "fallback", False)),
                reference_comparisons, reference_replays)

    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        for processes, replayed, compared, retried in workers.map(verify_item, plan.items):
            process_count += processes
            fallbacks += replayed
            reference_comparisons += compared
            reference_replays += retried
    if not args.quiet:
        for name in audits:
            print((logs / log_name(name)).read_text(), end="")

    local_sources = scan_sources(ROOT)
    if args.audit:
        print(f"Selected {len(audits)} of {len(registered)} registered audits.")
    print(f"Verified {len(audits)} audits and scanned {len(local_sources)} local Lean source files.")
    print("Only propext, Classical.choice and Quot.sound occur in audited declarations.")
    print(f"Batched {plan.grouped} safe audits into {plan.bundles} bundles; "
          f"{plan.singles} audits ran independently; {fallbacks} bundles replayed.")
    print(f"Lean invocations including any fallback and reference replays: {process_count}.")
    if reference is not None:
        print(f"Reference-covered logs compared: {reference_comparisons}; "
              f"new audits without references: {len(audits) - reference_comparisons}.")
        print(f"Reference mismatches repaired by independent replay: {reference_replays}.")
        print(f"PASS: every reference-covered recovered audit log is byte-identical to {reference}.")


if __name__ == "__main__":
    main()
