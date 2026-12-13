"""Discover local Lean imports and track compiled modules for both builders."""
from pathlib import Path
import hashlib
import json
import re
import uuid


STATE_VERSION = 1
STATE = "square-ice-build-state.json"
LOCK = "square-ice-parallel-build.lock"
IMPORT = re.compile(
    r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?"
    r"((?:SquareIce|Carleson|PicksTheorem)(?:\.[A-Za-z0-9_\']+)*)", re.MULTILINE)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def discover(root):
    source_roots = (root / "SquareIce", root / "Carleson", root / "PicksTheorem")
    files = sorted(p for source_root in source_roots for p in source_root.rglob("*.lean"))
    if (root / "SquareIce.lean").exists():
        files.append(root / "SquareIce.lean")
    by_module = {".".join(p.relative_to(root).with_suffix("").parts): p for p in files}
    # Keep original line endings so the digest covers the exact bytes we parsed.
    texts = {m: p.read_bytes().decode("utf-8") for m, p in by_module.items()}
    local = {m: tuple(dict.fromkeys(IMPORT.findall(text))) for m, text in texts.items()}
    # Reject deleted imports even if their compiled objects survived in a cache.
    for module, deps in local.items():
        for dep in deps:
            if dep not in by_module:
                raise RuntimeError(f"{module}: missing local source for {dep}")
    for test in (root / "tests").glob("*.lean"):
        for dep in IMPORT.findall(test.read_text()):
            if dep not in by_module:
                raise RuntimeError(f"{test.name}: missing local source for {dep}")
    state, ordered = {}, []

    def visit(module):
        if state.get(module) == 2:
            return
        if state.get(module) == 1:
            raise RuntimeError(f"import cycle at {module}")
        state[module] = 1
        for dep in local[module]:
            visit(dep)
        state[module] = 2
        ordered.append(module)

    for module in sorted(by_module):
        visit(module)
    return by_module, texts, local, ordered


def cluster_hashes(root, by_module, texts, local, ordered):
    source_hashes = {m: sha256(texts[m].encode("utf-8")) for m in by_module}
    config_hashes = {name: sha256((root / name).read_bytes())
                     for name in ("lakefile.lean", "lake-manifest.json", "lean-toolchain")}
    config = sha256(json.dumps(
        {"version": STATE_VERSION, "configuration": config_hashes}, sort_keys=True).encode())
    hashes = {}
    for module in ordered:
        imports = "".join(hashes[d] for d in sorted(local[module]))
        hashes[module] = sha256((config + source_hashes[module] + imports).encode())
    return hashes, config


MODULE_COMPANIONS = (".olean.server", ".olean.private", ".ir", ".ir.sig")


def is_module_source(text: str) -> bool:
    """Whether the first source command is the Lean 4 ``module`` header."""
    i = 0
    while i < len(text):
        if text[i].isspace():
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end + 1
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while depth and i < len(text):
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
        else:
            return bool(re.match(r"module(?:\s|$)", text[i:]))
    return False


def companion_paths(output: Path, modular: bool):
    """Companion files for one primary .olean output, excluding that output."""
    if not modular:
        return ()
    return tuple(output.with_suffix(suffix) for suffix in MODULE_COMPANIONS)


def artifact_paths(output: Path, modular: bool):
    """All artifacts required for this source kind to count as cache-valid."""
    return (output, *companion_paths(output, modular))


def complete_artifacts(output: Path, modular: bool) -> bool:
    """Require a self-contained regular-file artifact set for cache reuse."""
    return all(path.is_file() and not path.is_symlink() and path.stat().st_size > 0
               for path in artifact_paths(output, modular))


class BuildCache:
    """Validate local and downloaded outputs against the same dependency graph."""

    def __init__(self, root):
        self.files, texts, self.local, self.ordered = discover(root)
        self.hashes, self.config = cluster_hashes(
            root, self.files, texts, self.local, self.ordered)
        self.modular = {m: is_module_source(texts[m]) for m in self.ordered}
        self.paths = {m: self.files[m].relative_to(root).with_suffix(".olean")
                      for m in self.ordered}

    def payload(self, entries):
        return {"format": STATE_VERSION, "config": self.config, "modules": entries}

    def matching(self, folder, *, required=False):
        """A missing or incompatible local cache is a cold build. Reject bad CI inputs."""
        try:
            saved = json.loads((folder / STATE).read_text())
            if (saved["format"] != STATE_VERSION or saved["config"] != self.config or
                    not isinstance(saved["modules"], dict)):
                raise ValueError("build configuration mismatch")
        except (OSError, ValueError, TypeError, KeyError) as exc:
            if required:
                raise RuntimeError(f"invalid build objects in {folder}") from exc
            return {}
        return {m: digest for m, digest in saved["modules"].items()
                if m in self.hashes and self.hashes[m] == digest and
                complete_artifacts(folder / self.paths[m], self.modular[m])}

    def prune(self, entries):
        """After combining all inputs, discard consumers of missing prerequisites."""
        for m in self.ordered:
            if any(dep not in entries for dep in self.local[m]):
                entries.pop(m, None)


def generate_module_setup(module_name: str, modular: bool, setup_dir: Path):
    """Write a setup matching Lake's explicit JSON ``ModuleSetup`` semantics."""
    if not modular:
        return None
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", module_name):
        raise ValueError(f"invalid Lean module name: {module_name}")
    setup_dir.mkdir(parents=True, exist_ok=True)
    path = setup_dir / f"{module_name}.setup.json"
    payload = {
        "name": module_name,
        "isModule": True,
        "importArts": {},
        "dynlibs": [],
        "plugins": [],
        "options": {},
    }
    temporary = path.with_name(f".{path.stem}.{uuid.uuid4().hex}.tmp.json")
    temporary.write_text(json.dumps(payload, indent=2) + "\n")
    temporary.replace(path)
    return path
