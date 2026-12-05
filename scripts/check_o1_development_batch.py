#!/usr/bin/env python3
"""Private O1 draft elaboration and declaration audit.

Run after the ordinary canonical build, with lake env python3.
No production module is overwritten and no draft is registered as verified.
A failed prerequisite blocks only its descendants, not independent modules.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
BATCHES = (
    "O1PhysicalComponentBatch-20261204",
    "O1GuardedCouplingBatch-20261204",
    "O1SourceProcessBatch-20261204",
    "O1UnpinnedSourceLawBatch-20261204",
    "O1SmallExponentAndSourceAudit-20261205",
    "O1FirstDefectAndVerification-20261205",
    "O1OrderedCrossingWinding-20261205",
    "O1ActualNestedCrossingAssembly-20261205",
    "O1ContinuousArmBatch-20261205",
    "O1ActualFiniteSourceCoupling-20261205",
    "O1UnifiedBatch-20261205",
    "O1MaximalDomainBatch-20261205",
    "O1AdaptiveSearchBatch-20261205",
)
SUPERSEDED = {"O1UnpinnedOrderedCrossingTransfer.lean"}

# Only these already canonicalized O1 drafts are omitted from the draft
# inventory. This does not certify any remaining development module.
INTEGRATED_FROM_DEVELOPMENT = {
    "ActualContinuousArmStatistics.lean",
    "ActualContinuousCircuitDefect.lean",
    "ContinuousArmSignTransfer.lean",
    "ContinuousArmSourceProbability.lean",
    "O1AEPhysicalCountMoments.lean",
    "O1CommonRectangle.lean",
    "O1CrossingReturnArc.lean",
    "O1CrossingWinding.lean",
    "O1PhysicalBandAssembly.lean",
    "O1PhysicalNesting.lean",
    "O1PhysicalNestingAlternation.lean",
    "O1PhysicalNestingJordan.lean",
    "O1SmallExponentIncrementTail.lean",
    "RaySpinkaAbsoluteBoundaryLawBridge.lean",
    "RaySpinkaActualOrderedInitialState.lean",
    "RaySpinkaCertifiedEvenDomain.lean",
    "RaySpinkaCommonDomainObservation.lean",
    "RaySpinkaEvenDomainPadding.lean",
    "RaySpinkaExactAbsoluteObservation.lean",
    "RaySpinkaExactObservationRecursion.lean",
    "RaySpinkaExactOrderedObservation.lean",
    "RaySpinkaMaximalDomainSearch.lean",
    "RaySpinkaMaximalEvenDomain.lean",
    "RaySpinkaObservationQuantile.lean",
    "RaySpinkaOrderedMaximalSearch.lean",
    "RaySpinkaSourceProcessScale.lean",
    "RaySpinkaSourceProcessPower.lean",
    "RaySpinkaSourceProcessFinalLaw.lean",
    "RaySpinkaActualFiniteHistoryLaw.lean",
    "RaySpinkaFiniteHistorySecondResamplingClient.lean",
    "RaySpinkaAdaptiveChargedHistoryClient.lean",
    "O1CleanOuterCrossingClient.lean",
    "O1CrossingRectification.lean",
    "O1PhysicalOrderedFamily.lean",
    "RaySpinkaActualInitialDomains.lean",
    "RaySpinkaActualInitialMarginalClient.lean",
    "RaySpinkaAnnularControlledReturn.lean",
    "RaySpinkaIndependentFiniteHistory.lean",
    "RaySpinkaMaximalDomainCommonInteriorClient.lean",
    "RaySpinkaMaximalDomainSelectionFibre.lean",
    "RaySpinkaSearchExteriorPosterior.lean",
    "RaySpinkaSignedExteriorSplice.lean",
    "RaySpinkaSourceScaleChoice.lean",
    "RaySpinkaGuardedAnnulusLoss.lean",
    "RaySpinkaProtectedGuardedScaleExit.lean",
    "RaySpinkaProtectedGuardedProcessClient.lean",
    "O1ExactCrossingSourceTransfer.lean",
}

EXPECTED = 18
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.']+)\s*$", re.M)
FORBIDDEN = re.compile(r"\b(?:sorry|admit|sorryAx|axiom)\b")

def inventory(root):
    sources = {}
    for batch in BATCHES:
        folder = root / "development" / batch / "SquareIce"
        if not folder.is_dir():
            raise RuntimeError(f"Missing batch: {folder}")
        for path in sorted(folder.rglob("*.lean")):
            if path.name in SUPERSEDED or path.name in INTEGRATED_FROM_DEVELOPMENT:
                continue
            rel = Path("SquareIce") / path.relative_to(folder)
            module = ".".join(rel.with_suffix("").parts)
            if module in sources or (root / rel).exists():
                raise RuntimeError(f"Duplicate or canonical collision: {module}")
            sources[module] = (path, rel)
    if len(sources) != EXPECTED:
        raise RuntimeError(f"Expected {EXPECTED} candidates, found {len(sources)}")
    return sources

def order_sources(sources, read_code):
    deps = {m: sorted(set(IMPORT.findall(read_code(p.read_text()))) & sources.keys())
            for m, (p, _) in sources.items()}
    done, visiting, order = set(), set(), []
    def visit(m):
        if m in done:
            return
        if m in visiting:
            raise RuntimeError(f"Candidate import cycle: {m}")
        visiting.add(m)
        for d in deps[m]:
            visit(d)
        visiting.remove(m)
        done.add(m)
        order.append(m)
    for m in sorted(sources):
        visit(m)
    return order, deps

def audit_text(module):
    # Reuse the canonical M2 dynamic audit API, including private declarations
    # and compiler-only names, without claiming a frozen declaration inventory.
    return f"""import {module}
import Lean.Util.CollectAxioms

open Lean Elab Command
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true
set_option warningAsError true
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let target := {chr(96)}{module}
  let some index := env.getModuleIdx? target
    | throwError "missing imported draft module"
  let names := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[{chr(96)}propext, {chr(96)}Classical.choice, {chr(96)}Quot.sound]
  let mut count : Nat := 0
  let mut metadata : Nat := 0
  for name in names do
    match fullEnv.find? name with
    | some info =>
      let axioms ← Lean.collectAxioms name
      unless axioms.all allowed.contains do
        throwError m!"forbidden axioms for {{name}}: {{axioms.toList}}"
      logInfo m!"DRAFT_SIGNATURE {{name}} : {{info.type}}"
      logInfo m!"DRAFT_AXIOMS {{name}} : {{axioms.toList}}"
      count := count + 1
    | none =>
      logInfo m!"DRAFT_CODEGEN_EXTRA {{name}}"
      metadata := metadata + 1
  if count == 0 then
    throwError "empty draft declaration audit"
  logInfo m!"DRAFT_AUDIT_OK declarations={{count}} metadata={{metadata}}"
"""

def run_logged(argv, env, cwd, log, timeout):
    with log.open("w") as out:
        out.write("COMMAND " + repr(argv) + "\n")
        out.flush()
        try:
            return subprocess.run(argv, cwd=cwd, env=env, stdout=out,
                                  stderr=subprocess.STDOUT, timeout=timeout,
                                  check=False).returncode
        except subprocess.TimeoutExpired:
            out.write("\nTIMEOUT\n")
            return 124

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path, required=True)
    parser.add_argument("--plan-only", action="store_true")
    parser.add_argument("--timeout", type=int, default=300,
                        help="timeout in seconds per Lean invocation")
    args = parser.parse_args()
    # Import the existing comment/string scanner without modifying its registry.
    sys.path.insert(0, str(ROOT / "scripts"))
    from verify_square_ice_additions_batched import code_only
    logs = args.logs.resolve()
    logs.mkdir(parents=True, exist_ok=True)
    sources = inventory(ROOT)
    order, deps = order_sources(sources, code_only)
    plan = {m: {"source": str(sources[m][0].relative_to(ROOT)),
                "sha256": hashlib.sha256(sources[m][0].read_bytes()).hexdigest(),
                "imports": deps[m]} for m in order}
    (logs / "plan.json").write_text(json.dumps(plan, indent=2) + "\n")
    if args.plan_only:
        print(f"PLAN_ONLY: {len(order)} candidates; no Lean verification performed")
        return 0
    if not shutil.which("lean") or not os.environ.get("LEAN_PATH"):
        raise RuntimeError("Run through lake env with the pinned Lean toolchain")
    version = subprocess.check_output(["lean", "--version"], text=True)
    if "4.33.1" not in version:
        raise RuntimeError(f"Unexpected Lean version: {version}")
    subprocess.run([sys.executable, str(ROOT / "scripts/check_pinned_dependencies.py")],
                   cwd=ROOT, check=True)
    canonical = ROOT / ".lake/build/lib/lean"
    if not (canonical / "SquareIce.olean").is_file():
        raise RuntimeError("Canonical Lean build required first")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT,
                                   text=True).strip()
    status = {}
    with tempfile.TemporaryDirectory(prefix="square-ice-o1-drafts-") as tmp:
        work = Path(tmp)
        out = work / "olean"
        # Lean resolves imports by package root. A sparse leading SquareIce
        # directory shadows the same package in the canonical LEAN_PATH,
        # even for files absent from the sparse directory. Mirror the entire
        # canonical artifact tree with read-only-by-convention file symlinks;
        # directories are independent and only new draft paths are written.
        shutil.copytree(canonical, out, copy_function=os.symlink)
        env = os.environ.copy()
        # The paths in lake env may be relative to the repository root.
        paths = [str((ROOT / p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([str(out), str(canonical), *paths])
        # Check all canonical direct imports before invoking any draft.
        # This distinguishes an infrastructure failure from an elaboration
        # failure and checks the same overlay used by the subsequent audit.
        imports = sorted({m for p, _ in sources.values()
                          for m in IMPORT.findall(code_only(p.read_text()))
                          if m not in sources and m.split(".")[0] in
                          {"SquareIce", "Carleson", "PicksTheorem"}})
        for m in imports:
            obj = out.joinpath(*m.split(".")).with_suffix(".olean")
            if not obj.is_file():
                raise RuntimeError(f"Canonical import unavailable in overlay: {m}")
        probe = work / "OverlayProbe.lean"
        probe.write_text("import SquareIce.Probability.RaySpinkaPlanarFKG\n")
        rc = run_logged(["lean", "-DwarningAsError=true",
                         "--root=" + str(work), str(probe)],
                        env, work, logs / "overlay-probe.log", args.timeout)
        if rc:
            raise RuntimeError(f"Canonical overlay import probe failed: {rc}")
        print("CANONICAL_OVERLAY_OK", flush=True)
        for module in order:
            src, rel = sources[module]
            log = logs / (module + ".build.log")
            audit = logs / (module + ".audit.log")
            blockers = [d for d in deps[module] if status[d]["status"] != "passed"]
            if blockers:
                status[module] = {"status": "blocked", "prerequisites": blockers}
                print(f"BLOCKED {module}: {', '.join(blockers)}", flush=True)
                continue
            code = code_only(src.read_text())
            if FORBIDDEN.search(code):
                status[module] = {"status": "forbidden-source-token"}
                print(f"REJECTED {module}: forbidden source token", flush=True)
                continue
            staged = work / rel
            staged.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, staged)
            olean = out / rel.with_suffix(".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            if olean.exists() or olean.is_symlink():
                raise RuntimeError(f"Refusing to overwrite canonical artifact: {module}")
            rc = run_logged(["lean", "-DwarningAsError=true",
                             "--root=" + str(work), "-o", str(olean), str(staged)],
                            env, work, log, args.timeout)
            if rc != 0 or not olean.is_file():
                status[module] = {"status": "build-failed", "exit": rc}
                print(f"BUILD_FAILED {module}: {rc}", flush=True)
                continue
            audit_src = work / "DraftAudit.lean"
            audit_src.write_text(audit_text(module))
            rc = run_logged(["lean", "-DwarningAsError=true",
                             "--root=" + str(work), str(audit_src)],
                            env, work, audit, args.timeout)
            if rc != 0 or "DRAFT_AUDIT_OK" not in audit.read_text():
                status[module] = {"status": "audit-failed", "exit": rc}
                print(f"AUDIT_FAILED {module}: {rc}", flush=True)
            else:
                status[module] = {"status": "passed"}
                print(f"PASSED {module}", flush=True)
    report = {"source_commit": head, "lean_version": version.strip(),
              "production_registry_changed": False, "modules": status}
    (logs / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    passed = sum(v["status"] == "passed" for v in status.values())
    print(f"O1_DRAFT_CHECK: {passed}/{len(order)} candidates passed build and audit")
    # Success is intentionally strict even though the main CI invokes this
    # optional diagnostic with continue-on-error.
    return 0 if passed == len(order) else 1

if __name__ == "__main__":
    raise SystemExit(main())
