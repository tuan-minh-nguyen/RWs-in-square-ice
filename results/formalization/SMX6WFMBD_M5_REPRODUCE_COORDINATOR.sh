#!/usr/bin/env bash
set -euo pipefail

MEMBER_ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
REPO=$(realpath "$MEMBER_ROOT/../../..")
BASE="$REPO/.scratch/main-o123-next6-integration/.scratch/main-o123-priority-source"
LOCK="$MEMBER_ROOT/../compile.lock"
EXPECTED_MEMBER="$REPO/.ultramath/smx6wfmbd/m5"
EXPECTED_PARENT="$REPO/.ultramath/smx6wfmbd"
EXPECTED_HEAD=42da24ce46b4d4284c13b09d783ea715d66a019b
EXPECTED_LEAN=819816b2e0a3bf405af45ae5c7af2491d8f5bee6
EXPECTED_MATHLIB=0df444a360eaa60ab8c11dca51a86af692955474
EXPECTED_PAPER=84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63
EXPECTED_TOOLCHAIN=3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71
EXPECTED_MANIFEST=13443a4f7f6cd5ff256ad0a3e064e3b153a0c55d7090777bba25d3c2de27cf56
EXPECTED_STATE=024ed1a534e0c28d41f3eab0706e3d1d02dda4fa813a89309c67a89356703b48
STATE_REL=square-ice-build-state.json

[[ $(realpath "$MEMBER_ROOT") == "$EXPECTED_MEMBER" ]]
[[ $(realpath "$MEMBER_ROOT/..") == "$EXPECTED_PARENT" ]]
if [[ ! -e "$LOCK" ]]; then
  install -m 600 /dev/null "$LOCK"
fi
[[ -f "$LOCK" && ! -L "$LOCK" && -f "$MEMBER_ROOT/BASE_PINNED.json" ]]

# Every Lean invocation below is covered by this one physical swarm-parent
# flock.  The project-root compile.lock is never used.
if [[ ${M5_WHOLE_RUN_LOCK_HELD:-} != 1 ]]; then
  export M5_WHOLE_RUN_LOCK_HELD=1
  exec flock "$LOCK" "$MEMBER_ROOT/reproduce.sh" "$@"
fi

if [[ $# -ne 1 || ! $1 =~ ^[A-Za-z0-9][A-Za-z0-9._-]*$ || $1 == .* ]]; then
  echo "usage: reproduce.sh FRESH_RUN_ID" >&2
  exit 64
fi
RUN_ID=$1
RUN="$MEMBER_ROOT/runs/$RUN_ID"
[[ ! -e "$RUN" ]]
mkdir -p "$MEMBER_ROOT/runs"
mkdir "$RUN"
mkdir -p "$MEMBER_ROOT/.scratch"
export TMPDIR="$MEMBER_ROOT/.scratch"
SRC="$RUN/source"
UNRELATED="$RUN/unrelated-cwd"
mkdir -p "$SRC" "$UNRELATED" "$RUN/logs" "$RUN/oracles" "$RUN/integrity"

REL_FILES=(
  SquareIce/Analysis/O2NativeCelwideSpectral.lean
  SquareIce/Analysis/O2NativeCelwideSpectralClient.lean
  SquareIce/Analysis/O2NativeCelwideVariance.lean
  SquareIce/Analysis/O2NativeCelwideVarianceClient.lean
  tests/square_ice/O2NativeCelwideSpectralAudit.lean
  tools/O2NativeCelwideInventoryNames.lean
  tools/inventory_manifest.py
  tools/source_gate.py
  tools/state_manifest.py
  tools/lean_path_manifest.py
  BASE_PINNED.json
)
for relative in "${REL_FILES[@]}"; do
  [[ -f "$MEMBER_ROOT/$relative" && ! -L "$MEMBER_ROOT/$relative" ]]
  mkdir -p "$SRC/$(dirname "$relative")"
  cp -a "$MEMBER_ROOT/$relative" "$SRC/$relative"
  cmp "$MEMBER_ROOT/$relative" "$SRC/$relative"
done
cp -a "$MEMBER_ROOT/reproduce.sh" "$SRC/reproduce.sh"
[[ $(rg --files --hidden --no-ignore "$SRC" | wc -l) -gt 0 ]]
rg --files -0 --hidden --no-ignore "$SRC" | sort -z | xargs -0 -r sha256sum \
  > "$RUN/integrity/new-source.before.sha256"

[[ $(git -C "$BASE" rev-parse HEAD) == "$EXPECTED_HEAD" ]]
[[ $(git -C "$REPO/.lake/packages/mathlib" rev-parse HEAD) == "$EXPECTED_MATHLIB" ]]
[[ $(sha256sum "$BASE/paper/main.tex" | cut -d' ' -f1) == "$EXPECTED_PAPER" ]]
[[ $(sha256sum "$BASE/lean-toolchain" | cut -d' ' -f1) == "$EXPECTED_TOOLCHAIN" ]]
[[ $(sha256sum "$BASE/lake-manifest.json" | cut -d' ' -f1) == "$EXPECTED_MANIFEST" ]]
[[ $(sha256sum "$BASE/.lake/build/lib/lean/$STATE_REL" | cut -d' ' -f1) == "$EXPECTED_STATE" ]]
LEAN_DESCRIPTION=$(lean --version)
[[ "$LEAN_DESCRIPTION" == *"Lean (version 4.33.1,"* ]]
[[ "$LEAN_DESCRIPTION" == *"$EXPECTED_LEAN"* ]]
[[ $(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["supplied_state_sha256"])' "$SRC/BASE_PINNED.json") == "$EXPECTED_STATE" ]]
ORIGINAL_LEAN_PATH=$LEAN_PATH
{
  echo "BASE=$BASE"
  echo "HEAD=$EXPECTED_HEAD"
  echo "LEAN=$LEAN_DESCRIPTION"
  echo "MATHLIB=$EXPECTED_MATHLIB"
  echo "MANUSCRIPT_SHA256=$EXPECTED_PAPER"
  echo "TOOLCHAIN_SHA256=$EXPECTED_TOOLCHAIN"
  echo "MANIFEST_SHA256=$EXPECTED_MANIFEST"
  echo "STATE_SHA256=$EXPECTED_STATE"
  echo "LOCK=$LOCK"
  echo "MEMBER_ROOT=$MEMBER_ROOT"
  echo "SHARED_PARENT=$(realpath "$MEMBER_ROOT/..")"
  git -C "$BASE" status --porcelain=v1 --untracked-files=no
} > "$RUN/integrity/base-status.before.txt"
python3 "$REPO/scripts/check_pinned_dependencies.py" > "$RUN/integrity/dependencies.before.log"
python3 "$SRC/tools/state_manifest.py" tracked "$BASE" "$RUN/integrity/base-tracked.before.json"
python3 "$SRC/tools/state_manifest.py" cache "$BASE" "$RUN/integrity/base-cache.before.json"
python3 "$SRC/tools/lean_path_manifest.py" "$ORIGINAL_LEAN_PATH" "$RUN/integrity/lean-path-cache.before.json" \
  > "$RUN/integrity/lean-path-cache.before.log"

# The BASE links are absolute-source CP links.  Copy those links for the cache
# overlay, but materialize a genuine independent build-state JSON in the run.
mkdir -p "$RUN/lib/lean"
cp -as "$BASE/.lake/build/lib/lean/." "$RUN/lib/lean/"
cp --remove-destination "$BASE/.lake/build/lib/lean/$STATE_REL" \
  "$RUN/lib/lean/$STATE_REL"
[[ -f "$RUN/lib/lean/$STATE_REL" && ! -L "$RUN/lib/lean/$STATE_REL" ]]
[[ $(sha256sum "$RUN/lib/lean/$STATE_REL" | cut -d' ' -f1) == "$EXPECTED_STATE" ]]
[[ ! -L "$RUN/lib/lean/SquareIce/Analysis" ]]
for target in O2NativeCelwideSpectral O2NativeCelwideSpectralClient \
    O2NativeCelwideVariance O2NativeCelwideVarianceClient; do
  [[ ! -e "$BASE/.lake/build/lib/lean/SquareIce/Analysis/$target.olean" ]]
done

printf '%s\n' "${REL_FILES[@]/#/$SRC/}" "$SRC/reproduce.sh" | \
  python3 "$SRC/tools/source_gate.py" check > "$RUN/logs/source-gate.log"
FORBIDDEN='\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b|\bproof_wanted\b|set_option[[:space:]]+linter\.|^[[:space:]]*(axiom|opaque|constant)[[:space:]]'
SCAN_FILES=(
  "$SRC/SquareIce/Analysis/O2NativeCelwideSpectral.lean"
  "$SRC/SquareIce/Analysis/O2NativeCelwideSpectralClient.lean"
  "$SRC/SquareIce/Analysis/O2NativeCelwideVariance.lean"
  "$SRC/SquareIce/Analysis/O2NativeCelwideVarianceClient.lean"
  "$SRC/tests/square_ice/O2NativeCelwideSpectralAudit.lean"
  "$SRC/tools/O2NativeCelwideInventoryNames.lean"
)
if rg -n "$FORBIDDEN" -- "${SCAN_FILES[@]}" > "$RUN/logs/forbidden-scan.log"; then
  echo "forbidden construct found" >&2
  cat "$RUN/logs/forbidden-scan.log" >&2
  exit 1
else
  status=$?
  [[ $status -eq 1 ]]
  echo "FORBIDDEN_SCAN_OK files=${#SCAN_FILES[@]} rg_status=1" > "$RUN/logs/forbidden-scan-status.log"
fi

# Positive and negative scanner oracles.  A missing/read error is never
# confused with rg's ordinary no-match status 1.
printf 'axiom bad : False\n' > "$RUN/oracles/forbidden.lean"
if rg -n "$FORBIDDEN" "$RUN/oracles/forbidden.lean" > "$RUN/logs/oracle-forbidden.log"; then
  echo "NEGATIVE_SCAN_ORACLE_OK rg_status=0" >> "$RUN/logs/forbidden-scan-status.log"
else
  status=$?
  echo "negative scanner oracle failed with rg_status=$status" >&2
  exit 1
fi
if rg -n "$FORBIDDEN" "$RUN/oracles/definitely-missing.lean" > "$RUN/logs/oracle-missing-rg.log" 2>&1; then
  echo "missing rg oracle unexpectedly matched" >&2
  exit 1
else
  status=$?
  [[ $status -eq 2 ]]
  echo "MISSING_READ_ORACLE_OK rg_status=2" >> "$RUN/logs/forbidden-scan-status.log"
fi
: > "$RUN/oracles/empty.lean"
python3 - "$RUN/oracles/invalid-utf8.lean" <<'PY'
from pathlib import Path
import sys
Path(sys.argv[1]).write_bytes(b"theorem bad := \xff")
PY
for name in empty invalid-utf8 definitely-missing; do
  if printf '%s\n' "$RUN/oracles/$name.lean" | python3 "$SRC/tools/source_gate.py" check > "$RUN/logs/oracle-$name.log" 2>&1; then
    echo "source gate oracle unexpectedly accepted $name" >&2
    exit 1
  fi
  echo "SOURCE_GATE_NEGATIVE_OK name=$name" >> "$RUN/logs/forbidden-scan-status.log"
done
if printf '%s\n' "$RUN/oracles" | python3 "$SRC/tools/source_gate.py" check > "$RUN/logs/oracle-read-directory.log" 2>&1; then
  echo "source gate accepted a directory" >&2
  exit 1
fi
echo "SOURCE_GATE_READ_ORACLE_OK directory=1" >> "$RUN/logs/forbidden-scan-status.log"

# A BASE-only overlay cannot rescue the new imports from an old OLean.
mkdir -p "$RUN/oracles/base-only-lib/lean"
cp -as "$BASE/.lake/build/lib/lean/." "$RUN/oracles/base-only-lib/lean/"
printf 'import SquareIce.Analysis.O2NativeCelwideVarianceClient\n' > "$RUN/oracles/OverlayProbe.lean"
set +e
(cd "$UNRELATED" && LEAN_PATH="$RUN/oracles/base-only-lib/lean:$ORIGINAL_LEAN_PATH" \
  lean -R "$RUN/oracles" -DwarningAsError=true "$RUN/oracles/OverlayProbe.lean") \
  > "$RUN/logs/oracle-overlay.log" 2>&1
status=$?
set -e
[[ $status -ne 0 ]]
rg -n 'does not exist|object file|unknown module' "$RUN/logs/oracle-overlay.log" \
  > "$RUN/logs/oracle-overlay-status.log"
echo "OVERLAY_NEGATIVE_ORACLE_OK" >> "$RUN/logs/forbidden-scan-status.log"

export LEAN_PATH="$RUN/lib/lean:$ORIGINAL_LEAN_PATH"
run_lean() {
  local source=$1 output=$2 log=$3
  mkdir -p "$(dirname "$output")"
  [[ ! -L "$output" ]]
  (cd "$UNRELATED" && lean -R "$SRC" -DwarningAsError=true -o "$output" "$source") > "$log" 2>&1
  [[ -f "$output" && ! -L "$output" && -s "$output" ]]
}

run_lean "$SRC/SquareIce/Analysis/O2NativeCelwideSpectral.lean" \
  "$RUN/lib/lean/SquareIce/Analysis/O2NativeCelwideSpectral.olean" \
  "$RUN/logs/source-spectral-elaboration.log"
run_lean "$SRC/SquareIce/Analysis/O2NativeCelwideSpectralClient.lean" \
  "$RUN/lib/lean/SquareIce/Analysis/O2NativeCelwideSpectralClient.olean" \
  "$RUN/logs/client-spectral-elaboration.log"
run_lean "$SRC/SquareIce/Analysis/O2NativeCelwideVariance.lean" \
  "$RUN/lib/lean/SquareIce/Analysis/O2NativeCelwideVariance.olean" \
  "$RUN/logs/source-variance-elaboration.log"
run_lean "$SRC/SquareIce/Analysis/O2NativeCelwideVarianceClient.lean" \
  "$RUN/lib/lean/SquareIce/Analysis/O2NativeCelwideVarianceClient.olean" \
  "$RUN/logs/client-variance-elaboration.log"

# Coordinator compatibility repair: the accepted integrated SquareIce.olean
# already imports the whole-interior modules. Supply exactly those two allowed
# upstream artifacts inside the overlay before the transitive aggregate test.
for module in RaySpinkaWholeInteriorLimit RaySpinkaWholeInteriorLimitClient; do
  upstream="$REPO/.scratch/main-o123-next6-integration/.lake/build/lib/lean/SquareIce/Probability/$module.olean"
  [[ -f "$upstream" && ! -L "$upstream" && -s "$upstream" ]]
  cp "$upstream" "$RUN/lib/lean/SquareIce/Probability/$module.olean"
done

# Untouched assigned-BASE umbrella plus both new canonical client imports.
cp "$BASE/SquareIce.lean" "$SRC/SquareIce/AssignedBaseAggregate.lean"
printf '\nimport SquareIce.Analysis.O2NativeCelwideSpectralClient\n' >> "$SRC/SquareIce/AssignedBaseAggregate.lean"
printf 'import SquareIce.Analysis.O2NativeCelwideVarianceClient\n' >> "$SRC/SquareIce/AssignedBaseAggregate.lean"
run_lean "$SRC/SquareIce/AssignedBaseAggregate.lean" \
  "$RUN/lib/lean/SquareIce/AssignedBaseAggregate.olean" \
  "$RUN/logs/assigned-base-aggregate.log"

run_lean "$SRC/tools/O2NativeCelwideInventoryNames.lean" \
  "$RUN/lib/lean/tools/O2NativeCelwideInventoryNames.olean" \
  "$RUN/logs/inventory-names.raw.log"
python3 "$SRC/tools/inventory_manifest.py" "$RUN/logs/inventory-names.raw.log" \
  "$RUN/declaration-inventory.json" > "$RUN/logs/inventory-manifest.log"
run_lean "$SRC/tests/square_ice/O2NativeCelwideSpectralAudit.lean" \
  "$RUN/lib/lean/tests/square_ice/O2NativeCelwideSpectralAudit.olean" \
  "$RUN/logs/audit-signatures-axioms.log"
python3 - "$RUN/declaration-inventory.json" "$RUN/logs/audit-signatures-axioms.log" <<'PY'
import json, sys
from pathlib import Path
manifest = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
log = Path(sys.argv[2]).read_text(encoding="utf-8")
count = len(manifest["entries"])
required = {
    "SquareIce.Analysis.O2NativeCelwideSpectral",
    "SquareIce.Analysis.O2NativeCelwideVariance",
    "SquareIce.Analysis.O2NativeCelwideVarianceClient",
}
counts = manifest["module_counts"]
assert all(counts[module] > 0 for module in required), counts
assert log.count("DECLARATION_BEGIN") == count
assert log.count("DECLARATION_END") == count
assert f"AUDIT_OK\tentries={count}" in log
assert "⋯" not in log, "ellipsis found in retained signatures"
assert "sorryAx" not in log
assert "forbidden axiom" not in log
print(f"SIGNATURE_AXIOM_AUDIT_OK entries={count} module_counts={counts}")
PY

ARTIFACTS=(
  "$RUN/lib/lean/SquareIce/Analysis/O2NativeCelwideSpectral.olean"
  "$RUN/lib/lean/SquareIce/Analysis/O2NativeCelwideSpectralClient.olean"
  "$RUN/lib/lean/SquareIce/Analysis/O2NativeCelwideVariance.olean"
  "$RUN/lib/lean/SquareIce/Analysis/O2NativeCelwideVarianceClient.olean"
  "$RUN/lib/lean/SquareIce/AssignedBaseAggregate.olean"
  "$RUN/lib/lean/tools/O2NativeCelwideInventoryNames.olean"
  "$RUN/lib/lean/tests/square_ice/O2NativeCelwideSpectralAudit.olean"
)
for artifact in "${ARTIFACTS[@]}"; do
  [[ -f "$artifact" && -s "$artifact" && ! -L "$artifact" ]]
done
sha256sum "${ARTIFACTS[@]}" > "$RUN/integrity/native-artifacts.sha256"

[[ $(rg --files --hidden --no-ignore "$SRC" | wc -l) -gt 0 ]]
rg --files -0 --hidden --no-ignore "$SRC" | sort -z | xargs -0 -r sha256sum \
  > "$RUN/integrity/new-source.after.sha256"
python3 - "$RUN/integrity/new-source.before.sha256" "$RUN/integrity/new-source.after.sha256" <<'PYCOMPARE'
from pathlib import Path
import sys
before = Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
after = [line for line in Path(sys.argv[2]).read_text(encoding="utf-8").splitlines()
         if not line.endswith("/AssignedBaseAggregate.lean")]
assert before == after, "copied source changed during reproduction"
print("COPIED_SOURCE_UNCHANGED")
PYCOMPARE
python3 "$REPO/scripts/check_pinned_dependencies.py" > "$RUN/integrity/dependencies.after.log"
cmp "$RUN/integrity/dependencies.before.log" "$RUN/integrity/dependencies.after.log"
python3 "$SRC/tools/state_manifest.py" tracked "$BASE" "$RUN/integrity/base-tracked.after.json"
python3 "$SRC/tools/state_manifest.py" cache "$BASE" "$RUN/integrity/base-cache.after.json"
python3 "$SRC/tools/lean_path_manifest.py" "$ORIGINAL_LEAN_PATH" "$RUN/integrity/lean-path-cache.after.json" \
  > "$RUN/integrity/lean-path-cache.after.log"
cmp "$RUN/integrity/base-tracked.before.json" "$RUN/integrity/base-tracked.after.json"
cmp "$RUN/integrity/base-cache.before.json" "$RUN/integrity/base-cache.after.json"
cmp "$RUN/integrity/lean-path-cache.before.json" "$RUN/integrity/lean-path-cache.after.json"
{
  echo "BASE=$BASE"
  echo "HEAD=$EXPECTED_HEAD"
  echo "LEAN=$LEAN_DESCRIPTION"
  echo "MATHLIB=$EXPECTED_MATHLIB"
  echo "MANUSCRIPT_SHA256=$EXPECTED_PAPER"
  echo "TOOLCHAIN_SHA256=$EXPECTED_TOOLCHAIN"
  echo "MANIFEST_SHA256=$EXPECTED_MANIFEST"
  echo "STATE_SHA256=$EXPECTED_STATE"
  echo "LOCK=$LOCK"
  echo "MEMBER_ROOT=$MEMBER_ROOT"
  echo "SHARED_PARENT=$(realpath "$MEMBER_ROOT/..")"
  git -C "$BASE" status --porcelain=v1 --untracked-files=no
} > "$RUN/integrity/base-status.after.txt"
cmp "$RUN/integrity/base-status.before.txt" "$RUN/integrity/base-status.after.txt"
sha256sum "$RUN/integrity/"*.json "$RUN/integrity/"*.sha256 "$RUN/declaration-inventory.json" \
  > "$RUN/integrity/RUN_HASHES.sha256"

cat "$RUN/logs/source-gate.log"
cat "$RUN/logs/forbidden-scan-status.log"
cat "$RUN/logs/inventory-manifest.log"
tail -n 1 "$RUN/logs/audit-signatures-axioms.log"
echo "REPRODUCE_OK run=$RUN native_oleans=${#ARTIFACTS[@]} base_commit=$EXPECTED_HEAD"
