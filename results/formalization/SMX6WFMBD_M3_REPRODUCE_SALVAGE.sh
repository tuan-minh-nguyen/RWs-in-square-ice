#!/usr/bin/env bash
set -euo pipefail
MEMBER_ROOT=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
ROOT=$(CDPATH= cd -- "$MEMBER_ROOT/../../.." && pwd -P)
BASE="$ROOT/.scratch/main-o123-next6-integration"
EXPECTED_BASE=9c0ab9e1e20fc36872622327f5f20bed15140895
LOCK="$ROOT/.ultramath/smx6wfmbd/compile.lock"
[[ "$MEMBER_ROOT" == "$ROOT/.ultramath/smx6wfmbd/m3" ]]
[[ -f "$LOCK" && ! -L "$LOCK" && $(readlink -f "$LOCK") == "$LOCK" ]]
[[ $(git -C "$BASE" rev-parse HEAD) == "$EXPECTED_BASE" ]]
[[ $(git -C "$ROOT/.lake/packages/mathlib" rev-parse HEAD) == 0df444a360eaa60ab8c11dca51a86af692955474 ]]
[[ $(lean --githash) == 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 ]]
WORK="$MEMBER_ROOT/.scratch/coordinator-salvage"
PKG="$WORK/package"
rm -rf "$WORK"
mkdir -p "$PKG" "$WORK/logs" "$MEMBER_ROOT/.scratch/tmp" "$PKG/reproduction"
export TMPDIR="$MEMBER_ROOT/.scratch/tmp"
python3 "$MEMBER_ROOT/tools/package_guard_salvage.py" scan "$MEMBER_ROOT"
python3 "$MEMBER_ROOT/tools/package_guard_salvage.py" self-test "$WORK/oracles" > "$WORK/oracles.log"
python3 "$MEMBER_ROOT/tools/package_guard_salvage.py" snapshot "$BASE" "$WORK/base.before.json"
git -C "$BASE" status --porcelain --untracked-files=no > "$WORK/base-status.before"
ORIGINAL_LEAN_PATH=$LEAN_PATH
cp -as "$BASE/." "$PKG/"
for rel in \
 SquareIce/InfiniteVolume/NativeNormalizedCoarseFourth.lean \
 SquareIce/Analysis/O3ContiguousCellCanonicalMean.lean \
 SquareIce/Probability/RaySpinkaWholeRegionCovariance.lean \
 tests/square_ice/M3CellStatisticsSalvageAudit.lean
do
 [[ -f "$MEMBER_ROOT/$rel" && ! -L "$MEMBER_ROOT/$rel" ]]
 [[ ! -e "$BASE/$rel" ]]
 mkdir -p "$PKG/$(dirname "$rel")"
 cp "$MEMBER_ROOT/$rel" "$PKG/$rel"
 cmp "$MEMBER_ROOT/$rel" "$PKG/$rel"
done
cp "$BASE/SquareIce.lean" "$PKG/reproduction/M3Aggregate.lean"
cat >> "$PKG/reproduction/M3Aggregate.lean" <<'LEAN'

import SquareIce.Analysis.O3ContiguousCellCanonicalMean
import SquareIce.Probability.RaySpinkaWholeRegionCovariance
import SquareIce.InfiniteVolume.NativeNormalizedCoarseFourth
open Lean Elab Command in
run_cmd logInfo "SALVAGE-AGGREGATE-OK|SquareIce+three-cell-statistics-modules"
LEAN
STATE=.lake/build/lib/lean/square-ice-build-state.json
rm -f "$PKG/$STATE"
cp "$BASE/$STATE" "$PKG/$STATE"
cmp "$BASE/$STATE" "$PKG/$STATE"
export LEAN_PATH="$PKG/.lake/build/lib/lean:$ORIGINAL_LEAN_PATH"
run_lean() {
 local log=$1; shift
 : > "$log"
 set +e
 (cd / && flock "$LOCK" "$@") > "$log" 2>&1
 local status=$?
 set -e
 echo "exit_status=$status" >> "$log"
 if [[ $status -ne 0 ]]; then cat "$log" >&2; exit "$status"; fi
}
for rel in SquareIce/InfiniteVolume/NativeNormalizedCoarseFourth SquareIce/Analysis/O3ContiguousCellCanonicalMean SquareIce/Probability/RaySpinkaWholeRegionCovariance; do
 out="$PKG/.lake/build/lib/lean/$rel.olean"
 [[ ! -e "$out" && ! -L "$out" ]]
 run_lean "$WORK/logs/$(basename "$rel").log" lean -DwarningAsError=true -DmaxHeartbeats=8000000 -R "$PKG" -o "$out" "$PKG/$rel.lean"
 [[ -f "$out" && ! -L "$out" && -s "$out" ]]
 if rg -n 'error:|warning:|declaration uses .sorry.' "$WORK/logs/$(basename "$rel").log"; then
  cat "$WORK/logs/$(basename "$rel").log" >&2
  exit 1
 else
  status=$?
  [[ $status -eq 1 ]]
 fi
 [[ $(tail -n 1 "$WORK/logs/$(basename "$rel").log") == 'exit_status=0' ]]
done
run_lean "$WORK/logs/audit.log" lean -DwarningAsError=true -DmaxHeartbeats=8000000 -R "$PKG" -o "$WORK/audit.olean" "$PKG/tests/square_ice/M3CellStatisticsSalvageAudit.lean"
run_lean "$WORK/logs/aggregate.log" lean -DwarningAsError=true -DmaxHeartbeats=8000000 -R "$PKG" -o "$WORK/aggregate.olean" "$PKG/reproduction/M3Aggregate.lean"
[[ -s "$WORK/audit.olean" && -s "$WORK/aggregate.olean" ]]
rg -F 'SALVAGE-AUDIT-OK|all-three' "$WORK/logs/audit.log"
rg -F 'SALVAGE-AGGREGATE-OK|SquareIce+three-cell-statistics-modules' "$WORK/logs/aggregate.log"
if rg -n 'error:|declaration uses .sorry.|sorryAx|UNAVAILABLE|noncanonical private|forbidden axioms' "$WORK/logs/audit.log"; then
 echo 'forbidden diagnostic found' >&2; exit 1
else
 [[ $? -eq 1 ]]
fi
python3 "$MEMBER_ROOT/tools/package_guard_salvage.py" check-overlay "$BASE" "$PKG"
python3 "$MEMBER_ROOT/tools/package_guard_salvage.py" snapshot "$BASE" "$WORK/base.after.json"
cmp "$WORK/base.before.json" "$WORK/base.after.json"
git -C "$BASE" status --porcelain --untracked-files=no > "$WORK/base-status.after"
cmp "$WORK/base-status.before" "$WORK/base-status.after"
printf 'SALVAGE-REPRODUCE-OK|base=%s|three sources + dynamic axiom audit + aggregate|BASE unchanged\n' "$EXPECTED_BASE"
