#!/usr/bin/env bash
# Run on a GitHub-hosted Linux runner, after fetching pinned Lake dependencies.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RUNNER_TEMP:?RUNNER_TEMP is required}"
: "${MATHLIB_CACHE_DIR:?MATHLIB_CACHE_DIR is required}"
diagnostics="$RUNNER_TEMP/square-ice-ci"
mkdir -p "$diagnostics"
python3 scripts/mathlib_imports.py > "$diagnostics/mathlib-imports.txt"
mapfile -t modules < "$diagnostics/mathlib-imports.txt"
test "${#modules[@]}" -gt 0
probe="$RUNNER_TEMP/SquareIceMathlibProbe.lean"
printf 'import %s\n' "${modules[@]}" > "$probe"
printf 'Checking %s Mathlib import roots\n' "${#modules[@]}"
report() {
  df -h . "$RUNNER_TEMP" || true
  du -sh "$MATHLIB_CACHE_DIR" .lake/packages/mathlib/.lake/build 2>/dev/null || true
}
trap report EXIT
report
# A restored dependency cache still has to pass the actual import probe.
# Never treat a cache hit as verification of the current source imports.
if lake env lean "$probe"; then
  echo "All required imports elaborate with the existing compiled dependencies."
  exit 0
fi
# A cache download can fail partially, or report success with missing files.
# The real criterion is whether the required imports elaborate.
for attempt in 1 2 3; do
  printf '\nMathlib cache attempt %s\n' "$attempt"
  if timeout 20m lake exe cache get "${modules[@]}"; then
    if lake env lean "$probe"; then
      rm -rf -- "$MATHLIB_CACHE_DIR"
      echo "Mathlib imports verified from the pinned cache."
      exit 0
    fi
  fi
  report
  # The cache directory belongs only to this run. Do not delete unpacked
  # artifacts or dependency sources: the next attempt may reuse them.
  if [ "$attempt" -lt 3 ]; then
    sleep 10
  fi
done
echo "::warning::Mathlib cache unavailable or incomplete; compiling required modules from pinned sources."
rm -rf -- "$MATHLIB_CACHE_DIR"
targets=()
for module in "${modules[@]}"; do
  targets+=("+$module")
done
# Bound the fallback so a failed dependency setup cannot consume the entire
# verification job. A source-build failure remains a real CI failure.
timeout 80m lake build "${targets[@]}"
lake env lean "$probe"
echo "Mathlib imports verified after source compilation."
