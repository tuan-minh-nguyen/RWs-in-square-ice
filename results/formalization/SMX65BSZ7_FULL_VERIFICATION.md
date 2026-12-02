# SMX65BSZ7 eight-package full verification

Verified mathematical source:
`f08143c982a6ad03d10445b4a62dbe7c07150075`, a descendant of published `main`
`40159175b1c61a982b31393d022917124d200e8e`.

The evidence commit containing this record changes no Lean source, audit
source, verifier registration, dependency pin or manuscript. The exact bounded
package scopes are in `SMX65BSZ7_M4_INTEGRATION.md`,
`SMX65BSZ7_M1_M8_INTEGRATION.md`, `SMX65BSZ7_M5_INTEGRATION.md`,
`SMX65BSZ7_M2_INTEGRATION.md`, `SMX65BSZ7_M3_INTEGRATION.md`,
`SMX65BSZ7_M6_INTEGRATION.md`, and `SMX65BSZ7_M7_INTEGRATION.md`.
Eight accepted packages contribute **18 modules and eight dynamic registered
audits**. This does not complete O1--O3, QIP, `MainMomentStatement`, `thm:main`
or the manuscript.

## Complete gate

`BUILD_SMX65BSZ7_FULL_HLFET.log` and
`verification/run-SMX65BSZ7-full.log.xz` record the gate at the mathematical
source above:

* **2,070 modules** are valid for exact dependency-aware cache keys;
* **1,299 unique registered audits** executed and passed, scanning every local
  Lean source;
* **311 Lean invocations**, including reference-repair replays;
* 1,026 safe audits in 33 bundles and 273 independent audits;
* 864 reference-covered logs byte-identical after five required independent
  mismatch replays;
* 435 additional freshly executed audits without supplied references;
* only `propext`, `Classical.choice`, `Quot.sound` in audited declarations;
* audit runtime **30m35.73s**, two workers, 14,336 MiB memory budget and
  maximum resident set 7,850,012 KiB;
* no Lean source, audit source, registration or pin changed during the gate.

The build log explicitly says all 2,070 modules were already valid for the
exact cache key, after their individually checked targeted builds. The full
build was therefore **cache-assisted, not cold/cache-free**. Every accepted
package also had an independently rerun native warning-fatal reproducer,
protected input/pin hashes, forbidden scans with fatal read failures,
assigned-base aggregate compatibility, full available `@` signatures where
available, per-entry axiom checks and a complete compiler-attributed dynamic
inventory. Metadata-only entries were retained rather than filtered out.

`SMX65BSZ7_FULL_VERIFICATION.sha256` has exactly one entry per registered audit
log. Running `sha256sum -c` from this worktree passed all **1,299** entries.
`verification/SMX65BSZ7-sha256-check.log` retains the output.

### Full-log archive and integrity

| Field | Value |
|---|---|
| Raw path before archiving | `verification/run-SMX65BSZ7-full.log` |
| Raw bytes / lines | 187,133,181 / 2,459,774 |
| Raw SHA-256 | `2673abc172901796f9abf2bc5b6369130cec6f9bae3aa076226f6c67c3319a20` |
| Compressed path | `verification/run-SMX65BSZ7-full.log.xz` |
| Compressed bytes | 2,056,108 |
| Compressed SHA-256 | `e90808c9c5079e6c5173f984d37442da32ab60440fbbc222f9eca3635f6b2530` |

`xz -t` passed and hashing a fresh decompression reproduced the raw SHA-256.
See `verification/run-SMX65BSZ7-full.sha256` and
`verification/run-SMX65BSZ7-full-summary.log`.

Lean remains 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Mathlib
remains `0df444a360eaa60ab8c11dca51a86af692955474`, and the manuscript,
`lean-toolchain`, and `lake-manifest.json` hashes remain respectively
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`,
`3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71`, and
`13443a4f7f6cd5ff256ad0a3e064e3b153a0c55d7090777bba25d3c2de27cf56`.

## New verified mechanisms and precise limits

1. **Common dyadic AE realization.** Native finite geometry, external
   cut/dual-graph conversion, supplied nesting/sign families, limits/flips,
   coherent E3 and radius/count/protective laws share one common-limit AE
   realization. Exterior-parent `X`, its supplied DKKLM interface, crossings
   and protective event remain external inputs. This is not parent
   construction or a complete intended-model package.
2. **All-orientation exterior edge inclusion and canonical mass-zero matrix.**
   Every literal external edge of the elementary planar component is an actual
   dual-interface edge under every diagonal orientation. This is not reverse
   inclusion, exhaustion, ordering or parent nesting. Separately, the B1A2
   mass-zero symbol limit, canonical east/diagonal operators and four-row raw
   matrix strong convergence are proved with augmented covariance and a
   square-root-five bound. This is not operator-norm convergence, summable
   mass-zero transfer, general Lp/CCW or scalar `eq:mul2`.
3. **Protected probability bound.** The protected exceptional event has a
   circuit-plus-Chebyshev estimate with the actual strict two-orientation arm
   law and coherent interval moments. The protected recursion consumes the
   square root of this estimate. Old coarse bounds, new `herror`, scale
   admissibility, statistical interfaces and protective positivity remain.
4. **Lower-witness detours.** One removed vertex below every retained upper
   vertex suffices for the strict exponential vertical-rank decrease, even
   with interlaced ranges. A native flat-odd self-avoiding client proves the
   old horizontal separation impossible for its explicit interlaced detour.
   This is not the global planar above-region decomposition, DKKLM-highest
   theorem, below-path exterior stability or protective decrement.
5. **Bounded-scale both-zero circuit law and nesting.** The exact E8 window
   Markov identity transports the fixed negative-circuit bound to the literal
   both-zero law conditional only on the positive reveal. The explicit
   positive constant is uniform over centres/domains/`4≤r≤N` on even tori,
   and the period-32 client discharges its premises on the actual model.
   Disjoint signed circuits with a common Jordan interior now nest, covering
   the 44-level family. The large-scale high-height estimate and its join
   with this half remain open; this is not full (330)/(331).
6. **Original annealed backward real interval.** Countwise exact reversal,
   annealed summation and one full-adjoint stopped Doob argument control
   original finite-real-interval maxima, including unfinished ages, terminal
   energy and zero/positive count recombination. The native tiled current
   consumer uses the actual fixed-bond bound. The total bound is `18*A+4*D`,
   not sharp `8I+(2-exp(-2T))D`; original quenched `hpositive`, literal
   `hback` and coefficient eight remain open.
7. **Changing-cell normalization and recursive output.** Exact cell-anchor
   augmented translation carries independent-offset statistics to the fair
   score; normalized dual energy equals the old-scale equator residual and
   normalized outer error controls the current residual. The derived defect
   bound retains its current square, with the exact inverse-flux change bound.
   The native recursion client preserves `K/d/Mn/R/E` and its actual nested
   event. `hinitial`, `hOuter`, `hρθ` and the recursion statistical inputs
   remain explicit; this is not `celshort`, `celwide`, `celall` or O3.
8. A solved `smx65bsz7` board records only those eight bounded accepted
   packages. Whole exterior parents and nesting, intended-model assembly,
   DKKLM-highest/protective computation, the global circuit law, changing-cell
   probabilistic statistics, sharp reverse-channel estimates, remaining
   physical multipliers, common predictable brackets, tightness/FCLT,
   `qip`, `MainMomentStatement` and `thm:main` remain unproved.

No hidden axiom, foreign OLean, weakened intended model, legacy unrestricted
E3 input, dependency update or suspended O4 worktree edit is used. GitHub-
hosted CI is a separate check not asserted by this local verification record.
