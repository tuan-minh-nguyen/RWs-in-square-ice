# SMX6DB2ZF eight-package full verification

Verified mathematical source:
`32e7548178f990e7660e4ad26503d6762c689738`, a descendant of published `main`
`cfa53aea7f98784651896242aae40fbb14b098a5`.

The evidence commit containing this record changes no Lean source, audit
source, verifier registration, dependency pin or manuscript. The exact bounded
package scopes are in `SMX6DB2ZF_M8_INTEGRATION.md`,
`SMX6DB2ZF_M7_INTEGRATION.md`, `SMX6DB2ZF_M3_INTEGRATION.md`,
`SMX6DB2ZF_M2_INTEGRATION.md`, `SMX6DB2ZF_M1_INTEGRATION.md`,
`SMX6DB2ZF_M4_INTEGRATION.md`, `SMX6DB2ZF_M5_INTEGRATION.md`, and
`SMX6DB2ZF_M6_INTEGRATION.md`.
Eight accepted packages contribute **16 modules and eight dynamic registered
audits**. This does not complete O1--O3, QIP, `MainMomentStatement`, `thm:main`
or the manuscript.

## Complete gate

`BUILD_SMX6DB2ZF_FULL_HLFET.log` and
`verification/run-SMX6DB2ZF-full.log.xz` record the gate at the mathematical
source above:

* **2,103 modules** are valid for exact dependency-aware cache keys;
* **1,315 unique registered audits** executed and passed, scanning every local
  Lean source;
* **327 Lean invocations**, including reference-repair replays;
* 1,026 safe audits in 33 bundles and 289 independent audits;
* 864 reference-covered logs byte-identical after five required independent
  mismatch replays;
* 451 additional freshly executed audits without supplied references;
* only `propext`, `Classical.choice`, `Quot.sound` in audited declarations;
* audit runtime **30m46.62s**, two workers, 14,336 MiB memory budget and
  maximum resident set 7,726,924 KiB;
* no Lean source, audit source, registration or pin changed during the gate.

The full build log says all 2,103 modules were already valid for the exact
dependency cache key after their individually checked targeted builds. This is
**exact-cache-assisted, not cold/cache-free**. Every accepted package also had
an independently rerun native warning-fatal reproducer, exact base/pin/source
checks, correct swarm lock, fail-closed scanner tests, assigned-BASE aggregate
compatibility, and a complete dynamic compiler-attributed inventory with full
available @ signatures and individual axiom checks for every entry. Private
and metadata-only entries were retained, not filtered out, before those
inventories were registered.

`SMX6DB2ZF_FULL_VERIFICATION.sha256` has exactly one entry per registered audit
log. Running `sha256sum -c` from this worktree passed all **1,315** entries.
`verification/SMX6DB2ZF-sha256-check.log` retains the output.

### Full-log archive and integrity

| Field | Value |
|---|---|
| Raw path before archiving | `.scratch/smx6db2zf-full-gate/run-SMX6DB2ZF-full.log` |
| Raw bytes / lines | 196,085,397 / 2,571,656 |
| Raw SHA-256 | `feb87dc247a6726d5bf366bcf85abd8c0da053de461964177ad05e8ca3de257e` |
| Compressed path | `verification/run-SMX6DB2ZF-full.log.xz` |
| Compressed bytes | 2,109,780 |
| Compressed SHA-256 | `a090c0ed3acca09684e05c8e8062fada1009539f20ffff2e0f10621805eaa841` |

`xz -t` passed and hashing a fresh decompression reproduced the raw SHA-256.
See `verification/run-SMX6DB2ZF-full.sha256` and
`verification/run-SMX6DB2ZF-full-summary.log`.

Lean remains 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Mathlib
remains `0df444a360eaa60ab8c11dca51a86af692955474`, and the manuscript,
`lean-toolchain` and `lake-manifest.json` hashes remain respectively
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`,
`3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71`,
and `13443a4f7f6cd5ff256ad0a3e064e3b153a0c55d7090777bba25d3c2de27cf56`.

## Integration and inventory

| Member | Integrated source revision | Dynamic inventory entries |
|---|---|---:|
| m8, first corrector raw matrix | `fd4d6aa92905215cec3c5b71a25d285979876ce9` | 23 source + 2 client |
| m7, changing-terminal covariance | `0f0e0ba738f808e3ce0d141a66b0394ed5f8a9b5` | 19, including 3 private |
| m3, normalized circuit-law join | `f0af1c67087de081dfe81a39b4b4759a5ea6b5ad` | 7 |
| m2, support-aware protective numerator | `9a52f275a685f3bbd82b5068f2aed5ac1884f0da` | 8 |
| m1, exterior-side characterization | `91ce74489baac4768371e6c0f8aeed393246fc50` | 68 = 54 signatures + 14 metadata-only |
| m4, measurable exterior selection | `d68343ef64e8558f591ebc17837b77c804dc7a9b` | 52 = 49 selector + 2 native-client + 1 moment-client |
| m5, rough normalized outer moment | `5b650056e981b7f09b4fcaa842492d1e2eb40c2f` | 26 = 20 explicit + 6 generated |
| m6, backward coefficient twelve | `32e7548178f990e7660e4ad26503d6762c689738` | 4 main + 1 client |

## Verified mechanisms and their precise limits

1. **First corrector raw matrix.** `rawFirstCorrectorMatrix_eq_phaseFaceMap`
   identifies the literal four-row `streamGradientKernelOne` convolutions with
   the exact native positive-mass face dictionary. The whole matrix has the
   established Hodge `massZeroFaceOne` as its strong product-$L^2$ limit on an
   actual augmented model, with `sqrt 5` norm bound and exact augmented
   covariance. A common nonzero `BalancedPlaneLimit` client places both
   corrector matrices on one source. This is not operator-norm convergence,
   summable mass-zero kernels, general $L^p$/CCW transfer, or O2 completion.
2. **Changing-terminal covariance.** The corrected observable is genuinely
   time-dependent, and the exact residual retains both corrector endpoints and
   occupied drift. Cauchy--Schwarz and polarization remove remaining product
   and mixed-entry estimates. `changingTiledTrialObservable` varies its field,
   rectangle, mass and datum with time and is real-valued.
   `NormalizedIdentityCovariance` follows only under explicit `hM`, `hE`,
   `hdiag`, `hplus` and corrector-drift $L^2$ limits. Common predictable
   covariation, tightness, FCLT, J1 and `qip` are not proved.
3. **Normalized circuit-law join.** The exterior-support and homogeneous Markov
   identities transport the literal 44-level fibre count to a global
   positive-contour unit-weight ENNReal ratio. The small-scale real bound and
   that count join at the common minimum of the small-scale constant and
   `δ`, with one `(r,R)` and `R = smallScaleOuter r = 2*r+3`. The period-32
   client uses only the small branch; positivity requires `δ>0`. The
   large-scale counting bound and positive `δ` remain inputs, not conclusions.
   This is not (330)/(331) or a supplied high-height statistic.
4. **Support-aware protective numerator.**
   `SupportRepair.zeroWindingExterior_blocking_of_partialNegativeCircuit_support`
   proves the unchanged adaptive-kernel bound under support-restricted event
   identities, positive conditional mass and the actual homogeneous lower
   bound. PMF support intersection preserves real mass. The native period-32
   client proves both the supported lift identity with preserved real mass and
   failure of its unrestricted raw analogue. **Later protective work must not
   erase the support restriction or default to an unrestricted raw fibre/lift
   equality.** No global decrement, constructive protective path, uniform `δ`,
   or support-free event identity follows.
5. **Complete exterior-side characterization.**
   `mem_planarExternalBoundary_iff_planarExteriorSideData` and
   `planarExternalBoundaryEdges_eq_planarExteriorSideData` prove exhaustion and
   reverse inclusion in all four coordinate normal forms and both endpoint
   orientations. A filled-neighbourhood argument distinguishes the unbounded
   exterior from bounded holes; closed diamonds and segments prove reverse
   inclusion. The client handles all sixteen native oriented edges and an
   explicit nonvacuous northeast cut. Degree-four face pairing, an ordered
   simple circuit, global circuit exhaustion, parent Jordan nesting/sign
   reversal, and circuit-valued measurable selection remain missing.
6. **Finite-record measurable exterior selection.** The rightmost face is
   selected by least `Denumerable` code using `Nat.find`; its specification and
   measurability are proved on finite components. The dependent-`dite` or-zero
   extension is measurable, but zero has no meaning on infinite components.
   The selected interface has genuine outside and literal planar external-edge
   membership, exact dual adjacency, exterior zeros and nonzero inner value.
   A countable AE intersection supplies these records on the existing
   realization while preserving older `X`, `DKKLMFullPlaneInterface`, `hcross`,
   `P`, `L` and cell conditions. This is not an ordered parent, degree-four
   pairing, Jordan nesting or complete intended-model package; its coherent
   current moment consumer is not new smallness or parent statistics.
7. **Rough normalized outer moment.** With
   `K = (18 + 128*C*L^2)*s^2`, the corrected coherent inputs yield raw coarse
   quadratic bound `K`, centred-variance bound `2*K+2` and mean bound
   `sqrt K + 1`. The finite four-by-four entry estimate produces
   `coherentOuterErrorBudget C L s = 256*(2*K+2+(sqrt K+1)^2)`, bounding the
   exact nested-cell second moment and supplying positive `ε = sqrt(budget)`
   in the literal `hOuter` shape. This is a genuine rough statistical
   dependency, **not smallness**: no `ε<1`, useful `hρθ`, spatial mixing,
   manuscript-rate `celnewl2`, scale ladder or complete contraction is proved.
8. **Coefficient twelve for the annealed backward interval.** The residual is
   terminal minus completed plus unfinished-age drift. The weighted square
   inequality gives `H ≤ 4Q+2R+4D`; existing stopped budgets yield `12A`, and
   exact Poisson mass recombination gives
   `H ≤ 12*A + ofReal((4-3*exp(-2*T))*D)`. The positive-count form is
   `12*A + 4*D*P(N_T ≠ 0)`. The native fixed-bond physical current client is
   included, with the measure, stopping time, left-limit process, completed
   adjoint reversal and drift unchanged. Coefficient 8, quenched `hpositive`,
   original `hback` and QIP remain unproved.

The solved `smx6db2zf` board records only these eight bounded accepted
packages. Whole ordered exterior parents and nesting, a genuine
highest/protective path, native high-height statistics and their normalized
global join, outer-error smallness and mixing, the quenched coefficient-eight
backward estimate, remaining physical/primary-moment dependencies, common
predictable statistics, tightness/FCLT/J1, `qip`, `MainMomentStatement` and
`thm:main` remain unproved. A completed registry gate is not completion of the
mathematical objective.

No hidden axiom, foreign OLean, intended-model weakening, obsolete unrestricted
legacy E3 substitution, dependency update or suspended O4 worktree edit is
used. GitHub-hosted CI is separate from this local gate and is not asserted
here.
