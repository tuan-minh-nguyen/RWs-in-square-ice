# SMX7M124R integration — paired recursion, real wide client, boundary and insertion moments

Base: `9da6a362bc7b2a53da7bfec52d7a5320c95b2f32` on `main`.
Toolchain: Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
O4 was not modified.

## Accepted mathematical scope

All four submitted packages were read and their reproducers rerun by the
coordinator. Acceptance applies to the declarations and retained inputs below,
not to the complete coupling, `celwide`, `celall`, `qrate`, QIP, `MainMomentStatement`
or `thm:main`.

### m1: stopped paired adaptive source recursion

`Probability/RaySpinkaPairedAdaptiveRecursion` and its client construct an
explicit equivalence between the genuine zero-boundary interior and the planar
signed carrier, with exact uniform-law transport. The paired transition calls
both actual `sourceSimpleNext?` selectors. It continues only on both successful
steps, common enclosure, common normalization shift and literal post-shift
absolute domination. Its fuel-indexed iterates and traces consume the previous
survivor; diagonal continuation proves nonvacuity, and each surviving coordinate
is identified with the corresponding actual single-source stopped iterate.
The common-zero splice agrees on the whole current enclosed domain. The
radius-six/radius-four client identifies the deterministic retained exterior
and depth-zero full high current-height marginal with the actual stopped law.
The explicitly constructed product law separates that retained high exterior
from the whole low output.

This does not prove a positive paired-survival probability, fresh conditional
uniform laws at later depth, protected enclosure/scale decrement, full
revelation-history identification, a whole-region power, `celcoupl` or `celmix`.

### m2: actual weighted insertion-defect fourth-moment budget

`Analysis/O3WideCorrectorInsertionMoments` and its native client bound the
expectation of the complete `tileMass`-weighted `insertionDefectEnergy` sum.
The proof retains macro primal/dual defects, both `ν` normalizations, raw added
and old streams, the centered projected old corrector and all three fourth-
moment square-root products. Finite-range maps provide the integrability used
to interchange the finite tile sum and integration. A constant stream on the
zero-boundary corrector belongs to `solZero`; its potential projection kills
exactly the center, not an arbitrary nonconstant residual. The variational old
corrector bound and fourth-power form retain factors 48 and 768 and use the
actual coherent native fourth-moment input.

This is a quantitative `celpatch` inequality, not its numerical `C*sbar^(-30)`
corollary. Slow macro moments, raw macro primal moments, source/center
oscillations and final scale/exponent conversion remain.

### m3: exact macro boundary comparison and absorption

`Analysis/O3WideMacroBoundaryComparison` proves zero weighted glue of the
tile/global stream discrepancies and hence exact cancellation of the summed
cross term. With every tile mass and restriction retained,
`Σ tileEnergy = globalEnergy + s⁻¹*tileStreamBoundaryDefect`.
Under the explicit boundary budget and wide-window hypotheses it derives
`12 log s ≤ log r`, hence `s^12 ≤ r`, and absorbs the complete boundary error
into `(2L)*log s/(ν*s)`. The actual cutoff-one expectation clients integrate
the exact identity rather than assuming local integrability separately.

The expectation bound and integrability of the complete weighted defect remain
explicit hypotheses to the statistical client. The proof does not supply that
fourth-moment estimate, old-cell expectation or final assembly.

### m4: real fixed-ratio native transverse estimate

`Analysis/O2NativeCelwideFixedRatioReal` and its client construct global
`K>0`, both strict display-constant positivities, `N₀` and `M₀>0`. For every
`n≥N₀`, `m≥n` and real `q,R',ℓ` satisfying the literal ratio and width
conditions, with `h=log(R'/dyadicScale n)`, they prove
`(4P.mass.toReal²)/(4log128)*h ≤ T/2 ≤ (2K/log2)*h`.
Radius products give `1≤R'/ρ≤4*q^(s+d)`; positive-log telescoping gives
`h/2≤Lcore≤h`. The choice `B=2(c+Cerr)*log128/c` and
`M₀=2(s+d)+2(log4+B)/log2` supplies both exterior conversion and error
absorption. Averaging radii, regularization, Dirichlet and large-window budgets
are proved from the established native inputs, not reintroduced as hypotheses.

The actual `D,E,hradius,hcross,S,P,a,s,d` inputs and `10<E.beta` remain. This
is not yet an identification of the full `celwide.variance`, its scalar/corrector
assembly, `celwide`, full DKKLM realization or the main theorem.

## Independent reproduction

Logs `SMX7M124R_M{1,2,3,4}_COORDINATOR_REPLAY.log` record fresh coordinator
runs against the pinned base. All four exited zero. Timings and audit entries:

| package | elapsed | peak RSS KiB | audited declarations |
|---|---:|---:|---:|
| m1 | 10.04 s | 7,617,908 | 190 namespace-prefix entries |
| m2 | 13.64 s | 7,717,168 | 47 module-attributed entries |
| m3 | 13.73 s | 7,649,276 | 17 module-attributed entries |
| m4 | 31.07 s | 7,707,852 | 22 module-attributed entries |

m2–m4 have zero private entries or metadata-only gaps. m1's namespace-prefix
audit enumerates every selected environment constant and reports full
signatures/`collectAxioms`; it found no private-name entries. Across packages,
only `propext`, `Classical.choice` and `Quot.sound` occur.

## Integrated checks

Explicit `SquareIce.Analysis.*` imports replace the m2/m4 umbrella imports;
m2 additionally imports `Components.CumulativeChangingCellGaugeStatistics` for
the actual interval-field measurability lemma. The earlier m3/m1 source imports
were already explicit. Test files retain `import SquareIce`, compiled after the
new production modules. All eight new source/client modules and the umbrella
are registered in the dependency-aware build; all four audit files occur
exactly once in the registry.

The final dependency-aware cache-assisted build,
`BUILD_SMX7M124R_M1_M2_TARGETED.log`, reports **2,246 local modules**. The m4
milestone passed 2,240 sources and its focused audit; m3 then passed 2,242.
The failed explicit-import attempt is retained as
`BUILD_SMX7M124R_M1_M2_IMPORT_FAILED.log`; the necessary defining import was
added and the build and both audits rerun successfully.

Focused audit runs:

- `verification/run-SMX7M124R-m4-targeted.log`: 1 of 1,377 audits, 2,240 sources;
- `verification/run-SMX7M124R-m3-targeted.log`: 1 of 1,378 audits, 2,242 sources;
- `verification/run-SMX7M124R-m1-m2-targeted.log`: 2 of 1,380 audits, 2,246 sources.

Each selected audit was freshly elaborated; no target reused a cached result.
All 1,380 registry entries are unique. These were initially targeted increments
after the complete 2,238-module/1,376-audit gate in
`SMX7HNMD8_FULL_VERIFICATION.md`.

A subsequent complete gate now covers all **2,246 modules and 1,380 audits**;
all 1,380 recovered per-file logs equal their references. Its interruption,
recovery, archive and exact procedure are disclosed in
[SMX7M124R_FULL_VERIFICATION.md](SMX7M124R_FULL_VERIFICATION.md). This is
cache-assisted local verification, not a cold rebuild or hosted CI. The
mathematical scope boundaries above are unchanged.
