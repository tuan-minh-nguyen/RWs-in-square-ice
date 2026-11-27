# `smwyaacag`: accepted scope and integration record

## Status

The four bounded submissions of `smwyaacag` were accepted. Their private
reproduction scripts have passed against root commit
`0ed055775b293a20a43872a4cf45c54b731fc0cf`. All nine source modules have been
integrated and the 1,250-module dependency-aware root build has passed. All
these modules subsequently passed the complete **1,258-module / 828-audit**
registry, alongside the next four accepted submissions. The attempted
1250-module integration's 824-audit continuation exposed a private N4 audit import; after replacing it by
the canonical root path, the fixed audit and the three other new audits were
elaborated individually before the successful 1,258-module global gate.

**`qip`, `thm:main`, full O1 and `MainMomentStatement` remain unproved.** The
results below are supporting theorems with the exact retained premises stated;
none identifies the intended full-plane geometric law by itself.

## Verified submissions and their exact boundaries

### A. Joint coherent E3 transport (m1, accepted)

- `SquareIce/Components/NativeJointComponentDLR.lean`
- `SquareIce/Components/NativeJointComponentDLRClient.lean`
- `tests/square_ice/NativeJointComponentDLRAudit.lean`

`coherentE3Input_of_all_native_flips` constructs `CoherentE3Input D` from
`MeasurePreserving (boundedComponentFlip i.1 i.2) D.π D.π` for every odd-face
seed, on one and the same measure. Complete whole-environment flip words
preserve selected geometry and good seeds. Duplicate marked seeds are grouped
by physical component, and the induced additive parity quotient is proved
surjective. Finite uniform averaging, coherence transport and restricted-event
integration give the exact actual/fair observable identity, with integrability
checked rather than using a default-zero integral. Real clients instantiate
the balanced-plane sign law and band covariance consumers.

This does **not** construct those per-seed DLR invariances on the intended E1
law. It does not prove independent geometry, an automatic base-measure (as
distinct from measure-valued general transport) factorization, or any
radius/arm input. There are 35 core/generated/client audit pairs in the
submission; 33 use only the three normal logical axioms and two omit
`Quot.sound`.

### B. Scalar-promotion obstruction and phase path dictionary (m3, accepted)

- `SquareIce/InfiniteVolume/NativeUnphasedPromotionObstruction.lean`
- `SquareIce/InfiniteVolume/NativePhaseCumulativePathDictionary.lean`
- `SquareIce/InfiniteVolume/NativePhaseCumulativePathDictionaryClient.lean`
- `tests/square_ice/NativePhaseCumulativePathDictionaryAudit.lean`

The scalar obstruction proves that even covariance, origin agreement and
agreement at one odd face force agreement of the bounded even-covariant and
covariant fields at every face. This is a precise necessary condition for the
previous four-face scalar promotion route, not a universal impossibility
claim.

The repaired phase dictionary translates the environment and finite paths by
the checkerboard anchor. It proves arbitrary-path endpoint identities at both
phases, exact phase-zero recovery of the unphased field and its four requested
agreements, and full covariance under the phase-augmented action. Real clients
use the balanced-plane model subject to its existing crossing/radius inputs.
The scalar promotion route and the augmented omitted-face complex-$L^2$ bridge
remain separate: this package alone does not discharge hN2 or hN4.

There are 23 canonical audit pairs. The member originally reported hU4/hN4/
coherent E3 as still external to its own direction; those are integrated here
from the other accepted packages, not claimed proved by this one.

### C. Explicit native fourth-moment budget (m2, accepted)

- `SquareIce/InfiniteVolume/NativeN4DyadicBudget.lean`
- `SquareIce/InfiniteVolume/NativeN4DyadicBudgetClient.lean`
- `tests/square_ice/NativeN4DyadicBudgetAudit.lean`

The exact fourth rate is `q = 2^((18-β)/8)`. For amplitude
`K = F₄q/(1-q)`, the tail is `K q^N`, and the budget is
`B₄(ν,β) = (2304/ν)K²`. A least strictly exceeding common index uses base
`min 2 q⁻¹`, so both the native hN2 and hN4 scale inequalities are available.
With the existing crossing-arm/radius interface and cumulative cutoff
dictionary, the native `celmass2N4` bound yields its hN4 shape without merely
passing an `hN4` premise through. Endpoint and nonzero-beta clients test the
normalization, including exact β = 26 calculations.

The geometric arm/radius and changing-cell dictionary inputs remain. Neither
local analytic budget theorem nor either client proves those model inputs,
physical response asymptotics, QIP or the main theorem. There are 36 canonical
source/client audit pairs.

### D. Native square-cell hU4 (m4, accepted)

- `SquareIce/Analysis/CellDirichletSobolevL4.lean`
- `SquareIce/InfiniteVolume/NativeTiledTrialU4.lean`
- `tests/square_ice/NativeTiledTrialU4Audit.lean`

The finite-cell argument establishes a two-coordinate telescoping
vertex-fourth/energy estimate and combines it with zero-boundary Poincare.
The exact joint-law offset integral then controls the fourth moment of the
literal augmented tiled potential. The constant-datum variational competitor
and square-cell scaling give

```lean
augmentedTiledTrialL4_hU4_of_square :
  ‖augmentedTiledTrialL4 D G U ν hν (pair p (s • p))‖^2 /
    (r^2 * s^2) ≤ 4 * correctorGradientConstant ν (finiteRangeFaceAmplitude G)
```

for `0 < r`, `1 ≤ s`, `(U.m : ℝ) = r`, `U.n = U.m` and `‖p‖² = 1`. No
statistical arm/radius, hN4, hN2 or celiso hypothesis is used in this estimate.
The supplied response client still retains exactly those additional premises.

Coordinator independently replayed the direct modules, the nondegenerate 2x2
client and the full-root aggregate, and compared direct/root canonical audit
output. All 29 pairs passed with only `propext`, `Classical.choice` and
`Quot.sound`; root sources/artifacts were unchanged by the private replay.

## Reproduction and integration checks

For every submission in `.ultramath/smwyaacag/m1` through `m4`, the supplied
`reproduce.sh` was run afresh in this handoff. All returned success; the
coordinator then integrated rather than treating member-only OLEANS as root
proofs. Integrated module imports use the canonical `SquareIce.*` paths.

Commands for the root gate:

```bash
export TMPDIR="$PWD/.scratch/tmp"
python3 scripts/build_square_ice.py --incremental \
  > results/formalization/BUILD_1250_dependency_aware.log 2>&1
python3 scripts/verify_square_ice_additions.py --jobs 2 \
  > results/formalization/verification/run-1250.log 2>&1
```

The build commands passed. The attempted 1,250-module registry stopped at the
N4 audit because its header still referred to a private `.ultramath` module.
The successful next checkpoint used 1,258 modules and 828 audits; see
[SMWYBBVKF_INTEGRATION.md](SMWYBBVKF_INTEGRATION.md) for the exact completed
registry commands, counts and retained failed-build records. No passing
standalone 824-audit log is claimed.
