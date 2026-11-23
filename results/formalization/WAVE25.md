# Wave 25: supported two-point coupling, bounded bands, and residual energy

## Verification status

The completed global checkpoint is **254 modules / 116 audits**: 219 `SquareIce`
source modules plus the umbrella and 34 vendored Carleson modules. The ten
further source modules and eight further audits from the seven accepted
directions of `smwqwhvd5` all passed in the integrated tree. `BUILD_254.log`
ends with `Built 254 local SquareIce/Carleson modules.`;
`verification/run-254.log` ends with `Verified 116 audits and scanned 254 local
Lean source files.` Only `propext`, `Classical.choice`, and `Quot.sound` occur
in the audited declarations. Board status and these bounded integrations are
not a proof of `thm:main` or a uniform small-mass response.

## Concrete schedule and conditional supported CBC

`TorusLimit/FinitePeriodicSchedule.lean` constructs a finite round-robin schedule
with positive cardinal period, surjectivity and cofinality, specialized to
`Vertex n`. `TorusLimit/AdaptedProfileSupportedCBC.lean` combines that schedule
with adapted-profile connectivity and the supported convergence theorems.
Its comparison results still take `SupportedAdaptedLocalCBC`: the literal nested
nonnegative boundary order plus an ordered local coupling at every supported
ordered source pair. This discharges the schedule and connectivity inputs, not
the all-pairs coupling or arbitrary-geometry normal-form extraction; it is not
unconditional global CBC.

## Supported sampled couplings

`SupportedSampledCouplingDichotomy.lean` rebases the lower-anchor
common-neighbour criterion to the actual supported sample on either side. In
the `m,r >= 2` common-neighbour branch it proves existence exactly when
`q <= p` or `m + 2 <= r`. Sampled order at a common neighbour also gives the
lower-anchor order and `m <= r`, including the lower-source/upper-target case.
Other neighbour geometries and global convergence are outside its scope.

`AdaptedRawSupportedCommonNeighbours.lean` gives a related supported-pair
criterion with a deterministic `(p,q) = (1,0)` disjunct and proves both margin
obstructions. Under its shared-neighbour and sampled-order hypotheses, that
extra disjunct is redundant: sampled order already forces `m <= r`, and in the
deterministic case `q = 0 <= 1 = p`. It is not counted as a new realizable
regime.

`AdaptedRawSupportedTwoPointAssembly.lean` is the substantive assembly result.
For actual supported insertion/common normal forms it proves:

* insertion/insertion unconditionally under the nested nonnegative boundary
  order, retaining the exact changing-component raw ratios;
* insertion/common iff `q <= p` or `3 <= r`, including necessity;
* common/common iff `q <= p` or `m + 2 <= r`;
* no ordered common/insertion sample, by the shared-neighbour inequality.

This is exhaustive for those supplied normal forms only. It does not derive
such normal forms from arbitrary profiles and does not cover deterministic,
zero or unequal-neighbour fibres.

## Actual band bounds, a weaker interface, and translation

`Components/BoundedActualBand.lean` proves that every finite actual component
potential is bounded by its dual radius, using a horizontal exit path and
exterior zero-connectivity. Combined with the literal active-fibre cardinality
bound, this gives a deterministic uniform bound for the signed same-scale band,
an integer-sum formula and finite range **at each fixed face**. It does not
revive finite range of the whole lattice-field function.

`SameScaleBoundedRealization` removes that defective whole-function finite-range
field while preserving the actual band values. Its constructor still requires
pointwise measurability and exact environment translation covariance;
boundedness is proved. The corrector and `flx1`/`flx2` corollaries are valid on
this weaker interface but do not provide those two remaining inputs, a nonzero
global realization, a stationary/Gibbs law, or finite-cell local data.

`Components/ActualBandCovariance.lean` proves exact even-translation covariance
between two explicitly matched `ActualBandData` families. An equivalence matches
marked indices, scales agree and translated seeds are shifted correspondingly;
both families provide their own component-finiteness witnesses. This is not
fixed-family invariance, odd translation covariance or a global realization.

## Exact residual energy and rough dual bounds

`InfiniteVolume/TiledResidualEnergy.lean` preserves the physical residual
`nu^-1 ((nu I + K_H) F_R - J_R)`, uses the defect-free glued `F-R` identity, and
proves exact joint translation covariance and the `L^2` norm/moment identity.
Its `celiso` corollaries derive both-axis residual estimates with an explicit
`2 * area(U)` loss and the literal expected quadratic `celiso` premise.

`InfiniteVolume/TiledResidualDual.lean` proves the generic coercive estimate
`hMinusEnergy(lambda,q) <= lambda^-1 * norm(q)^2` and specializes it to that
residual representative. These results are not area-uniform `celres`, a
`celall` asymptotic, an omitted-stream estimate, or an actual divergence-based
`H^-1` realization.

## Exact adjoint kernel

`Analysis/FirstFamilyDualKernel.lean` identifies the reversed-conjugate kernel
and conjugate Fourier symbol of the literal massive `b1 A2` Hilbert adjoint.
It proves summability, equality with the raw convolution on all of `l2`, and
counting-measure strong and weak `(2,2)` bounds with mass-independent constant
`2`. It does not prove the dual low-exponent estimate, weak `(1,1)`, strong
`p > 2`, or `eq:mul1`.

## Unfinished weak-endpoint direction and remaining gaps

The weak `(1,1)` direction ended without a submission. Its local artifacts
include a compiled generic second-order periodic-kernel summability engine and
partial high-frequency calculations; these are not accepted endpoint results
and are not integrated in this batch. The endpoint remains open.

The principal remaining inputs are still arbitrary-geometry/all-pairs coupling
assembly for global CBC, a genuine nonzero band realization with measurability
and appropriate marked-index covariance, area-uniform residual and
omitted-stream estimates, actual `celall`/cell-response asymptotics, the
first-family weak endpoint,
DKKLM/Gibbs-limit and height-variance inputs, and final small-mass/Tauberian
instantiation. No unconditional `SmallMassMassiveResponseLogBounds` or genuine
square-ice `MainMomentStatement` is claimed.
