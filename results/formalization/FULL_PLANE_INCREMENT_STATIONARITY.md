# Full-plane annealed increment stationarity

## Outcome

Two modules prove annealed stationarity for the **actual constructed full-plane
walk**, using an existing `InfiniteVolume.StationaryModel D`:

* `FullPlaneIncrementStationarity.lean`: exact zero-tilt uniformization,
  delayed Fourier characteristics, finite-skeleton environment stationarity,
  and continuous-time environment stationarity.
* `FullPlaneDelayedMoments.lean`: two justified derivatives of the genuine
  delayed characteristic and the raw Euclidean second-moment identity.

No torus limit, alternative walk, quenched stationarity hypothesis, contraction
semigroup, joint path measure, or conclusion-shaped hypothesis is introduced.

## Exact main statements

The one-skeleton-step kernel `fullPlaneTiltKernel p` is built from
`FullPlaneWalk.currentRate`, `spatialJump`, and spatial translations. At zero
tilt, `fullPlaneTiltKernel_zero` proves literally
```lean
fullPlaneTiltKernel (fun _ => 0) F ω = F ω + complexEnvironmentGenerator F ω / 2
```
for every complex observable on the actual full-plane environment.

For measurable `F : Environment → ℂ` with a uniform bound `‖F ω‖ ≤ B`, the
one-step and iterated identities `integral_fullPlaneTiltKernel_zero` and
`integral_fullPlaneTiltKernel_zero_iterate` prove expectation preservation
against `D.π`. The stronger condition `F` is a bundled cylinder function is
not needed.

For every `a,b,p` and measurable bounded final observable `F`,
`annealed_fullPlaneDelayedCharacteristic_stationarity` proves
```lean
(∫ ω, fullPlaneDelayedCharacteristic ω start a b p F ∂D.π) =
  ∫ ω, fullPlaneDelayedCharacteristic ω start 0 b p F ∂D.π
```
where the displacement factor is exactly
`X(a+b) - X(a)` on the integer full plane and the final environment is
`environmentSeen`. The factorization theorem writes this characteristic as an
uncharged prefix iterate followed by a charged suffix iterate. The proof uses
the actual Ionescu--Tulcea finite-prefix marginal and the last outgoing choice.

`annealed_fullPlaneEnvironment_stationarity` proves, at every skeleton time
`k`,
```lean
(∫ ω, (∫ C, F (environmentSeen ω start C k) ∂skeletonLaw ω start) ∂D.π) =
  ∫ ω, F ω ∂D.π
```
`annealed_timeEnvironmentLaw_stationarity` gives the corresponding actual
`timeEnvironmentLaw` statement for every `t ≥ 0`, by integrating the proved
rate-two Poisson expansion with a summable norm bound.

The final theorem
`fullPlaneAnnealedDelayedSkeletonSecondMoment_stationarity` proves
```lean
fullPlaneAnnealedDelayedSkeletonSecondMoment D start a b =
  fullPlaneAnnealedDelayedSkeletonSecondMoment D start 0 b
```
for every `a,b`. Expanding the definition, the two sides are the real iterated
integrals
```text
E_D.π E_skeleton |X(a+b) - X(a)|² = E_D.π E_skeleton |X(b)|².
```
This is raw `sqNorm`, not a charged or approximate surrogate. It follows from
`fullPlaneAnnealedDelayedCharacteristic_stationarity` by differentiating each
coordinate characteristic twice at zero tilt. Path-length bounds `b` and `b²`
justify all parametric integrations. Difference quotients of the explicit
kernel representation supply measurability; no joint environment/path kernel
measurability is asserted.

`hasDerivAt_fullPlaneAnnealedDelayedCharacteristic` and its companion
second-derivative theorem record the actual derivative identities. The theorem
`neg_deriv_deriv_fullPlaneAnnealedDelayedCharacteristic_zero` identifies the
negative second derivative with the raw delayed coordinate square.

## Remaining restrictions and named omissions

The only probabilistic input is the already existing `StationaryModel D`: its
probability measure `D.π` and spatial measure-preserving fields. These modules
do **not** construct such a full-plane stationary law. Observable bounds and
measurability, and in the clock theorem `0 ≤ t`, are explicit hypotheses shown
in the audited theorem types.

All annealed quantities are iterated integrals. The results do not construct a
joint law on environment paths and do not assert measurability of the original
quenched Markov kernel in its environment variable.

The raw increment theorem is for **discrete skeleton increments**. Continuous
stationarity is proved here for the one-time environment law; independent-clock
assembly of continuous-time delayed displacement moments is not included.
Also not claimed: a contraction-semigroup representation, asymptotic moment
bounds, the main time theorem, DKKLM limit uniqueness, Mikhlin/Fourier bridge,
RSW/FKG facts, or any global completion of `thm:main`.

## Verification

Run from this member directory (`repo/.ultramath/smwq5xng9/m5`):

```bash
export LEAN_PATH="$PWD:$PWD/../../../.lake/build/lib/lean:$LEAN_PATH"
lean -o FullPlaneIncrementStationarity.olean FullPlaneIncrementStationarity.lean
lean -o FullPlaneDelayedMoments.olean FullPlaneDelayedMoments.lean
lean FullPlaneStationarityAudit.lean | tee FullPlaneStationarityAudit.log
rg -n '^\s*(sorry|admit|axiom)\b' \
  FullPlaneIncrementStationarity.lean FullPlaneDelayedMoments.lean \
  FullPlaneStationarityAudit.lean
```

All three Lean commands pass. The placeholder scan has no matches. The audit
prints the key theorem types and verifies that all thirteen audited declarations
use only `propext`, `Classical.choice`, and `Quot.sound`.
