# Wave 30: conditional low-model transport, radius projectivity, and symmetry

## Verified checkpoint

The completed checkpoint is **295 modules / 143 audits**: 260 `SquareIce`
source modules plus the umbrella, and 34 vendored Carleson modules.
`BUILD_295.log` and `verification/run-295.log` record the complete build and
audit. Only `propext`, `Classical.choice`, and `Quot.sound` occur in the audited
declarations. These are bounded advances toward the main theorem, not a proof
of it.

## Conditional X and Y weak-type transport

`Analysis/LowModelXWeakShift.lean` proves a horizontal character identity for
the literal X symbol: its Fourier kernel is one half of a difference of two
translates of the zero-model kernel. Exact convolution reindexing and counting
translation invariance transport a genuine zero-model weak-(1,1) estimate from
constant `c` to `2*c` without exchanging variables in the local Riesz factor.
The final specialization has only the zero-model CZ premise; it is not an
endpoint by itself.

Together with the earlier Y transport, this isolates the remaining analytic
problem much more precisely: the zero-model spatial CZ estimate. The full weak
multiplier is still conditional, not an `eq:mul1` proof. The zero model's
unweighted second-order singularity remains a proved obstruction to the direct
`SecondOrderL1` argument, not to CZ boundedness itself.

## Almost-everywhere two-phase marked bands

`Components/AEPhaseSwitchedActualBand.lean` combines zero-on-infinite potentials
with signed marked seed shifts. Stationarity supplies only the
almost-everywhere finiteness fields. It proves pointwise component/value and
source-phase-aware two-phase covariance, including odd translations, full
augmented `Lp` covariance and norm identities. Top-valued radii and the
infinite value are transported exactly, while a supplied DKKLM radius tail is
transported with unchanged constants. Exact bridges preserve every old
`ActualBandData` value and `Lp` representative. No stationary Gibbs law or
unconditional DKKLM tail is supplied here.

## Exact wired radius laws and limiting bounds

`TorusLimit/FiberRadius.lean` proves absolute-height invariance of evenSpin,
actual components, potentials, fills, radii and `componentRadiusTop`, including
infinite radius. For arbitrary finite positive wiring, the actual wired torus
pushforward has an exact `ENNReal`/real radius-tail law: it is the normalized
sum over every absolute profile with its true `2^card FreeComponent` weights,
on the literal radius event. This uses complete profiles, not support counts.

Finite-height-persistent events are open. Consequently Portmanteau liminf and
uniform-bound propagation hold, and the top-valued tail can be reduced to a
supplied finite-component event whenever the target law has almost-sure
component finiteness. This does not give weighted geometric radius decay, a
DKKLM polynomial tail or a limiting Gibbs law. Instance-name collisions were
fixed by explicit names only; no mathematical claim changed.

## Reversal, transposition and mixed cancellation

`Components/ActualCelisoSymmetry.lean` proves selected-spin/component/radius
invariance and odd-spin negation under reversal, so a literal actual band changes
by a minus sign with exactly the same active fibre. Every reversal-even
observable therefore has zero mixed integral with a band under a
reversal-invariant law, with finite torus and torus-cluster specializations.
The second-height quadratic gives a genuine cubic cancellation.

Transposition negate-swaps normalized height. Combined with stationarity it
proves equality of the two one-point diagonal forward-height-gradient moments,
including every actual torus cluster point. The mixed forward `01` entry remains
unproved: one-axis reflection shifts an edge, so diagonal agreement is not a
full cell isotropy theorem or `celiso`.

## Conditional dyadic small-mass assembly

`Analysis/ActualSmallMassAssembly.lean` instantiates the proved nonzero-tilt
Laplace/Green–Kubo identity and response/Tauberian gates for the dyadic masses
`1/2^n`. Exact logarithms become `n*log 2`. The dyadic-response and
trial-residual bridges now conclude `MainMomentStatement` solely from their
actual trace/trial inputs; no path/Green–Kubo premise is left separate. Norm
bounds `norm phi≤1`, `trace≥2`, and coarse `trace≤2+4/lambda` are proved too,
but the last is deliberately not sufficient for the required sqrt-log estimate.
Actual small-mass logarithmic response remains unproved, so `thm:main` remains
open.

## Remaining work and current campaign

The next run is `smwr71i35`, targeting the zero-model CZ estimate through new
homogeneous-symbol and real-kernel routes, two corrector approaches, the full
cell symmetry, finite wired circuit numerators, genuine Gibbs projectivity, and
an omitted-tail/Poincare response ingredient. These hard problems, rather than
the breadth of the existing library, determine the remaining completion time.
