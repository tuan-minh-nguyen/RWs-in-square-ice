# Wave 29: denominator closure, almost-sure bands, and phase covariance

## Verified checkpoint

The completed checkpoint is **290 modules / 138 audits**: 255 `SquareIce`
source modules plus the umbrella, and 34 vendored Carleson modules. Eight new
source modules and six new audits from accepted and independently rescued work
have been integrated. `BUILD_290.log` and `verification/run-290.log` record the
complete build, audits and source scan. Only `propext`, `Classical.choice`, and
`Quot.sound` occur in the audited declarations. This is not a proof of
`thm:main`.

## Denominator strong estimate is closed

`Analysis/B1A2DenominatorSecondOrder.lean` proves all three fields formerly
left in `B1A2LowDenominatorSecondOrderData`. The key identity is
`DiscreteRiesz - LocalRiesz = J(0) - L * J(1)`, with the extra quartic term and
nonhomogeneous local denominator retained exactly. The ratio and local-Riesz
estimates give fixed mass-independent bounds at orders zero, one and two; the
actual tight cutoff-factor derivative tower and vanishing outside its support
finish all three global second-derivative bounds. One fixed real constant then
instantiates `hasStrongType_one_one_b1A2LowDenominatorRemainder_closed`.

Thus the original tight-high, phase-error and denominator strong inputs are all
discharged. The full weak multiplier estimate still requires the three model
weak-(1,1) inputs, not merely smoothness or the separate high/error kernels.

## Almost-everywhere actual bands

`Components/AlmostEverywhereActualBand.lean` replaces all-environment component
finiteness by `D.pi`-a.e. finiteness. It proves cylinder measurability of the
finite-component and radius-tail events, preserves the actual DKKLM potential
on finite components and extends it explicitly by zero off them. A total finite
candidate seed box gives exact measurable active fibres, fixed-face range,
cardinality/uniform estimates and ordinary `Lp` representatives. Old
`ActualBandData` values and active nonzero examples are preserved exactly.

A top-valued dual radius on infinite components makes the DKKLM polynomial
radius tail imply zero measure of the infinite-component event. This is a
real tail-to-a.e.-finiteness theorem. It does not construct the genuine Gibbs
law or the law-specific DKKLM tail, covariance, or response.

## Full checkerboard-phase covariance

`Components/PhaseSwitchedActualBand.lean` constructs a genuine two-phase marked
band. Odd translations change selected/opposite spins with a shared gauge,
yielding the literal `-evenSpin` and transported component potential. The
translated representatives shift seeds by an even displacement computed from
source and target phase. Pointwise covariance therefore holds for every lattice
translation while changing both marked family and phase; fixed-family
invariance is not used. Sector restrictions assemble exact augmented `Lp`
translation and norm identities. This is not a new flip/sign ensemble or a
stationary Gibbs construction.

## Finite cell-isotropy calibration

`Analysis/CellIsotropicFiniteTrial.lean` proves the zero-stream coarse operator
diagonal and evaluates its exact zero-field `jointLaw` quadratic at `(p,nu p)`.
`Analysis/ConstantStreamFiniteTrial.lean` uses the exact `celgaug` shear and an
explicit arithmetic `+c`/`-c` average to cancel the mixed term, obtaining
`2*nu + nu*d/2` with `d=8*c^2/nu^2`. These are strict calibration examples, not
a realization of a nonzero component-band law, general isotropy/mixing theorem
or cell response.

## Zero-model CZ geometry and Y transport

`Analysis/B1A2LowModelZeroCZ.lean` proves the actual lattice-doubling instance,
positive ball-volume bounds and a faithful conversion from explicit quadratic
off-diagonal and cubic difference decay to the two-sided CZ class. It also
proves that the unweighted zero-model second derivative grows like `1/mu` at
zero and cannot have a mass-independent supremum. Therefore `SecondOrderL1` is
inapplicable here. This is not a counterexample to CZ; weighted/dyadic spatial
estimates are still required and the zero weak endpoint remains open.

`Analysis/LowModelYWeakShift.lean` rewrites Y as a quarter difference of two
vertical character translates of the zero symbol. The corresponding exact
kernel identity and input-translation invariance give weak-(1,1) for Y with the
same constant whenever the zero estimate is supplied. No invalid coordinate
transposition is used. `Analysis/LowModelYResult.lean` reuses the existing
lattice-doubling proof but still assumes the genuine zero CZ class; it is not
an unconditional Y endpoint. A duplicate doubling artifact was deliberately
not integrated.

## Remaining gaps

The zero and X model kernel estimates, scaled corrector equation, genuine Gibbs
and DKKLM inputs, actual celiso symmetry, and final small-mass/Tauberian
assembly remain open. The abandoned scaled-corrector artifact contains an
active `sorry` and is not integrated. The next run is `smwr48e6f`, continuing
on those unresolved inputs rather than claiming completion.
