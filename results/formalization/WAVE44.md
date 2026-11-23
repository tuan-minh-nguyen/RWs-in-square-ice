# Wave 44: finite DLR and cell bridges, physical skew input, positive fibres, B2A2 raw CZ endpoint

This wave advances `smwshbojb`, with the unassigned B1A1-low supplement,
from the fully built 482-source/285-audit `WAVE43` checkpoint into
**493 local sources and 294 audits**. All eight board submissions and the
supplement were read against their definitions and independently reviewed.
These remain bounded/formal components, not `thm:main` or `qip`.

## Finite DLR and probabilistic reductions

* `ZeroWindingFiniteDLR` defines normalized exterior fibres in the ORIGINAL
  zero-winding uniform torus law. Its point masses, proper conditional
  support, conditional-law consistency, PMF/Measure resampling invariance and
  original periodic-lift counterparts are exact. Its limit theorem only
  compares the original cluster with an EXPLICITLY supplied resampled limit.
* `ZeroWindingNestedDLR` proves the real tower/specification identity: for
  Δ⊆D, the actual exterior kernels satisfy K_D.bind K_Δ=K_D after toMeasure
  conversion too. This follows from the correct refinement of exterior data
  and exact finite-fibre cardinalities. It is stronger than invoking the
  already-converged resampled sequence, but is not infinite-volume DLR,
  thermodynamic uniqueness or exterior mixing.
* `WiredPivotalCutArm` gives an exact two-profile absolute-profile insertion.
  Both signed environment branches keep real full-minus-boundary weights;
  an adjacent old free component yields the inserted defect branch mass
  1-oldZeroMass ≤1/2. The correct L/8,4,1 scale and zero-counter radius
  trapping give the same ratio for the finite-tail mass at L≥64. It does not
  imply a global arm exponent without a covering/defect family.
* `WiredAdaptivePivotalFamily` makes the preceding local estimate additive
  over disjoint actual pivotal fibres, keeping the uncovered probability
  explicitly. For a supplied AdaptiveCutArmCover (pairwise disjoint fibres at
  each level, previous-event branches and actual coverage of the next level),
  induction proves K≥m conditional mass at most (1/2)^m. Every field is
  audited, and the cover remains a supplied structure, not a built global
  exploration. A single exact two-profile fibre cannot supply that recursion.
* `RaySpinkaSecondChildScale` proves the deterministic physical six-cone's
  genuine domain-complete Q4→Q2 selector, levels 2,4 and successive dyadic
  decrements 0,1. `RaySpinkaPositiveSecondChild` supplies a genuinely positive,
  non-singleton diamond-8 three-colouring adaptive event: cone/alternating
  splice on Q6, third-colour update at (7,0), saturated stopped law,
  positive full volume and exact conditional resampling. Its local heights
  transport every eligible child through genuine global-cardinality selectors;
  even the variant's own anchored global height has the same trace. The next
  actual decrement is one with conditional probability/outer measure one.
  This is a FIXED finite proper-colouring event, not an infinite square-ice
  Gibbs measure, uniform positive probability across scales, or Ray-Spinka
  power-tail/recursion endpoint.

## Cell corrector and bracket components

* `ActualTiledCorrectorDynkin` uses a literal bounded marginal tiled trial,
  proves the corrected skeleton innovation decomposition with generator terms
  correctly halved, and computes fixed-horizon fourth-jump bounds for true
  unbanded cell values: 16*timeCut(t)+256*(B_P+B_Q)^4*timeCut(t).
* `TiledCorrectorQbrackResidual` instantiates the literal local gradient F and
  residual R_U=nu^{-1}(J-KF). Its error is half〈F-R,F+R〉, equivalently
  half(‖F‖²-‖R‖²), with rigorous bound sqrt(s*g*(d/2)). Actual tiled edge
  forms, including exact boundary half weights, sum to local full-field
  energy, and the original independent offset integral identifies the two
  stationary full-field second moments. The outstanding global input is the
  four-incident-cell assembly and then time integration.
* `ActualTiledCorrectorQequ` makes the zero-mass/rate-one scaled-stream
  normalization exact: -2(driftXi+generator u). The omitted residual retains
  full-minus-cutoff stream and forcing; splitting it remains separate work.
* `ActualOmittedResidualCurrent` now produces two genuine L² current
  components from two-forward-gradient adjoint representation. Chosen range
  preimages are proved well-defined even with gradient kernel; unit-phase
  control upgrades real-pairing estimates to a full complex bound; bounded
  Hahn–Banach/Riesz representation yields A†w=r and PiLp norm control. The
  displayed sum of coordinate squares is at most
  (4 sqrt 2 * omittedStreamFaceNorm * ‖u‖)². LITERAL omittedForcing stays
  scalar, and actual tiled qequ gets the proper v+div(z+c) expression. No
  paper qtail radius coefficient, scalar-forcing bound, time or summability
  exponent is claimed.
* `TiledCorrectorPredictableBracket` has exact forward/back F_i signs,
  rate-two second moment on the real outgoing skeleton, skew negative-half
  divergence term, and a one-step integral over stationary+offset law.
* `ActualTiledCorrectorQjump` replaces a pointwise band in the FINAL annealed
  moment by M4=∫‖u‖⁴ dDπ. `annealed_fullPlaneEnvironment_stationarity` keeps
  its value at every skeleton step. With exact staionarity and Fubini,
  corrector energy ≤32*timeCut(t)*M4 and corrected energy ≤16*timeCut(t)+256*
  timeCut(t)*M4, specialized to actual unbanded tiled vectors. Literal
  a_T=sqrt(T*s) gives a_T⁴=(T*s)². Summability/normalized decay still requires
  the explicitly displayed original skeleton and M4 scale inputs. This is the
  corrector-value moment, NOT the sharper full cell-edge F=p+∇u moment
  required by qjump and not a quenched/offset-marginal martingale/FCLT proof.

## Physical skew bridge

`ActualDualSkewEnergy` uses the real arrow coefficients ±omega_i/2, with
square-sum one and signed sum zero, to prove literal ice-rule control:

  ∥skewPart v∥² ≤ 4*dirichletEnergy(v),
  ∥skewPart v∥² ≤ 4*dirichletEnergy(v)-∥symmetricPart v∥².

The second uses a centred Cauchy-Schwarz argument and the exact Lagrange defect
for four increments summing to 2S. Independently of that, the ONLY resolvent
input is the existing coercive norm bound hMinusEnergy(q)≤lambda^{-1}‖q‖².
Consequently dualSkewEnergy ≤4lambda^{-1}energy, with a centred defect form,
and S≤4lambda^{-1}a. The earlier Schur trial gives the WEAK lower floor
2*lambda*a/(lambda+4) for actual massive response. This is literal stationary
square ice, not a scalar/toy law, and introduces no weighted R_lambda² norm
comparison, reversed resolvent mass inequality or low spectral window. It does
not prove the remaining sharp a^(3/2) bound or a sqrt-log response asympotic.

## Analytical endpoint and remaining B1A1 endpoint

`B2A2LowSpatial` constructs literal dyadic shells/core of the low B2A2 symbol,
with third-order Mikhlin residuals, support-area/phase control and normalized
Fourier decay. It proves a mass-independent |n|^{-2} spatial size bound and a
non-straddling quarter-Hölder difference bound. `B2A2LowEndpoint` converts
these into actual convolutionCZKernel size and both-sided estimates, chooses a
fixed positive scalar meeting IsTwoSidedKernel 4 with exact constants, uses the
compiled spatial CZ/strong-diagonal framework, then inverts that scalar exactly.
The final untruncated raw theorem uses only μ>0:

  `hasWeakType_one_one_periodicB2A2Kernel_mass_uniform`

for raw counting measure on TwoIndex, with a finite mass-independent constant.
This is NOT a pointwise-symbol-only claim, not a 64/mu estimate and not an
input of low-weak type. No positivity/continuous sectorial low model at the
origin is implied. Accepted high B2A2 L1 is used only to assemble the full weak
endpoint after the literal low one has been proved.

`B1A1TightHighStrong` also proves a strong high companion by actual raw
negative coordinate swap, no stationary invariance. `B1A1LowFiberOscillation`
adds a different and explicitly bounded ingredient: exact horizontal and
vertical fibre zero sums, proved by real summable Fourier inversion at zero.
The rectangle form of the untruncated B1A1 low convolution and its budget bound
hold for every Summable input and the Carleson BoundedFiniteSupport class.
That budget does NOT yet satisfy its needed mass-uniform oscillation/CZ bound.
B1A1 full weak(1,1), raw strong finite-p, or phase multiple equations therefore
remain open, and must not be inferred from this directional identity.

## Verification and open dependencies

`BUILD_489.log` and `BUILD_493.log` record successful aggregate construction,
with incremental recompilation only following the completed 468-source full
recompile and checked root import DAG. `verification/run-489.log` says:
`Verified 291 audits and scanned 489 local Lean source files`.
`verification/run-493.log` says:
`Verified 294 audits and scanned 493 local Lean source files`.
Only `propext`, `Classical.choice`, and `Quot.sound` occur in all audited
closures. There are no prohibited placeholders, custom axioms or unsafe/native
computational shortcuts. Independent fresh rebuild/signatures/axioms:
nested DLR 4; qbrack residual 14+14; annealed qjump 11; Riesz/residual current
8; positive second child 33; actual dual skew 21; B2 spatial+endpoint 16;
adaptive covers 13; B1A1 directional low analysis 31. `AdaptiveCutArmCover`
fields and the square-ice exterior data were printed directly, not inferred
from theorem names. The B1A1 shared-high integration re-uses one B2A2 module
and has 14 direct checked exports rather than duplicate parallel declarations.

Still open: B1A1 full raw weak(1,1) and mass-uniform general finite-p for both
families; the exact phase/four-face mul1; true local adaptive full coverings
and uniform arm-root-radius moments; thermodynamic DLR/Gibbs uniqueness;
uniform scaled outermost positive loss; sharp cell F fourth moments and scalar
for forcing; four-cell/time bracket, qcov/qjump/path-space/FCLT assembly; real
spectral-window/dual-skew power law and the upper nonreversible low-mass side;
and the complete thm:main and qip. No solved board or isolated exact identity
closes those gates.
