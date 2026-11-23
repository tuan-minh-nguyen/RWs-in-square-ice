# Wave 43: actual phase mul2, local corrector algebra, high raw endpoints and walk covariance

This wave adds fourteen independently checked sources (four coordinator
rescues plus one accepted bracket from `smwruv7zj`, and ten sources from the
eight accepted directions of `smwsgbydf`), and twelve audits. Its aggregate
module has 482 sources, while its audit set has 285 entries. Neither figure
asserts the paper's `thm:main`, `qip`, a Gibbs realization or cell recursion is
complete.

## Analytic progress and boundaries

* `SecondFamilyActualFiniteP` transfers the already verified raw scalar
  `A_i/(mu+Lambda)` estimates to the ACTUAL untruncated phase correctors for
  every supplied StationaryModel and finite positive p>1. Both continuous
  correctors satisfy norm(u_i) <= (8 sqrt pi)/sqrt(mu) * norm(psi); real and
  imaginary forms use the genuine `compLp` projections, with AE pointwise
  identities. No finite-support-only or raw-only substitute is used.
* `B2A2TightHighStrong` establishes mass-uniform global Dxx/Dyy/Dyx estimates,
  absolute Fourier summability and raw strong (1,1) for the literal tight-high
  B2A2 symbol. It also gives the exact Fourier high+low decomposition and a
  whole-B2A2 weak-(1,1) reduction whose ONLY remaining input is the explicit
  complementary low kernel estimate. The paper's singularity is not hidden.
* `B1A1TightHighStrong` transfers the raw high result to the literal B1A1
  symbol by negative coordinate exchange at symbol, Fourier coefficient and
  arbitrary-function convolution levels, through counting-measure isometry and
  no stationary-law invariance. Root integration uses m5's single B2A2
  implementation, not a duplicate shadowed prefix; the explicit existing
  `B2A1FullRangeLp` swap API is imported. This assembled module independently
  produced 14 permitted-only signature/axiom reports. Both low-frequency weak
  estimates remain open; neither high result is full eq:mul1.
* `SpectralMassResponseWindow` proves the exact Schur lower trial
  R >= a^2/(a+S), conditional square-root dual-energy lower bounds, finite
  nonnegative spectral low-window/cumulative-high-inverse estimates, and
  actual per-axis/two-axis lower bridges. It retains response <= 2a as only a
  coercive upper proxy. Actual spectral windows, dual skew and nonreversible
  sqrt-log upper control are NOT supplied; no R-lambda-squared reversal or
  retracted weighted Lagrange inequality is present.

## Walk covariance

`WalkSymmetry.Transpose`, `.Law`, `.Covariance` prove literal directed-choice,
whole-history outgoing skeleton and independent rate-two Poisson joint-law
transposition. `timeDisplacementLaw_transpose` includes the starting point.
Uncentred second-moment entries transport quenched, and after ONE stationary
environment sample under explicit transpose invariance. Start zero gives exact
00=11. Therefore I2 normalization needs the actual normalized 00 limit and
normalized diagonal-sum limit only, with 11 discharged by transposition, and
polarization determines mixed entries. These energy asymptotics and a_T/qcov
remain open; no reversal/off-diagonal vanishing or Gibbs uniqueness is claimed.

## Cell corrector and bracket inputs

* `ActualTiledCorrectorDynkin` constructs the actual marginal tiled trial as a
  bounded observable, proves the prescribed-history mean-zero increment and
  summed innovation/decomposition with drift (drift + generator u)/2, and
  obtains fixed-horizon actual corrected fourth-jump bounds
  `16*timeCut t + 256*(B_P+B_Q)^4*timeCut t` from a real two-datum component.
  It is not a radially-banded substitute, and not the paper's normalized
  qjump/continuous-time path-space assembly.
* `TiledCorrectorPredictableBracket` proves forward/backward F_i(x) and
  -F_i(x-e_i), exact rate-two one-step second moment, original ice factor
  (1±omega)/2 expansion, negative half backward-divergence sign and the exact
  annealed jointLaw one-step integral. No d/g residual or time integration.
* `ActualTiledCorrectorQequ` identifies the actual scaled-stream residual at
  zero mass/rate one as -2(driftXi+G u), then derives the exact full-minus-
  cutoff tiled-cell equation including omitted constant datum forcing. v+
  div(z+c) is conditional on the still-unproved omittedResidual split.
* `TiledCorrectorQbrackResidual` uses actual local gradient and residual R_U
  (nu^-1(J-KF)). Its residual is half <F-R,F+R>, half(‖F‖²-‖R‖²) and obeys
  |eps| <= sqrt(s*g*d/2), an explicit C=1/sqrt 2 version of the paper's bound.
  It proves full tiled minimizer equality on every cell edge, exact boundary
  half weights and offset/StationaryModel origin second-moment energy conversion.
  It does not yet assemble the four incident cells or take the time limit.
  This module is staged for the next batch beyond 482: it is not silently
  counted as one of this wave's twelve new audits.

## Probability/geometric inputs and non-results

* `RootedComponentVolumeFromRadius` gives the reverse planar containment to
  the previously integrated radius bound: finite actual component cardinality
  ≤(2⌈dualRadius-1⌉₊+1)^2≤(2R+1)^2. Monotone radius truncations plus uniform
  capped-radius second moments imply expected volume ≤6M+3; explicit dyadic
  and cut-arm finite wired lift reductions are proved. Uniform M/arm tails are
  still inputs; zero-on-infinite componentVolume is handled explicitly.
* `WiredPivotalCutArm` proves original signed-environment finite ratios on an
  exact outside-one-site old/new insertion fibre. With an old free component,
  inserted defect/radius mass is at most 1/2, at the correct L/8,4,1 scale and
  L≥64 for radii. There is no adaptive covering/global summable arm exponent.
* `ZeroWindingFiniteDLR` proves original normalized zero-winding exterior-height
  fibre point masses and PMF/Measure resampling invariance, on finite tori and
  original periodic lifts. The cluster bridge EQUAL to any explicitly supplied
  resampled limit does not by itself establish thermodynamic DLR/uniqueness.
  Separate nested specification consistency is now finished in module
  `ZeroWindingNestedDLR` and passed its independent audit; that module belongs
  to the next source-registration batch and is not counted in this wave.
* `RaySpinkaSecondChildScale` proves a physical radius-six unit-step cone has
  genuine outermost selected domains Q4 then Q2 at heights 2 and 4. Complete
  boundary separation and global eligible-max arguments, not supplied chains,
  give literal successive decrements [0,1], total one. This is deterministic
  geometry only: no stopped resampling, positive probabilistic lower bound
  across scales, or full Ray-Spinka recursion.

## Verification policy

All accepted/rescued claims were read against the actual definitions and paper
signs/scales; all fresh reproductions used Lean 4.33.1 and allowed only
propext, Classical.choice and Quot.sound. One prior full build hit its
30-minute cap without a compiler error; a one-hour restart completed genuine
full compilation of 468 modules. Later incremental builds recompile new DAG
nodes after checking root sources present—and their only eligible caches come
from completed root checks. `BUILD_482.log` certifies that aggregate source
forest, irrespective of additional later-staged file names.

`verification/run-482.log` completes: `Verified 285 audits and scanned 484
local Lean source files.` Only propext, Classical.choice and Quot.sound occur
in audited declarations. The 484-file scan is larger than this wave's 482
source forest because it includes the two later accepted modules described
above; it is not a hidden claim of fourteen + two sources in this wave. There
are no sorry/admit/custom-axiom/native_decide/unsafe escapes in source scans.

The still-open full formalization includes: both low weak endpoints, actual
Mass-scale spectral-window/skew data, qtail current decomposition, global
qbrack and time-integrated martingale bracket, actual normalized qjump,
adaptive arm/correcting recursive coupling and positivity, thermodynamic DLR,
directional energy normalization, Tauberian/spectral-law assembly, and literal
full thm:main/qip. Any remaining accepted coordinate-cell bridge is only a
proof of its own displayed assumptions and premises.
