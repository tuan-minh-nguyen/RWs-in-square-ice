# Wave 47: actual `qjoin`, multiscale stopped geometry, cadlag paths and finite-period Fourier resolution

All eight bounded submissions of `smwsnbxjf` were read, reproduced and
integrated. The final verified checkpoint is **531 local modules / 329 audits**;
[BUILD_531.log](BUILD_531.log) and [verification/run-531.log](verification/run-531.log).
All local source scans and axiom audits passed with only `propext`,
`Classical.choice`, and `Quot.sound`. Neither `thm:main` nor `qip` is proved.

## Exact cell/corrector steps

* `CellJoinedQjoin` proves the source two-copy `(qjoin)` at coefficient one for
  arbitrary `Rect`, stream and datum, using the actual variational minimizer.
  Residual potential is constructed by `residual_mem_pot`; its only test
  premise is exact boundary agreement. It retains all skew terms and does not
  pretend to prove nonnegative stream rates or Moser iteration.
* `CellMoserSourceAbsorption` proves the second scalar shifted-power estimate
  and, on the actual boundary-identified two-copy bond system,
  `source <= 4 n beta sqrt(E) sqrt(Q)`. Young then gives
  `E <= 4 n^2 beta^2 Q`. Nonnegative off-diagonal rates, weighted invariance,
  exact positive-bond expansion and the Euler-source identity of a candidate
  `L` remain separate premises. Physical nonzero-stream identification and
  Sobolev/Moser/large-moment estimates remain open.
* `JointCelmass2RawDefect` proves the fixed-datum identity
  `coarse quadratic = 2*s + delta`, where `delta` is the nonnegative averaged
  `nu ||F-R||^2` defect. This discharges the old one-datum `hceliso` evaluation,
  but not matrix scalarity. The actual nonreversible response/cell comparison
  retains all primal/dual remaining budgets and requires `2 delta <= s`.
* `TiledCorrectorCenteredSkeletonBracket` computes the literal outgoing
  conditional variance as `E[J^2] - E[J]^2`, hence raw rate-two bracket density
  minus twice the compensator square. Along every augmented skeleton path it
  proves the exact identity centered bracket = symmetric energy minus half
  the arrow-current divergence minus the compensation-square defect.
  Stationary integration keeps that defect explicitly. No continuous-time
  subordination, qgood, small defect or qbrsum completion is asserted.

## Multiscale finite geometry and continuous time

* `RaySpinkaMultiscaleConeTrace` generalizes the forced diamond recursion from
  the previous finite examples: at radius `2N` there are `N-1` genuine globally
  maximal inward diamonds ending at radius `2` (or the empty trace when N=1),
  with exact parent dyadic-exponent loss by telescoping.
* `RaySpinkaMultiscaleStoppedLaw` constructs the actual saturated stopped finite
  proper-three-colouring law for every admissible even radius, together with a
  proper cone representative and its own full-plane height. It computes
  `E exp(tL)=exp(t e_R)` on the normalized successful fibre and an unbounded
  subfamily with an exponential-moment lower bound. This is conditional on
  successful cones: original finite success has only positive mass, not a
  radius-uniform lower bound. No independence, joint law, physical arm tail,
  `thm:main` or qip follows.
* `CadlagClock` defines nonexploding positive strictly increasing clocks and
  proves count monotonicity/measurability, the jump-inclusion convention,
  subordinated càdlàg paths, interval integrability and exact holding-time
  occupation integrals including the current tail. It contains a regular
  nonvacuity example but no probability measure or exponential assumption.
* `TiledCorrectorContinuousDynkin` specializes that clock to the actual corrected
  full-plane and tiled processes. It proves càdlàg paths starting at zero and
  the pathwise Lebesgue Dynkin decomposition, with the exact holding-time
  correction `(1/2 - holdingTime) * fullDrift`. No rate-two Poisson marginal,
  independent clock law, optional subordination, continuous-time martingale,
  bracket/FCLT, thm:main or qip is claimed.

## DLR representative and physical finite-period spectral analysis

* `ZeroWindingParityExteriorRepresentative` solves one genuine common-representative
  problem for the nonempty proper odd/even parity domain and nonzero local
  height cylinder. Simultaneous sign flips at centres with four zero neighbours
  are one-Lipschitz involutions of the actual even-torus zero-winding fibres.
  The resulting zero-mean/admissible and fixed-sign/nonadmissible computations
  yield a single bounded continuous full-plane representative for all positive
  even tori. An alternating concrete environment certifies nontriviality.
  This is not arbitrary DLR, weak-limit uniqueness or arbitrary-domain
  representative existence.
* `PeriodicPhysicalSpectral` builds exact finite-character mode operators on
  the full physical `L²` space of the lifted finite-torus law (without claiming
  that the physical space is finite-dimensional). It proves resolution of the
  identity, self-adjointness/idempotence, Parseval weights, the literal
  nearest-neighbor symmetric generator eigenidentity, and exact inverse
  multipliers for the reversible energy and its mass derivative. The response
  estimate from a low-frequency window remains conditional on band-mass,
  cumulative/inverse-frequency, scale and dual-skew hypotheses. The concrete
  periodic model is not identified with the full-plane Gibbs limit.

## Review and provenance

Every reproduction returned exit status zero: fresh local elaboration, full
signatures, separate import/axiom audits and aggregate compatibility under
Lean 4.33.1. All ten root source files preserve their accepted member sources,
apart from canonical namespace qualification of the two clock imports.
No root or member source was changed by a worker; coordinator integration
preserved member worktrees. Pinned public proof inspections include finite-cell
pairings, Markov optional stopping, finite-counting geometry, continuous-time
clock examples, projective measures, and actual finite Fourier inversion.

Intermediate verified checkpoints:
[BUILD_524.log](BUILD_524.log) / [run-524.log](verification/run-524.log)
= 524 sources / 322 audits;
[BUILD_530.log](BUILD_530.log) / [run-530.log](verification/run-530.log)
= 530 sources / 328 audits;
final [BUILD_531.log](BUILD_531.log) / [run-531.log](verification/run-531.log)
= **531 sources / 329 audits**.

Provenance: [wave47-sources-and-audits.sha256](verification/wave47-sources-and-audits.sha256).

The remaining programme is sharp actual cell moments and nonzero-stream
regularity, true Poisson-clock subordination and full path convergence,
nonperiodic spectral weight estimates and the physical dual-skew three-halves
bound, source-level arm probability amplification, general DLR/response
transfer, the complete Mikhlin/transference theorem, and literal `thm:main`
and `qip`. No board `solved` state closes any of those.
