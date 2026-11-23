# Wave 56: finite-ring Poisson laws and scale-sensitive native inputs

The **589-module / 387-audit** checkpoint passes, including the first four
accepted components of `smwt0y9n5`. These do not finish native `thm:main` or
`qip`, and source-level count is not a completion estimate.

## Components

* `Probability/CanonicalFiniteUnionLaw.lean`: every finite pairwise-disjoint
  union of bounded `Ioc` intervals has the exact cast-Poisson count law at twice
  the total truncated interval length, with exact avoidance probability. It
  uses actual Dirac additivity, interval independence and Poisson convolution;
  the empty/reversed/empty-family cases are explicit. Several-union
  independence and arbitrary-Borel extension remain open.
* `TorusLimit/BoundaryConditionalVariance.lean`: on a fixed actual `B_pos`
  fibre, distinct free signs have pair probability `1/4` and zero covariance.
  It gives free/free and equal-component squared-height-difference formulas,
  classifies insertion touching, and proves that adding one vertex to the
  positive boundary cannot increase the signed height-difference second
  moment, with the free-equality/wired-deficit dichotomy. This is a fixed
  fibre result, not absolute-profile-marginal comparison, DCHLRR logarithmic
  variance or DKKLM full-plane sign independence.
* `TorusLimit/WiredPivotalGeometricDegree.lean`: reconstructs old/new
  profiles at insertion sites and bounds the actual cut-arm conflict degree
  by `2*n*n` (and the sharp `+1` version). This replaces the finite but
  universe-sized charging step with the explicit quadratic geometric charge,
  without pretending it is a volume-uniform degree estimate or provides a
  next-level cover/arm tail.
* `Analysis/ReversibleDyadicIntegralLadder.lean`: proves the positive-mass
  fundamental-theorem identity for reversible energy, exact right rectangle
  plus nonnegative defect, strict massive-response positivity for nonzero
  forcing, the normalized two-mass increment and the telescoping dyadic
  lower-energy bound. Logarithmic response-amplitude/three-halves/upper
  response inputs still remain unknown.

## Evidence

[BUILD_589.log](BUILD_589.log) finishes all 589 modules.
[verification/run-589.log](verification/run-589.log) finishes 391 source and
axiom scans, with the exact marker `Verified 387 audits and scanned 589 local
Lean source files`; only `propext`, `Classical.choice` and `Quot.sound` occur.
All 4 finite-union declarations, 12 conditional-variance declarations, 13
geometric-degree declarations and nine ladder declarations have complete
exports and independent axiom audits. Full root-aggregate compatibility is
fully verified. Intangible deadline and frozen-source checks and verification
fidelity remain recorded with accepted member worktrees/provenance.
See [wave56-sources-and-audits.sha256](verification/wave56-sources-and-audits.sha256)
and [run-589-checkpoint.sha256](verification/run-589-checkpoint.sha256).
