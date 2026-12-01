# Pending O2 formalisation (single-branch development)

These development sources are not part of the certified SquareIce import tree.
All active O2 development is on main, separately from the concurrent O1 and O3
sources. Pinned dependencies and the existing shared audit suite are unchanged.

Run `lake env python3 development/o2/verify.py` after verifying the pinned
Mathlib artifacts. By default the verifier rebuilds the complete dependency
closure. CI uses the optional `--canonical-cache .lake/o2-canonical-cache`:
only unchanged canonical dependencies with matching transitive source,
toolchain/configuration and artifact hashes can be reused. Every pending O2
module is freshly compiled with warnings fatal. Independent errors are
collected, failed dependencies block their consumers, and any failure prevents
a successful verification result. The complete declaration-level axiom audit
and manuscript audit are mandatory. Use `--plan` or `--mathlib-imports` to
inspect the dependency closure.

## Batch status

Completed run 46570186600 elaborated eleven O2 development modules:
O2PhysicalFaceLp, O2CorrectorExponentCompatibility, O2ManuscriptMultiplier,
O2ProjectionFatou, O2DyadicSummation, O2CoherentBandMoments,
O2LowFrequency, O2StationaryComparison, O2StrongProjection,
O2FiniteSpectralDensity, and O2ForwardProjection. This is elaboration,
not final certification. The direct failures in that run were addressed
in d3f939f4c378920356ca6a03ac4e048720fb7e42 and
e91e0bad87c0b7d7cd79226921e1d9c2ad690b6b.

The latest development batch additionally includes the nonperiodic spectral
quadratic form of the massive inverse, the finite translation polynomial
covariance identity for the physical forcing functions, the zero-mass trace
identification by dominated convergence, normalized occupation Jensen, and
stopped eighth-moment absorption. These new declarations remain pending
elaboration and the complete audit. They are registered in O2VerificationGate.

Remaining tasks: complete Lean elaboration and declaration-level axiom
checking of all pending modules; verify the actual component moments and
cutoff applications, the real-radius and dyadic-scale derivative/forcing
estimates and logarithmic splitting choice, the square symmetries and
conversion to the manuscript's angular normalization. In qlow8 the stopped
jump formula, maximal martingale inequality, actual occupation moment
bounds and localization limit remain substantive probabilistic obligations.
The stopped-moment absorption theorem takes the stopped Taylor/Doob
inequality as a premise and does not prove it. Native component moments
use the repaired coherent E3 interface rather than the invalid legacy
unrestricted sign law. No pending theorem is counted as certified.

After independent verification succeeds, integrate the checked modules into
the canonical paths and register the full audit. Do not mark O2 closed before
all the actual manuscript consumers and their dependencies are checked.
