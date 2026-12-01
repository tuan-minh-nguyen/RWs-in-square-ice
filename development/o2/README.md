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

Completed run 46554816120 elaborated O2PhysicalFaceLp,
O2CorrectorExponentCompatibility, O2ManuscriptMultiplier, O2ProjectionFatou,
and O2DyadicSummation. The remaining three reported error classes were addressed
in 3f412e6138059548cc621a3ba241ccfa218314ab. Completed run 46559060921
additionally reported two spectral elaboration failures; their corrections
are in 9a7494752fca52d05a5b810dce4b5ab1456910dd. These corrections and the
subsequently added modules have not yet passed the complete gate.

The batch includes explicit symmetric averaging weights and real-radius
rescaling, the actual low-frequency resolvent series and splitting estimate,
transport of massive and projected energies under reflection and transposition,
the regularized cutoff at finite exponents, and a construction of the
finite-covariance spectral measure from positivity of the actual translation
Gram matrices. The new declarations are development proofs, not certified
results. The averaging weights use a compactly supported piecewise polynomial
profile with two controlled finite differences. The spectral convention uses
normalized Haar measure on the unit torus, as in Mathlib's multivariate Fourier
file.

Outstanding work includes complete elaboration and axiom checking of all
modules, the literal manuscript consumers (including the averaging derivative
and forcing estimates at the chosen scales), the logarithmic choice of
splitting index, identification of the limiting trace with the manuscript
spectral integral and its normalization, and the maximal-current eighth-moment
probability estimate needed for qlow8. The native component moments depend on
the repaired coherent E3 interface, not the invalid legacy unrestricted
sign law. The conditional eighth-moment algebra does not establish the
probabilistic maximal estimate.

After independent verification succeeds, integrate the checked modules into
the canonical paths and register the full audit. Do not mark O2 closed before
all the actual manuscript consumers and their dependencies are checked.
