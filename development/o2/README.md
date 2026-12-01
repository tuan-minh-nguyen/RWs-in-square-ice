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

The completed run 46540916618 elaborated O2PhysicalFaceLp,
O2CorrectorExponentCompatibility and O2ManuscriptMultiplier, then stopped at
an incorrectly qualified Mathlib Fatou theorem. The correction is commit
6d46637f240443347d4ad35b2484978384959cad. The complete axiom gate did not run.
Elaboration of these three modules is not final certification.

Pending implementations include physical multiplier norms and common
representatives; strong forward/curl projection and Hodge identities; real
projection identification; qualitative and quantitative mass errors; regularized
cutoff covariance and higher moments under coherent E3; half-rate resolvent
minimum estimates and dyadic summation. The actual averaging weight
construction, full physical stationary comparison estimates, symmetry and
energy identification, spectral density identification, and literal manuscript
occupation consumers remain to be completed and audited. The native component
moments depend on the repaired coherent E3 interface, not the invalid legacy
unrestricted sign law.

After independent verification succeeds, integrate the checked modules into
the canonical paths and register the full audit. Do not mark O2 closed before
all the actual manuscript consumers and their dependencies are checked.
