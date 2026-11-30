# Scope and verification

`E8WindowCircuitComparison.lean` proves the comparison on the actual `zeroWindingPMF` for an even period, $c\geq1$, a one-face interior margin, connectivity along crossing even diagonals, the stated square support conditions, and positive joint conditioning mass. The proof constructs the reveal and checks the correspondence on the E8 support. The transfer retains the literal `zeroWindingEvent` and requires no lattice condition on the projected both-zero law.

The extension in `E8WindowAssociation.lean` permits any connected positive boundary reveal whose prescribed open edges include the crossing even diagonals. The representative conditions and marked endpoint support are explicit in `IsHomogeneousOpenReveal`. The exchange preserves each of the prescribed open edges. The negative events must still be determined by the specified interior observations.

## Remaining steps

1. For the actual parent contour of DKKLM Lemma 19.4, prove `InteriorInFundamentalSquare`, `CrossingBoundaryConnected` and the support conditions. Identify the positive open contour, the negative open boundary edges and the candidate circuit families from `GeometricPartialCircuitEvents.lean` with the events in the new comparison. Verify the exterior observation in (329) on the explored domains.
2. Prove the nondegenerate homogeneous circuit bound in (331), uniformly at the stipulated annulus scales. The exact change of law `zeroWindingPMF_window_conditional_eq_e8` transports a matching homogeneous E8 estimate.
3. Prove the protective inclusion and disjointness for the geometrically highest crossing on the actual exterior fibres. Supply the uniform positive local mass inequality to the adaptive ordered-pair decrement. The fully explored form of Lemma 19.4, the uniform decrement, the quenched invariance principle, and the main theorem remain open. [DKKLM, (329)–(331)](https://arxiv.org/html/2603.06268v1)

## Verification

The four source modules changed for prescribed open edges and `tests/square_ice/E8WindowCircuitComparisonAudit.lean` compiled with warnings fatal on Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The standalone audit checked 192 public, private and generated declarations across seven modules. The only axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

The extended proof was checked in the focused import closure of `280a31b4e4a382f3be72e73871d9c9c3d2369b60` with matching-source cached dependency artifacts. The previous strict incremental build in the partial checkout stopped at the existing deprecation in `Carleson/TwoSidedCarleson/WeakCalderonZygmund.lean:190`. The serial registry stopped at its first audit because `SquareIce.Analysis.ActualFiniteGreenKubo` had not been built. Repository-wide verification and audit registration remain pending.
