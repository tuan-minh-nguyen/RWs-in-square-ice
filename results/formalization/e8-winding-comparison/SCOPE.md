# Scope and verification

`E8WindowCircuitComparison.lean` proves the comparison on the actual `zeroWindingPMF` for an even period, $c\geq1$, a one-face interior margin, connectivity along crossing even diagonals, the stated square support conditions, and positive joint conditioning mass. The proof constructs the reveal and checks the correspondence on the E8 support. The transfer retains the literal `zeroWindingEvent` and requires no lattice condition on the projected both-zero law.

The extension in `E8WindowAssociation.lean` permits any connected positive boundary reveal whose prescribed open edges include the crossing even diagonals. The representative conditions and marked endpoint support are explicit in `IsHomogeneousOpenReveal`. The exchange preserves each of the prescribed open edges. The negative events must still be determined by the specified interior observations.

With that boundary fixed, `zeroWindingPMF_openBoundary_exterior_conditional_inter` proves the homogeneous Markov identity with one additional interior conditioning event and a positive joint conditioning mass. The exterior observation fixes or reads all exterior heights and all auxiliary edges outside the interior squares. The winding event is exterior because the origin and its translates by the torus periods are exterior. The result is stated on the normalized both-zero law and applies to the existing full exterior fibre through `preimage_e8WindowExteriorFibre`.

`E8PlanarHeightFibre.lean` identifies the planar height completions of a full exterior with the actual torus height fibre under the one-face margin. At $c=1$, it further identifies the planar carrier with the support of the auxiliary law on that fibre and proves the exact uniform counting probability. This transport is for square ice and a fixed reference exterior.

`E8GeometricCircuitComparison.lean` proves the full positive-contour reveal hypotheses on the canonical geometric interior. It uses the actual signed open circuit with a Jordan interior containing the annulus centre. With the forced negative edges supported on interior or crossing squares, and the candidate edges outside the prescribed set supported there as well, it proves the identities and comparison of (329) and (330) for the specified contour and exterior. The ratio comparison keeps the positive joint conditioning mass. The product comparison on the contour also holds when the additional mass vanishes. At $c=1$, actual open circuit and signed agreement circuit masses agree after intersection with any event, by equality on the support. The winding argument applies to a positive path avoiding the endpoints of the prescribed edges.

## Remaining steps

1. Construct the actual parent contour and the prescribed set of explored edges for the adaptive observation. Verify that the forced negative edges and all unread edges of a candidate circuit have the stated support and that the conditioning observation is exterior.
2. Prove the nondegenerate homogeneous circuit bound in (331), uniformly at the stipulated annulus scales. The planar height identification at $c=1$ and `zeroWindingPMF_positiveBoundary_negativeCircuit_eq_e8` give exact representations of the remaining probability.
3. Prove the protective inclusion and disjointness for the geometrically highest crossing on the actual exterior fibres. Supply the uniform positive local mass inequality to the adaptive ordered-pair decrement. The fully explored form of Lemma 19.4, the uniform decrement, the quenched invariance principle, and the main theorem remain open. [DKKLM, (329)–(331)](https://arxiv.org/html/2603.06268v1)

## Verification

The changed source modules, their circuit-comparison client, and `tests/square_ice/E8WindowCircuitComparisonAudit.lean` compiled with warnings fatal on Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The standalone audit checked 204 public, private and generated declarations across seven modules. The only axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

The exterior extension was checked in the focused import closure of `15dba05f7c0f97736770bb7f66a2ad7f29502455` with matching-source cached dependency artifacts. The project verified 1,715 local modules and the full 1,087-audit registry through `90fdeb183081c20d211b385039cb50cde29392ea`, including the exterior extension on `41b7236945df62756e616e790bc7f0edd1961384`. [Verification record](../verification/run-MAIN6-sync-summary.log)

The two new source modules compiled with warnings fatal and with their canonical imports. The standalone audits checked 69 declarations in `E8GeometricCircuitComparison.lean` and 36 in `E8PlanarHeightFibre.lean`, with the same permitted axiom set. The full registry and root integration for these two modules remain pending.
