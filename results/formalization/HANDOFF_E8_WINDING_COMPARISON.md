# Open Math OS handoff for the E8 winding comparison

Fetch GitHub main and read [the proof](e8-winding-comparison/PROOF.md) and [the exact scope](e8-winding-comparison/SCOPE.md). Import `SquareIce.TorusLimit.E8WindowCircuitComparison`.

The main comparison is `zeroWindingPMF_window_negativeOpenFamily_comparison`. The general decreasing-event comparison is `zeroWindingPMF_window_decreasing_comparison`. The exact change of law is `zeroWindingPMF_window_conditional_eq_e8`. These declarations concern the actual normalized both-zero-winding law. We use the weighted exchange preserving every integer period gain of each exterior, and the verified projected FKG theorem for the reveal-filtered E8 law.

For a specified positive open contour, use `zeroWindingPMF_openBoundary_decreasing_comparison` and `IsHomogeneousOpenReveal`. Prescribe every contour edge open. It suffices that each crossing square indexes one of these edges. The exchange also preserves any remaining prescribed open edges. The exact change of law with these edges retained is `zeroWindingPMF_openBoundary_conditional_eq_e8`.

For exterior conditioning, use `zeroWindingPMF_openBoundary_exterior_conditional_inter`. It removes an exterior event of positive joint mass while retaining the prescribed boundary and an additional interior event. `preimage_e8WindowExteriorFibre` identifies the full exterior observation with the existing `polarExteriorFibre` on the both-zero carrier. The two winding conditions are retained through `isE8WindowExteriorEvent_zeroWindingEvent`.

1. Instantiate the full open reveal for the parent positive contour and the events from `GeometricPartialCircuitEvents.lean`. Verify the representative and connectivity conditions for the reveal and the interior support of the circuit and negative boundary edges. Identify the actual explored region and full exterior observation in (329).
2. Prove the nondegenerate homogeneous-boundary circuit estimate (331). Transport the matching E8 probability to the literal both-zero-winding law through `zeroWindingPMF_openBoundary_conditional_eq_e8`.
3. Prove the protective inclusion, disjointness and volume-uniform fibre inequality for the geometrically highest crossing. Supply that inequality to the adaptive ordered-pair decrement.
4. Add the root import and register `tests/square_ice/E8WindowCircuitComparisonAudit.lean`. Run the complete incremental build and serial audit registry. The seven focused source modules and standalone audit passed with warnings fatal.

The source is [DKKLM, arXiv:2603.06268v1](https://arxiv.org/abs/2603.06268v1), particularly Corollary 16.6 and Lemmas 18.4, 18.5 and 19.4.
