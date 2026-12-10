import SquareIce.Probability.DCKMOGeneratedStrip
import SquareIce.Probability.DCKMOSlitComparison
import SquareIce.Probability.DCKMOStripExtremalObservation
import SquareIce.Probability.DCKMORectangleWalkSeparation
import SquareIce.Probability.DCKMOStripBetween
import SquareIce.Probability.DCKMOReflectedSlit
import SquareIce.Probability.DCKMOStripJointObservation
import SquareIce.Probability.DCKMOSlitObservation
import SquareIce.Probability.DCKMOSlitBoundary
import SquareIce.Probability.DCKMOSlitTrace
import SquareIce.Probability.DCKMOSlitDomainComparison
import SquareIce.Probability.DCKMOSlitHalfBound
import SquareIce.Probability.DCKMOSlitExcursion
import SquareIce.Probability.DCKMOSlitSquare
import SquareIce.Probability.DCKMOSlitReflection
import SquareIce.Probability.DCKMOSlitWitnessComparison
import SquareIce.Probability.DCKMOSlitConditional
import SquareIce.Probability.DCKMOSlitBound
import SquareIce.Probability.DCKMOAbsoluteStripFKG
import SquareIce.Probability.DCKMOBridgeSigns
import SquareIce.Probability.DCKMOUntrimmedCrossing
import SquareIce.Probability.DCKMOStripSquareLaw
import SquareIce.TorusLimit.AbsoluteProfileHeatBathConvergence
import Lean

set_option autoImplicit false
set_option warningAsError true

open Lean Elab Command Set SquareIce.DCKMOStripBoundary

elab "audit_module_axioms " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on axioms: {axioms.toList}"
    logInfo m!"{declaration} depends on axioms: {axioms.toList}"
  logInfo m!"Audited {declarations.size} declarations in {mod.getId}"

-- The admissible strip boundary is unique for the two intervals in the
-- slit estimate, with an arbitrary displacement on the top row.
example (n w : ℕ) (i k : ℤ) (hk : 1 ≤ k) :
    ∃! ξ : stripBoundary n → ℤ,
      IsGreatest (cappedSlitBoundaries n (Finset.Icc 0 (w : ℤ))
        (Finset.Icc i (i + w)) k) ξ :=
  existsUnique_greatest_slit_boundary n _ _ k hk

-- The column restriction gives the exact product of the two counts.
example {l a r : ℤ} {n : ℕ} (hl : l ≤ a) (hr : a ≤ r) (S : Set (stripRectangle l r n))
    (f : stripRectangle l r n → ℤ)
    (hc : ∀ x : stripRectangle l r n, x.1.1 = a → x ∈ S) :
    let left := Set.inclusion (stripRectangle_left_subset n hr)
    let right := Set.inclusion (stripRectangle_right_subset n hl)
    Nat.card (heightsWithTrace S f) =
      Nat.card (heightsWithTrace (left ⁻¹' S) (f ∘ left)) *
        Nat.card (heightsWithTrace (right ⁻¹' S) (f ∘ right)) := by
  simpa only [Nat.card_prod] using Nat.card_congr (stripHeightEquiv_of_fixed_column hl hr S f hc)

#check @existsUnique_maximal_height_extension
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.finite_strip_joint_side_crossings
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.strip_eighteen_joint_side_crossings
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.exists_domain_of_extremal_sideCrossings
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.cappedStripTrace_mass_le_flat
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.cappedExactBoundary_crossing_le_two_mul_outer
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.exists_flat_domain_crossing_ge_middleStrip
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.flatSquareNorthCrossingProbability_ge_middleStrip
#check @SquareIce.DCKMOQuadParity.exists_cycle_of_four_rectangle_crossings
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.flatStripSquareHighCircuitProbability_ge_middleStrip
#check @SquareIce.DCKMOQuadParity.latticeWalkPolygon_winding_ne_zero_of_mem_interior
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.centredAnnulusCircuit_of_rayParity
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.flatStripSquareHighAnnulusProbability_ge_middleStrip
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.flatStripSquareHighAnnulusProbability_height102_ge_middleStrip
#check @exists_greatest_capped_height_on_rectangle
#check @exists_strip_height_with_reference_column
#check @stripBlock_reference_column_probability_lower
#check @stripHeightEquiv_of_fixed_column
#check @exists_strip_exchange
#check @abs_sub_finiteUniformMass_strip_of_clearance
#check @existsUnique_stripProbability
#check @exists_stripProbability_finite_domain_approximation
#check @heightTraceFibreEquiv
#check @referenceStripProbability_limit_spatialMarkov
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.generatedFace_referenceStripProbability_limit_spatialMarkov
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.generatedFaceVerticalReflection_parity
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.ambientGeneratedFaceBoundaryEdges_latticeCycleInterior
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.exists_generatedFaceBoundaryCycle
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.latticeCycleInterior_verticalReflection
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.latticeCycleInterior_preconnected
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.existsUnique_leftmostStripCrossing
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.stripLowCrossing_of_boundaryCrossing
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.exists_measurable_isLeftmostStripCrossing_exterior
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.generatedFace_stripProbability_leftmost_spatialMarkov
#check @SquareIce.DCKMOQuadParity.rectCrossings_intersect
#check @SquareIce.DCKMOQuadParity.stripCrossings_disjoint_of_between
#check @SquareIce.DCKMOQuadParity.innerStripCrossing_hits_line_of_outer_excursion
#check @SquareIce.DCKMOQuadParity.exists_first_vertical_line_prefix
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.generatedFaceQuad_one_half_le_low_crossing
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.slit_trace_pair_sum_le
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.stripBetweenCycle_isCycle
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.stripBetweenCycleInterior_subset_leftmost
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.not_faceCorners_subset_stripBetweenCycleInterior_of_avoiding
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.reflectedSlitCycle_isCycle
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.reflectedSlit_one_half_le_low_crossing
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.not_high_stripCrossing_of_low_reflectedSlit_crossing
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.existsUnique_rightmostStripCrossing
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.latticeCycleInterior_reflectedStripBetweenCycle
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.stripBetweenCycleInterior_subset_rightmost
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.exists_measurable_strip_extrema_exterior
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.generatedFace_stripProbability_extrema_spatialMarkov
#check @SquareIce.DCKMOQuadParity.stripWalk_support_between_outerCrossings
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.SlitCrossingFamilies.spatialMarkov_with_extrema
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.reflectedSlit_arcs_on_common_boundary
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.mem_stripBetween_paths_of_adjacent_outside
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.generatedFace_exactBoundary_admissible
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.exists_slit_raised_exactBoundaries
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.mem_generatedFaceDomain_stripBetweenCycle_of_avoiding
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.exists_slit_pulled_low_comparison
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.exists_slit_pushed_high_comparison
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.slit_even_levels
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.reflectedSlit_outer_high_probability_le_half
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.slit_right_excursion_probability_le_half
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.slit_square_high_probability_le_half
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.slit_bounded_excursion_probability_le_half
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.slit_left_excursion_probability_le_half
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.ClippedStripCrossing.crossing_between_of_avoiding
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.ClippedStripCrossing.disjoint_of_crossing_between
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.SlitCrossingFamilies.trace_high_probability_le_half
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.SlitCrossingFamilies.measurableSet_traceObservation
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.SlitCrossingFamilies.strip_high_probability_on_trace_le_half
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.SlitCrossingFamilies.strip_high_probability_given_selected_crossings_le_half
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.slit_high_probability_on_six_witnesses_le_half
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.slit_high_probability_on_witnesses_le_half
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.exists_slitHighEvent_le_one_sub_sixth
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.clippedStripCrossingEvent_limit_cbc
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.clippedStripCrossingEvents_low_fkg
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.aligned_even_slit_probability_le
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.offset_even_slit_probability_le
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.highSlitCrossing_probability_le
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.exists_greatestSlitProbability_high_crossing_le
#check @referenceStripProbability_limit_absolute_fkg_iUnion
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.signedFibre_card_le_four_mul_card_positive_pair
#check @SquareIce.TorusLimit.PositiveFiniteLaw.pushForward_l1Dist_le_of_common_atom

#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.absoluteTrace_probability_le_of_le
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.stripBetween_bridge_on_absoluteTrace_ge
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.bridge_probability_ge_two_highWindowCrossings
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.middleWindow_bridge_probability_ge
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.middleStrip_bridge_probability_ge_two_crossings
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.middleStrip_bridge_at_divided_height
#check @SquareIce.DCKMOQuadParity.bottomWalks_intersect_of_interlaced
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.middleStrip_longCrossing_probability_ge
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.middleStrip_aligned_slit_probability_ge_topRow_sq
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.middleStrip_longCrossing_probability_ge_topRow
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.middleStrip_longCrossing_probability_ge_vertical
#check @SquareIce.RaySpinka.DCKMOBoundaryPushing.middleStrip_eighteen_crossing_probability_ge

audit_module_axioms SquareIce.Probability.DCKMOStripBoundary
audit_module_axioms SquareIce.Probability.DCKMOStripBlock
audit_module_axioms SquareIce.Probability.DCKMOStripExchange
audit_module_axioms SquareIce.Probability.DCKMOStripComparison
audit_module_axioms SquareIce.Probability.DCKMOHeightRestriction
audit_module_axioms SquareIce.Probability.DCKMOStripLimit
audit_module_axioms SquareIce.Probability.DCKMOStripMarkov
audit_module_axioms SquareIce.Probability.DCKMOGeneratedStrip
audit_module_axioms SquareIce.Probability.DCKMOCycleInterior
audit_module_axioms SquareIce.Probability.DCKMOSlitComparison
audit_module_axioms SquareIce.Probability.DCKMOCycleConnectivity
audit_module_axioms SquareIce.Probability.DCKMOExtremalCrossing
audit_module_axioms SquareIce.Probability.DCKMOStripExtremal
audit_module_axioms SquareIce.Probability.DCKMOStripExtremalObservation
audit_module_axioms SquareIce.Probability.DCKMORectangleWalkSeparation
audit_module_axioms SquareIce.Probability.DCKMOStripBetween
audit_module_axioms SquareIce.Probability.DCKMOReflectedSlit
audit_module_axioms SquareIce.Probability.DCKMOStripJointObservation
audit_module_axioms SquareIce.Probability.DCKMOSlitObservation
audit_module_axioms SquareIce.Probability.DCKMOSlitBoundary
audit_module_axioms SquareIce.Probability.DCKMOSlitTrace
audit_module_axioms SquareIce.Probability.DCKMOSlitDomainComparison
audit_module_axioms SquareIce.Probability.DCKMOSlitHalfBound
audit_module_axioms SquareIce.Probability.DCKMOSlitExcursion
audit_module_axioms SquareIce.Probability.DCKMOSlitSquare
audit_module_axioms SquareIce.Probability.DCKMOSlitReflection
audit_module_axioms SquareIce.Probability.DCKMOSlitWitnessComparison
audit_module_axioms SquareIce.Probability.DCKMOSlitConditional
audit_module_axioms SquareIce.Probability.DCKMOSlitSelection
audit_module_axioms SquareIce.Probability.DCKMOSlitEstimate
audit_module_axioms SquareIce.Probability.DCKMOStripOrder
audit_module_axioms SquareIce.Probability.DCKMOSlitFKG
audit_module_axioms SquareIce.Probability.DCKMOStripTransport
audit_module_axioms SquareIce.Probability.DCKMOSlitAligned
audit_module_axioms SquareIce.Probability.DCKMOSlitBound
audit_module_axioms SquareIce.Probability.DCKMOStripFKG
audit_module_axioms SquareIce.Probability.DCKMOAbsoluteStripFKG
audit_module_axioms SquareIce.Probability.DCKMOBridgeSigns
audit_module_axioms SquareIce.Probability.DCKMODomainChange
audit_module_axioms SquareIce.Probability.DCKMOAbsoluteTrace
audit_module_axioms SquareIce.Probability.DCKMOBridgeHeight
audit_module_axioms SquareIce.Probability.DCKMOBridgeSlit
audit_module_axioms SquareIce.Probability.DCKMOBridgeGeometry
audit_module_axioms SquareIce.Probability.DCKMOBridgeStripComparison
audit_module_axioms SquareIce.Probability.DCKMOBridgeInner
audit_module_axioms SquareIce.Probability.DCKMOBridgeExteriorLaw
audit_module_axioms SquareIce.Probability.DCKMOBridgeConditional
audit_module_axioms SquareIce.Probability.DCKMOBridgeSelection
audit_module_axioms SquareIce.Probability.DCKMOBridgeFinite
audit_module_axioms SquareIce.Probability.DCKMOHeightTransport
audit_module_axioms SquareIce.Probability.DCKMOBridgeStripLimit
audit_module_axioms SquareIce.Probability.DCKMOBridge
audit_module_axioms SquareIce.Probability.DCKMOMiddleStripReflection
audit_module_axioms SquareIce.Probability.DCKMOMiddleStripEndpoints
audit_module_axioms SquareIce.Probability.DCKMOLongCrossingGeometry
audit_module_axioms SquareIce.Probability.DCKMOLongCrossing
audit_module_axioms SquareIce.Probability.DCKMOUntrimmedCrossing
audit_module_axioms SquareIce.Probability.DCKMOQuadCrossings
audit_module_axioms SquareIce.Probability.DCKMOSublevelObservation
audit_module_axioms SquareIce.Probability.DCKMOFiniteObservation
audit_module_axioms SquareIce.Probability.DCKMORectangularQuad
audit_module_axioms SquareIce.Probability.DCKMOSideSquareBound
audit_module_axioms SquareIce.Probability.DCKMOFiniteSideComparison
audit_module_axioms SquareIce.Probability.DCKMOStripSideComparison
audit_module_axioms SquareIce.Probability.DCKMOSideCrossingDomain
audit_module_axioms SquareIce.Probability.DCKMOSideCrossingSelection
audit_module_axioms SquareIce.Probability.DCKMOCappedTraceComparison
audit_module_axioms SquareIce.Probability.DCKMOStripSideDomainLaw
audit_module_axioms SquareIce.Probability.DCKMOStripFlatSquare
audit_module_axioms SquareIce.Probability.DCKMOCycleExtraction
audit_module_axioms SquareIce.Probability.DCKMORectangleIntersections
audit_module_axioms SquareIce.Probability.DCKMOFourRectangleCircuit
audit_module_axioms SquareIce.Probability.DCKMOFlatStripCircuit
audit_module_axioms SquareIce.Probability.DCKMOCycleWinding
audit_module_axioms SquareIce.Probability.DCKMOContinuousCycle
audit_module_axioms SquareIce.Probability.DCKMOFlatStripAnnulus
audit_module_axioms SquareIce.Probability.DCKMOSquareScaleComparison
audit_module_axioms SquareIce.Probability.DCKMOStripSquareLaw
audit_module_axioms SquareIce.TorusLimit.AbsoluteProfileHeatBathConvergence
