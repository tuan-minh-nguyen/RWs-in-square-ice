import SquareIce.TorusLimit.DKKLMCrossDomainMarkov
import SquareIce.TorusLimit.ProtectiveFiniteFibre
import SquareIce.TorusLimit.DKKLMIntermediateLevelNesting
import SquareIce.TorusLimit.SmallScaleCircuitWitnesses
import SquareIce.TorusLimit.DKKLMAdaptiveSmallWidthClient

set_option warningAsError true

/-!
# A charged two-domain period-32 client

The first domain is the existing radius-twelve `outerDomain`.  The second is
built from the actual radius-fourteen `smallScaleCircuit finiteSeed 6`.
Its marks and crossing edges are exterior to the first domain.  The existing
`finiteState` charges the first positive contour, all negative open edges of
the separate radius-eight inner circuit, and the second positive contour.
No projected atom lattice condition is used.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory Set

namespace SquareIce.TorusLimit.DKKLMAuxiliary.CrossDomainClient

open InfiniteVolume DKKLMPolarExplored GeometricPartialCircuit ProjectedSignedLaw Lemma18_5Transport
open ProtectiveFiniteFibre SmallScaleWitnesses
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.PartialCircuitBlocking
open SquareIce.DKKLMIntermediateLevelGeometry
open SquareIce.RaySpinka.PlanarDuality
open SquareIce.TorusLimit.AdaptiveStartSideBlocking
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.AdaptiveSmallWidth.Client

noncomputable section

/-- A second geometric contour, strictly larger than the existing diamonds. -/
def largerCircuit : List Lattice := smallScaleCircuit finiteSeed 6

lemma nearbyEvenCentre_finiteSeed : nearbyEvenCentre finiteSeed = finiteSeed := by
  norm_num [nearbyEvenCentre, finiteSeed, EvenFace, Int.even_iff]

lemma largerCircuit_eq : largerCircuit = centredDiamond finiteSeed 14 := by
  rw [largerCircuit, smallScaleCircuit, nearbyEvenCentre_finiteSeed]
  rfl

lemma outerCircuit_eq : outerCircuit = centredDiamond finiteSeed 12 := by
  norm_num [outerCircuit, centredDiamond, diamond, diagSegment, diagPoint, finiteSeed]
  decide

lemma innerCircuit_eq : innerCircuit = centredDiamond finiteSeed 8 := by
  norm_num [innerCircuit, centredDiamond, diamond, diagSegment, diagPoint, finiteSeed]
  decide

/-- Concentric diamond vertex lists at different radii are disjoint. -/
lemma centredDiamond_disjoint_of_radius_ne {n m : ℕ} (hnm : n ≠ m) :
    (centredDiamond finiteSeed n).Disjoint (centredDiamond finiteSeed m) := by
  rw [List.disjoint_left]
  intro z hzN hzM
  rw [centredDiamond, List.mem_map] at hzN hzM
  obtain ⟨x, hx, rfl⟩ := hzN
  obtain ⟨y, hy, hxy⟩ := hzM
  have heq : y = x := add_left_cancel hxy
  subst y
  have hxr := diamond_natAbs_sum hx
  have hyr := diamond_natAbs_sum hy
  apply hnm
  omega

lemma inner_larger_disjoint : innerCircuit.Disjoint largerCircuit := by
  rw [innerCircuit_eq, largerCircuit_eq]
  exact centredDiamond_disjoint_of_radius_ne (by norm_num)

lemma outer_larger_disjoint : outerCircuit.Disjoint largerCircuit := by
  rw [outerCircuit_eq, largerCircuit_eq]
  exact centredDiamond_disjoint_of_radius_ne (by norm_num)

lemma largerShape : ObservationCircuitShape largerCircuit := by
  rw [largerCircuit]
  exact smallScaleCircuit_observationShape finiteSeed (by norm_num)

lemma largerCircuit_flatOdd : SignedAgreementCircuit flatOddHeight 1 largerCircuit := by
  rw [flatOddHeight_eq_zeroEvenHeight finiteSeed]
  have heq : zeroEvenHeight 0 true = zeroEvenHeight finiteSeed true := by
    funext z
    by_cases hz : EvenFace z <;> simp [zeroEvenHeight, hz]
  rw [← heq]
  exact signedAgreementCircuit_of_observationShape_zeroEven largerShape

/-- Every radius-fourteen vertex has the fundamental-square margin. -/
lemma largerCircuit_mem_window : ∀ z ∈ largerCircuit,
    1 ≤ z.1 ∧ z.1 ≤ (32 : ℤ) - 2 ∧ 1 ≤ z.2 ∧ z.2 ≤ (32 : ℤ) - 2 := by
  intro z hz
  rw [largerCircuit_eq, centredDiamond, List.mem_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hb := latticeRadius_le hw
  rw [mem_zero_latticeRadius] at hb
  have hx : -14 ≤ w.1 ∧ w.1 ≤ 14 := by omega
  have hy : -14 ≤ w.2 ∧ w.2 ≤ 14 := by omega
  norm_num [finiteSeed]
  omega

/-- First and second vertices of the actual NE segment. -/
def largerPlusPoint : Lattice := finiteSeed + ((14 : ℤ), 0)
def largerMinusPoint : Lattice := finiteSeed + ((13 : ℤ), 1)

lemma largerPlusPoint_mem_circuit : largerPlusPoint ∈ largerCircuit := by
  rw [largerCircuit_eq, centredDiamond, List.mem_map]
  refine ⟨((14 : ℤ), 0), ?_, rfl⟩
  apply mem_diamond.mpr
  exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

lemma largerMinusPoint_mem_circuit : largerMinusPoint ∈ largerCircuit := by
  rw [largerCircuit_eq, centredDiamond, List.mem_map]
  refine ⟨((13 : ℤ), 1), ?_, rfl⟩
  apply mem_diamond.mpr
  apply Or.inl
  apply mem_diagSegment.mpr
  exact ⟨1, by norm_num, by norm_num [diagPoint]⟩

/-- Geometric labels only; they are not asserted to be signed arcs. -/
noncomputable def largerPlus : List Lattice :=
  largerCircuit.filter fun z => decide (z = largerPlusPoint)
noncomputable def largerMinus : List Lattice :=
  largerCircuit.filter fun z => decide (z ≠ largerPlusPoint)

lemma largerPlus_subset : largerPlus ⊆ largerCircuit := by
  intro z hz
  exact (List.mem_filter.mp hz).1

lemma largerMinus_subset : largerMinus ⊆ largerCircuit := by
  intro z hz
  exact (List.mem_filter.mp hz).1

lemma largerLabels_cover : ∀ z ∈ largerCircuit, z ∈ largerPlus ∨ z ∈ largerMinus := by
  intro z hz
  by_cases hp : z = largerPlusPoint
  · exact Or.inl (List.mem_filter.mpr ⟨hz, decide_eq_true hp⟩)
  · exact Or.inr (List.mem_filter.mpr ⟨hz, decide_eq_true hp⟩)

lemma largerPlus_head : largerPlusPoint ∈ largerPlus := by
  exact List.mem_filter.mpr ⟨largerPlusPoint_mem_circuit, by simp⟩

lemma largerMinus_second : largerMinusPoint ∈ largerMinus := by
  apply List.mem_filter.mpr
  refine ⟨largerMinusPoint_mem_circuit, decide_eq_true ?_⟩
  norm_num [largerPlusPoint, largerMinusPoint, finiteSeed, Prod.ext_iff]

lemma largerSecond_not_plus : largerMinusPoint ∉ largerPlus := by
  norm_num [largerPlus, largerPlusPoint, largerMinusPoint, finiteSeed, Prod.ext_iff]

/-- The second, exterior local domain. -/
noncomputable def largerDomain : PolarDomain 32 :=
  geometricPolarDomainOfCircuitWindow 32 (by decide) largerCircuit_flatOdd
    largerPlus largerMinus largerPlus_subset largerMinus_subset largerLabels_cover
    largerPlusPoint largerMinusPoint largerPlus_head largerMinus_second
    largerSecond_not_plus largerCircuit_mem_window

lemma largerDomain_interiorMargin : InteriorInFundamentalSquare largerDomain :=
  (circuitBoundaryGeometry_geometricPolarDomainOfCircuitWindow (L := 32) (by decide)
    largerCircuit_flatOdd largerPlus_subset largerMinus_subset largerLabels_cover
    largerPlusPoint largerMinusPoint largerPlus_head largerMinus_second
    largerSecond_not_plus largerCircuit_mem_window).1

lemma largerDomain_circuitBoundaryGeometry : CircuitBoundaryGeometry largerDomain largerCircuit :=
  (circuitBoundaryGeometry_geometricPolarDomainOfCircuitWindow (L := 32) (by decide)
    largerCircuit_flatOdd largerPlus_subset largerMinus_subset largerLabels_cover
    largerPlusPoint largerMinusPoint largerPlus_head largerMinus_second
    largerSecond_not_plus largerCircuit_mem_window).2


/-- The north vertex of the larger diamond. -/
def largerNorthPoint : Lattice := (16, 30)

lemma largerNorthPoint_mem_circuit : largerNorthPoint ∈ largerCircuit := by
  rw [largerNorthPoint, largerCircuit_eq, centredDiamond, List.mem_map]
  refine ⟨((0 : ℤ), 14), ?_, by norm_num [finiteSeed]⟩
  apply mem_diamond.mpr
  apply Or.inr; apply Or.inl
  apply mem_diagSegment.mpr
  exact ⟨0, by norm_num, by norm_num [diagPoint]⟩

lemma crossDomain_sum_zmod_eq_sum_fin (n : ℕ) [NeZero n] (f : ZMod n → ℤ) :
    (∑ j, f j) = ∑ i : Fin n, f (ZMod.finEquiv n i) :=
  (Equiv.sum_comp (ZMod.finEquiv n).toEquiv f).symm

lemma outerSeed_not_boundary :
    Pick.toReal finiteSeed ∉ outerPolygon.boundary := by
  apply Pick.not_mem_boundary_of_crossZ_ne
  intro j
  unfold outerPolygon
  dsimp only
  fin_cases j <;> decide

lemma outerSeed_inside : Pick.toReal finiteSeed ∈
    boundedComplementInterior (agreementCircuitPolygon outerCircuit_flatOdd) := by
  rw [mem_boundedComplementInterior_iff_winding _ (agreementCircuitPolygon_isSimple _)]
  rw [← outerPolygon_eq_circuit]
  refine ⟨outerSeed_not_boundary, ?_⟩
  rw [Pick.winding_toReal_eq, crossDomain_sum_zmod_eq_sum_fin]
  unfold outerPolygon
  dsimp only
  decide

lemma largerNorthPoint_not_outerInterior : Pick.toReal largerNorthPoint ∉
    boundedComplementInterior (agreementCircuitPolygon outerCircuit_flatOdd) := by
  rw [mem_boundedComplementInterior_iff_winding _ (agreementCircuitPolygon_isSimple _)]
  rw [← outerPolygon_eq_circuit]
  rintro ⟨-, hw⟩
  have hz : outerPolygon.winding (Pick.toReal largerNorthPoint) = 0 := by
    rw [Pick.winding_toReal_eq, crossDomain_sum_zmod_eq_sum_fin]
    unfold outerPolygon
    dsimp only [largerNorthPoint, Pick.toReal]
    decide
  exact hw hz

lemma largerSeed_inside : Pick.toReal finiteSeed ∈
    boundedComplementInterior (agreementCircuitPolygon largerCircuit_flatOdd) := by
  exact smallScaleCircuit_mem_boundedComplementInterior finiteSeed (by norm_num)

/-- A height with opposite signs on the two vertex-disjoint contours. -/
def nestingHeight (z : Lattice) : ℤ :=
  if z ∈ largerCircuit then flatOddHeight z + 2 else flatOddHeight z

lemma outerCircuit_nestingHeight : SignedAgreementCircuit nestingHeight 1 outerCircuit := by
  apply (signedAgreementCircuit_congr_of_evenSpin
    (h := flatOddHeight) (g := nestingHeight) (fun z hz _ => ?_)).mp outerCircuit_flatOdd
  have hnot : z ∉ largerCircuit := List.disjoint_left.mp outer_larger_disjoint hz
  change signPow (flatOddHeight z / 2) = signPow (nestingHeight z / 2)
  rw [show nestingHeight z = flatOddHeight z from if_neg hnot]

lemma largerCircuit_nestingHeight : SignedAgreementCircuit nestingHeight (-1) largerCircuit := by
  have hneg : SignedAgreementCircuit (fun z => flatOddHeight z + 2) (-1) largerCircuit :=
    SurroundingCircuitBridge.signedAgreementCircuit_add_two_neg largerCircuit_flatOdd
  apply (signedAgreementCircuit_congr_of_evenSpin
    (h := fun z => flatOddHeight z + 2) (g := nestingHeight) (fun z hz _ => ?_)).mp hneg
  change signPow ((flatOddHeight z + 2) / 2) = signPow (nestingHeight z / 2)
  rw [show nestingHeight z = flatOddHeight z + 2 from if_pos hz]

lemma outer_larger_pathTrace_disjoint :
    Disjoint (PathTrace outerCircuit) (PathTrace largerCircuit) := by
  apply Set.disjoint_left.mpr
  intro p hpO hpL
  obtain ⟨w, hwO, hwL⟩ := exists_common_vertex_of_signedAgreementPath_trace_intersection
    outerCircuit_nestingHeight.path largerCircuit_nestingHeight.path ⟨hpO, hpL⟩
  exact List.disjoint_left.mp (disjoint_signedAgreementCircuit_one_neg_one
    outerCircuit_nestingHeight largerCircuit_nestingHeight) hwO hwL

/-- The radius-twelve strict Jordan interior lies inside radius fourteen. -/
lemma outerInterior_subset_largerInterior :
    boundedComplementInterior (agreementCircuitPolygon outerCircuit_flatOdd) ⊆
      boundedComplementInterior (agreementCircuitPolygon largerCircuit_flatOdd) := by
  exact boundedComplementInterior_subset_of_outer_vertex
    outerCircuit_nestingHeight largerCircuit_nestingHeight outer_larger_pathTrace_disjoint
    outerSeed_inside largerSeed_inside largerNorthPoint_mem_circuit
    largerNorthPoint_not_outerInterior

lemma outer_inside_larger (z : Lattice) : outerDomain.Inside z → largerDomain.Inside z := by
  intro hz
  change Pick.toReal (vertexRep 32 (vertexMod 32 z)) ∈
    boundedComplementInterior (agreementCircuitPolygon outerCircuit_flatOdd) at hz
  change Pick.toReal (vertexRep 32 (vertexMod 32 z)) ∈
    boundedComplementInterior (agreementCircuitPolygon largerCircuit_flatOdd)
  exact outerInterior_subset_largerInterior hz

lemma larger_marks_exterior_to_outer : ∀ v : Vertex 32,
    largerDomain.boundarySign v ≠ none → ¬ outerDomain.Inside (vertexRep 32 v) := by
  intro v hv hinside
  have hown : ¬ largerDomain.Inside (vertexRep 32 v) := by
    apply largerDomain.boundary_outside (vertexRep 32 v)
    rwa [vertexMod_vertexRep]
  exact hown (outer_inside_larger _ hinside)

lemma larger_cross_exterior_to_outer : ∀ q : Vertex 32,
    largerDomain.CrossingSquare q → ¬ outerDomain.InsideSquare q := by
  intro q hq hinside
  have hi : largerDomain.InsideSquare q :=
    ⟨outer_inside_larger _ hinside.1, outer_inside_larger _ hinside.2⟩
  exact (hq.mp hi.1) hi.2

lemma larger_empty_support_exterior_to_outer : ∀ q ∈ (∅ : Set (Vertex 32)),
    ¬ outerDomain.InsideSquare q := by
  simp

lemma largerCircuit_ne_outerCircuit : largerCircuit ≠ outerCircuit := by
  intro heq
  have hp : largerPlusPoint ∈ outerCircuit := heq ▸ largerPlusPoint_mem_circuit
  exact List.disjoint_left.mp outer_larger_disjoint hp largerPlusPoint_mem_circuit



/-- The first actual square of the negative inner circuit. -/
def chargedSquare : Vertex 32 := vertexMod 32 (23, 16)

lemma chargedSquare_observationEdge : ObservationEdge chargedSquare (24, 16) (23, 17) := by
  have h := observationEdge_evenDiagonal (L := 32) (by decide) (23, 16)
  simpa [chargedSquare, evenDiagonal, EvenFace, Int.even_iff] using h

lemma chargedSquare_inside : outerDomain.InsideSquare chargedSquare := by
  exact innerCircuit_support.2 (24, 16) (23, 17) chargedSquare
    (Or.inl inner_head_pair) chargedSquare_observationEdge

/-- One negative open square is a genuine decreasing raw signed event. -/
def clientA : Set (TorusSignedState 32) :=
  negativeOpenFamilyEvent ({({chargedSquare} : Finset (Vertex 32))} :
    Set (Finset (Vertex 32))) ∅

lemma clientA_decreasing : ∀ ⦃s t : TorusSignedState 32⦄,
    EvenSignedLE s t → t ∈ clientA → s ∈ clientA := by
  exact negativeOpenFamilyEvent_decreasing _ _

lemma clientA_interior : IsE8WindowInteriorEvent outerDomain (e8SignedEvent clientA) := by
  apply isE8WindowInteriorEvent_negativeOpenFamilyEvent (D := outerDomain) (by decide)
  intro K hK q hq _
  rw [Set.mem_singleton_iff] at hK
  subst K
  rw [Finset.mem_singleton] at hq
  subst q
  exact Or.inl chargedSquare_inside

lemma finiteState_mem_clientA : includeZeroWinding finiteState ∈ e8SignedEvent clientA := by
  rw [clientA, mem_e8SignedEvent_negativeOpenFamilyEvent_iff]
  refine ⟨{chargedSquare}, Set.mem_singleton _, ?_⟩
  intro q hq
  apply Or.inr
  rw [Finset.mem_singleton] at hq
  subst q
  have ho := finiteState_open_inner.2.2.2 (24, 16) (23, 17) chargedSquare
    (Or.inl inner_head_pair) chargedSquare_observationEdge
  exact of_decide_eq_true ho

lemma finiteSpin_of_mem_larger (z : Lattice) (hz : z ∈ largerCircuit) :
    finiteSpin (vertexMod 32 z) = true := by
  simp only [finiteSpin, decide_eq_true_eq]
  rw [vertexRep_vertexMod_of_mem_window 32 hz largerCircuit_mem_window]
  exact fun hzi => List.disjoint_left.mp inner_larger_disjoint hzi hz

lemma finiteState_largerCircuit :
    SignedAgreementCircuit (twoGaugeHeight finiteState.1) 1 largerCircuit := by
  rw [twoGaugeHeight_finiteState]
  apply (signedAgreementCircuit_congr_of_evenSpin
    (h := flatOddHeight) (g := finiteHeight) (fun z hz he => ?_)).mp largerCircuit_flatOdd
  rw [flatOdd_evenSpin_apply, evenSpin_finiteHeight_of_even he,
    finiteSpin_of_mem_larger z hz]
  rfl

lemma finiteState_open_larger : actualOpenObservationCircuit finiteState true largerCircuit := by
  apply actualOpenObservationCircuit_of_signedAgreementCircuit_of_canonicalEdges
    (a := finiteState) (s := true) (γ := largerCircuit) (by decide)
  · simpa only [observationSign] using finiteState_largerCircuit
  · rfl

lemma finiteState_mem_largerPositiveBoundary :
    finiteState ∈ positiveBoundaryPreimage (L := 32) largerCircuit := by
  rw [positiveBoundaryPreimage_eq_actual]
  exact finiteState_open_larger

lemma finiteState_mem_largerOpenBoundary : includeZeroWinding finiteState ∈
    e8OpenBoundaryEvent largerDomain
      (positiveCircuitReveal (by decide : Even 32) largerDomain_circuitBoundaryGeometry.shape).edgeSupport := by
  change finiteState ∈ includeZeroWinding (L := 32) ⁻¹' e8OpenBoundaryEvent largerDomain
    (positiveCircuitReveal (by decide : Even 32) largerDomain_circuitBoundaryGeometry.shape).edgeSupport
  rw [← positiveBoundaryPreimage_eq_e8OpenBoundaryEvent (by decide)
    largerDomain_circuitBoundaryGeometry]
  exact finiteState_mem_largerPositiveBoundary

lemma finiteState_mem_largerOpenBoundary_empty : includeZeroWinding finiteState ∈
    e8OpenBoundaryEvent largerDomain ∅ := by
  simp only [e8OpenBoundaryEvent_empty, Set.mem_ofPred_eq]
  exact finiteState_mem_largerOpenBoundary.1

/-- The positive reveal of the first, inner of the two positive contours. -/
noncomputable def outerReveal : EvenSpinReveal 32 :=
  positiveCircuitReveal (by decide : Even 32) outerDomain_circuitBoundaryGeometry.shape

lemma finiteState_mem_outerOpenBoundary : includeZeroWinding finiteState ∈
    e8OpenBoundaryEvent outerDomain outerReveal.edgeSupport := by
  rw [outerReveal]
  change finiteState ∈ includeZeroWinding (L := 32) ⁻¹' e8OpenBoundaryEvent outerDomain
    (positiveCircuitReveal (by decide : Even 32) outerDomain_circuitBoundaryGeometry.shape).edgeSupport
  rw [← positiveBoundaryPreimage_eq_e8OpenBoundaryEvent (by decide)
    outerDomain_circuitBoundaryGeometry]
  exact finiteState_mem_positiveBoundary

/-- Exact events used in the charged two-domain comparison. -/
def clientP : Set (ZeroWindingState 32) :=
  includeZeroWinding ⁻¹' e8OpenBoundaryEvent outerDomain outerReveal.edgeSupport
def clientU : Set (ZeroWindingState 32) := includeZeroWinding ⁻¹' e8SignedEvent clientA
def clientF : Set (ZeroWindingState 32) :=
  includeZeroWinding ⁻¹' (e8OpenBoundaryEvent largerDomain ∅ ∩ Set.univ)

lemma finiteState_mem_clientP : finiteState ∈ clientP := finiteState_mem_outerOpenBoundary
lemma finiteState_mem_clientU : finiteState ∈ clientU := finiteState_mem_clientA
lemma finiteState_mem_clientF : finiteState ∈ clientF :=
  ⟨finiteState_mem_largerOpenBoundary_empty, Set.mem_univ _⟩

lemma finiteState_mem_base_conditioning : finiteState ∈ clientP ∩ clientU :=
  ⟨finiteState_mem_clientP, finiteState_mem_clientU⟩

lemma finiteState_mem_retained_conditioning : finiteState ∈ clientP ∩ (clientU ∩ clientF) :=
  ⟨finiteState_mem_clientP, finiteState_mem_clientU, finiteState_mem_clientF⟩

lemma finiteState_pos_of_mem (X : Set (ZeroWindingState 32)) (hX : finiteState ∈ X) :
    0 < (zeroWindingPMF 32 1 le_rfl).toOuterMeasure X := by
  calc
    0 < zeroWindingPMF 32 1 le_rfl finiteState := finiteDelta_pos
    _ = (zeroWindingPMF 32 1 le_rfl).toOuterMeasure {finiteState} :=
      (PMF.toOuterMeasure_apply_singleton _ _).symm
    _ ≤ (zeroWindingPMF 32 1 le_rfl).toOuterMeasure X :=
      measure_mono (Set.singleton_subset_iff.mpr hX)

lemma client_base_conditioning_pos :
    0 < (zeroWindingPMF 32 1 le_rfl).toOuterMeasure (clientP ∩ clientU) :=
  finiteState_pos_of_mem _ finiteState_mem_base_conditioning

lemma client_retained_conditioning_pos :
    0 < (zeroWindingPMF 32 1 le_rfl).toOuterMeasure (clientP ∩ (clientU ∩ clientF)) :=
  finiteState_pos_of_mem _ finiteState_mem_retained_conditioning

lemma clientP_pos : 0 < (zeroWindingPMF 32 1 le_rfl).toOuterMeasure clientP :=
  finiteState_pos_of_mem _ finiteState_mem_clientP

lemma client_exterior_univ : IsE8WindowExteriorEvent outerDomain Set.univ := by
  intro a b _ _
  rfl

/-- A fully charged application of the two-domain decreasing comparison.
Both displayed conditioning events have positive mass, witnessed by the same
actual square-ice atom. The negative square is not on either positive contour. -/
theorem charged_twoDomain_comparison :
    0 < (zeroWindingPMF 32 1 le_rfl).toOuterMeasure clientP ∧
      0 < (zeroWindingPMF 32 1 le_rfl).toOuterMeasure (clientP ∩ clientU) ∧
      0 < (zeroWindingPMF 32 1 le_rfl).toOuterMeasure (clientP ∩ (clientU ∩ clientF)) ∧
      (zeroWindingPMF 32 1 le_rfl).toOuterMeasure (clientP ∩ clientU) /
          (zeroWindingPMF 32 1 le_rfl).toOuterMeasure clientP ≤
        (zeroWindingPMF 32 1 le_rfl).toOuterMeasure (clientP ∩ ((clientU ∩ clientU) ∩ clientF)) /
          (zeroWindingPMF 32 1 le_rfl).toOuterMeasure (clientP ∩ (clientU ∩ clientF)) := by
  refine ⟨clientP_pos, client_base_conditioning_pos, client_retained_conditioning_pos, ?_⟩
  exact zeroWindingPMF_twoDomain_openBoundary_decreasing_comparison_exterior
    (D := outerDomain) (E := largerDomain) (by decide) outerDomain_interiorMargin
    (R := outerReveal) (outerDomain_circuitBoundaryGeometry.isHomogeneousOpenReveal (by decide))
    1 le_rfl (A := clientA) (B := clientA) clientA_decreasing clientA_decreasing
    clientA_interior clientA_interior ∅ larger_marks_exterior_to_outer
    larger_cross_exterior_to_outer larger_empty_support_exterior_to_outer
    client_exterior_univ client_retained_conditioning_pos

end

end SquareIce.TorusLimit.DKKLMAuxiliary.CrossDomainClient
