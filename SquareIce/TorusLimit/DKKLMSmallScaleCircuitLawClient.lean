import SquareIce.TorusLimit.DKKLMSmallScaleCircuitLaw
import SquareIce.TorusLimit.ProtectiveFiniteFibre

set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# Native period-32 consumer of the bounded-scale circuit law

The canonical radius-ten small-scale diamond fits inside the existing
radius-twelve positive contour.  The same actual both-zero state makes the
reveal positive, so all premises of the bounded-scale theorem are checked on a
nonempty native model.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open GeometricPartialCircuit SmallScaleWitnesses ProtectiveFiniteFibre
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior

private lemma sum_zmod_eq_sum_fin (n : ℕ) [NeZero n] (f : ZMod n → ℤ) :
    (∑ j, f j) = ∑ i : Fin n, f (ZMod.finEquiv n i) :=
  (Equiv.sum_comp (ZMod.finEquiv n).toEquiv f).symm

/-- The canonical radius-ten vertices lie in the actual inner Jordan region of
the radius-twelve positive contour. -/
theorem smallScaleCircuit_inside_outerDomain {z : Lattice}
    (hz : z ∈ smallScaleCircuit finiteSeed 4) : outerDomain.Inside z := by
  have hcoord : 1 ≤ z.1 ∧ z.1 ≤ (32 : ℤ) - 2 ∧
      1 ≤ z.2 ∧ z.2 ≤ (32 : ℤ) - 2 := by
    have hb := (List.forall_iff_forall_mem.mp
      (smallScaleCircuit_circuitInAnnulus finiteSeed (show 4 ≤ 4 by omega)) z hz).1
    rw [mem_centeredFaceBox] at hb
    norm_num [finiteSeed, smallScaleOuter] at hb ⊢
    omega
  change Pick.toReal (vertexRep 32 (vertexMod 32 z)) ∈
    boundedComplementInterior (agreementCircuitPolygon outerCircuit_flatOdd)
  rw [vertexRep_vertexMod_of_coords 32 (by omega) (by omega) (by omega) (by omega)]
  rw [mem_boundedComplementInterior_iff_winding _ (agreementCircuitPolygon_isSimple _)]
  rw [← outerPolygon_eq_circuit]
  norm_num [smallScaleCircuit, nearbyEvenCentre, nearbyOffset, smallScaleRadius,
    centredDiamond, diamond, diagSegment, diagPoint, finiteSeed, EvenFace,
    Int.even_iff] at hz
  rcases hz with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ |
    ⟨i, hi, rfl⟩ | rfl)
  all_goals try interval_cases i
  all_goals
    constructor
    · apply Pick.not_mem_boundary_of_crossZ_ne
      intro j
      unfold outerPolygon
      dsimp only
      fin_cases j <;> decide
    · rw [Pick.winding_toReal_eq, sum_zmod_eq_sum_fin]
      unfold outerPolygon
      dsimp only
      decide

/-- The canonical small circuit uses none of the positive outer reveal's
edges. -/
theorem smallScaleCircuit_edges_notMem_positiveOuterReveal {q : Vertex 32}
    (hq : q ∈ circuitSquareIndices (smallScaleCircuit finiteSeed 4)) :
    q ∉ (positiveCircuitReveal (by decide)
      outerDomain_circuitBoundaryGeometry.shape).edgeSupport := by
  intro hqO
  have hqO' : q ∈ circuitSquares outerCircuit := by
    simpa [positiveCircuitReveal] using hqO
  obtain ⟨u, v, hpI, hEI⟩ := mem_circuitSquareIndices.mp hq
  obtain ⟨a, b, hpO, hEO⟩ := hqO'
  have hu : u ∈ smallScaleCircuit finiteSeed 4 := hpI.elim
    (fun h => (mem_of_consecutivePair h).1) (fun h => (mem_of_consecutivePair h).2)
  have hv : v ∈ smallScaleCircuit finiteSeed 4 := hpI.elim
    (fun h => (mem_of_consecutivePair h).2) (fun h => (mem_of_consecutivePair h).1)
  have ha : a ∈ outerCircuit := hpO.elim (fun h => (mem_of_consecutivePair h).1)
    (fun h => (mem_of_consecutivePair h).2)
  have hb : b ∈ outerCircuit := hpO.elim (fun h => (mem_of_consecutivePair h).2)
    (fun h => (mem_of_consecutivePair h).1)
  have hne {z w : Lattice} (hz : z ∈ smallScaleCircuit finiteSeed 4)
      (hw : w ∈ outerCircuit) : vertexMod 32 z ≠ vertexMod 32 w := by
    intro hzw
    have hi := smallScaleCircuit_inside_outerDomain hz
    have hm := (outerDomain_circuitBoundaryGeometry.marked (vertexMod 32 w)).mpr
      ⟨w, hw, rfl⟩
    apply outerDomain.boundary_outside w hm
    rwa [← hzw]
  rcases hEI with hEI | hEI <;> rcases hEO with hEO | hEO
  · have hpq := hEI.symm.trans hEO
    exact hne hu ha (congrArg Prod.fst hpq)
  · have hpq := hEI.symm.trans hEO
    exact hne hu hb (congrArg Prod.fst hpq)
  · have hpq := hEI.symm.trans hEO
    exact hne hu hb (congrArg Prod.snd hpq)
  · have hpq := hEI.symm.trans hEO
    exact hne hu ha (congrArg Prod.snd hpq)

/-- The existing native both-zero state has positive mass in the exact E8
positive-contour reveal. -/
theorem positiveOuterReveal_zeroWinding_pos :
    0 < (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
      (includeZeroWinding ⁻¹' e8OpenBoundaryEvent outerDomain
        (positiveCircuitReveal (L := 32) (by decide)
          outerDomain_circuitBoundaryGeometry.shape).edgeSupport) := by
  let D := outerDomain
  let R := positiveCircuitReveal (L := 32) (by decide)
    outerDomain_circuitBoundaryGeometry.shape
  let a := finiteState
  let s := toSpinState (includeZeroWinding a)
  have hR : IsHomogeneousOpenReveal D R :=
    outerDomain_circuitBoundaryGeometry.isHomogeneousOpenReveal (by decide : Even 32)
  have hsR : s ∈ R.event := by
    have hm := finiteState_mem_positiveBoundary
    rw [positiveBoundaryPreimage_eq_circuitReveal (by decide)
      outerDomain_circuitBoundaryGeometry.shape] at hm
    exact hm
  have hw : stateWeight 1 (includeZeroWinding a) = 1 := by
    simp [stateWeight, includeZeroWinding, a, finiteState, squareIceAuxiliaryState,
      ofZeroWinding, auxiliaryWeight_one (evenAgreements_union_oddAgreements _) _]
  have haE8 : includeZeroWinding a ∈ (e8PMF 32 1 le_rfl).support := by
    rw [PMF.mem_support_iff, e8PMF_apply, hw]
    exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.coe_ne_top⟩
  have haP : includeZeroWinding a ∈ e8OpenBoundaryEvent D R.edgeSupport :=
    (hR.event_iff 1 le_rfl haE8).mpr hsR
  have hatom : 0 < zeroWindingPMF 32 1 le_rfl a :=
    lt_of_le_of_ne bot_le (Ne.symm ((PMF.mem_support_iff _ _).mp finiteState_mem_support))
  have hsingle : zeroWindingPMF 32 1 le_rfl a ≤
      (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
        (includeZeroWinding ⁻¹' e8OpenBoundaryEvent D R.edgeSupport) := by
    calc
      zeroWindingPMF 32 1 le_rfl a =
          (zeroWindingPMF 32 1 le_rfl).toOuterMeasure {a} :=
        (PMF.toOuterMeasure_apply_singleton _ _).symm
      _ ≤ _ := measure_mono (Set.singleton_subset_iff.mpr haP)
  exact hatom.trans_le hsingle

/-- Complete native consumer: the explicit positive bounded-scale constant
bounds the existential negative-circuit ratio on the period-32 positive
contour, with no probabilistic premise left. -/
theorem protectiveFiniteFibre_smallScaleCircuitConstant_le :
    let D := outerDomain
    let R := positiveCircuitReveal (L := 32) (by decide)
      outerDomain_circuitBoundaryGeometry.shape
    let E := negativeCircuitPreimage D finiteSeed 4 (smallScaleOuter 4)
    let P := e8OpenBoundaryEvent D R.edgeSupport
    smallScaleCircuitConstant 1 4 ≤
      (zeroWindingPMF 32 1 le_rfl).toMeasure.real ((includeZeroWinding ⁻¹' P) ∩ E) /
        (zeroWindingPMF 32 1 le_rfl).toMeasure.real (includeZeroWinding ⁻¹' P) := by
  dsimp only
  let R := positiveCircuitReveal (L := 32) (by decide)
    outerDomain_circuitBoundaryGeometry.shape
  have hR : IsHomogeneousOpenReveal outerDomain R :=
    outerDomain_circuitBoundaryGeometry.isHomogeneousOpenReveal (by decide : Even 32)
  have h : ∃ s ∈ R.event, s ∈ (spinPMF 32 1 le_rfl).support := by
    let s := toSpinState (includeZeroWinding finiteState)
    have hsR : s ∈ R.event := by
      have hm := finiteState_mem_positiveBoundary
      rw [positiveBoundaryPreimage_eq_circuitReveal (by decide)
        outerDomain_circuitBoundaryGeometry.shape] at hm
      exact hm
    have hw : stateWeight 1 (includeZeroWinding finiteState) = 1 := by
      simp [stateWeight, includeZeroWinding, finiteState, squareIceAuxiliaryState,
        ofZeroWinding, auxiliaryWeight_one (evenAgreements_union_oddAgreements _) _]
    have hs : s ∈ (spinPMF 32 1 le_rfl).support := by
      rw [PMF.mem_support_iff, spinPMF_apply_toSpinState 32 (by decide), hw]
      exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.coe_ne_top⟩
    exact ⟨s, hsR, hs⟩
  have hm := smallScaleCircuitConstant_le_zeroWinding_negativeCircuitConditionalProbability
    (L := 32) (D := outerDomain) (R := R) (seed := finiteSeed) (r := 4) (N := 4)
    (by decide) outerDomain_interiorMargin hR 1 le_rfl h (by omega) (by omega)
    (fun w hw => smallScaleCircuit_inside_outerDomain hw)
    (fun q hq => smallScaleCircuit_edges_notMem_positiveOuterReveal hq)
    positiveOuterReveal_zeroWinding_pos
  simpa only using hm

/-- The concrete constant is genuinely positive. -/
theorem protectiveFiniteFibre_smallScaleCircuitConstant_pos :
    0 < smallScaleCircuitConstant 1 4 := smallScaleCircuitConstant_pos 1 le_rfl 4

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower
