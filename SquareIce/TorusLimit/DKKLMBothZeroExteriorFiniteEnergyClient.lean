import SquareIce.TorusLimit.DKKLMBothZeroExteriorFiniteEnergy
import SquareIce.TorusLimit.ProtectiveFiniteFibre

set_option warningAsError true
set_option maxHeartbeats 4000000

/-!
# Both-zero changing-exterior client on the protective finite geometry

The existing period-32 positive contour and inner negative circuit discharge
all geometric and positivity premises of the transported estimate. This is a
concrete both-zero nonvacuity check, not a uniform (331) estimate.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open GeometricPartialCircuit SurroundingCircuitBridge ProtectiveFiniteFibre
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected

/-- The inner circuit uses no edge revealed by the positive outer contour. -/
theorem finite_inner_circuit_edges_notMem_positiveOuterReveal {q : Vertex 32}
    (hq : q ∈ circuitSquareIndices innerCircuit) :
    q ∉ (positiveCircuitReveal (by decide)
      outerDomain_circuitBoundaryGeometry.shape).edgeSupport := by
  intro hqO
  have hqO' : q ∈ circuitSquares outerCircuit := by
    simpa [positiveCircuitReveal] using hqO
  obtain ⟨u, v, hpI, hEI⟩ := mem_circuitSquareIndices.mp hq
  obtain ⟨a, b, hpO, hEO⟩ := hqO'
  have hu : u ∈ innerCircuit := hpI.elim (fun h => (mem_of_consecutivePair h).1)
    (fun h => (mem_of_consecutivePair h).2)
  have hv : v ∈ innerCircuit := hpI.elim (fun h => (mem_of_consecutivePair h).2)
    (fun h => (mem_of_consecutivePair h).1)
  have ha : a ∈ outerCircuit := hpO.elim (fun h => (mem_of_consecutivePair h).1)
    (fun h => (mem_of_consecutivePair h).2)
  have hb : b ∈ outerCircuit := hpO.elim (fun h => (mem_of_consecutivePair h).2)
    (fun h => (mem_of_consecutivePair h).1)
  have hne {z w : Lattice} (hz : z ∈ innerCircuit) (hw : w ∈ outerCircuit) :
      vertexMod 32 z ≠ vertexMod 32 w := by
    intro hzw
    have hz' := finiteSpin_of_mem_inner z hz
    have hw' := finiteSpin_of_mem_outer w hw
    rw [hzw, hw'] at hz'
    contradiction
  rcases hEI with hEI | hEI <;> rcases hEO with hEO | hEO
  · have hpq := hEI.symm.trans hEO
    exact hne hu ha (congrArg Prod.fst hpq)
  · have hpq := hEI.symm.trans hEO
    exact hne hu hb (congrArg Prod.fst hpq)
  · have hpq := hEI.symm.trans hEO
    exact hne hu hb (congrArg Prod.snd hpq)
  · have hpq := hEI.symm.trans hEO
    exact hne hu ha (congrArg Prod.snd hpq)

/-- Every premise of the both-zero transported estimate is discharged on the
existing protective period-32 geometry. -/
theorem protectiveFiniteFibre_negativeCircuit_conditional_probability_one_le :
    let D := outerDomain
    let γ := innerCircuit
    let R := positiveCircuitReveal (L := 32) (by decide)
      outerDomain_circuitBoundaryGeometry.shape
    let U := e8SignedEvent (negativeFullOpenCircuitEvent γ)
    let V := e8SignedEvent (negativeSpinEvent γ)
    let P := e8OpenBoundaryEvent D R.edgeSupport
    1 ≤ (zeroWindingPMF 32 1 le_rfl).toMeasure.real
        (includeZeroWinding ⁻¹' (P ∩ (U ∩ V))) /
      (zeroWindingPMF 32 1 le_rfl).toMeasure.real
        (includeZeroWinding ⁻¹' (P ∩ V)) := by
  dsimp only
  let a := finiteState
  let γ := innerCircuit
  let s := toSpinState (includeZeroWinding a)
  have hopenOuter : actualOpenObservationCircuit a true outerCircuit := by
    exact finiteState_mem_positiveBoundary
  have hopenInner : actualOpenObservationCircuit a false γ := by
    apply actualOpenObservationCircuit_of_signedAgreementCircuit_of_canonicalEdges
      (a := a) (s := false) (γ := γ) (by decide)
    · simpa only [observationSign] using finiteState_innerCircuit
    · rfl
  have hopenZ : OpenObservationCircuit
      (toSignedState s).1 (toSignedState s).2.2 false γ := hopenInner
  let R := positiveCircuitReveal (L := 32) (by decide) outerDomain_circuitBoundaryGeometry.shape
  have hR : IsHomogeneousOpenReveal outerDomain R :=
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
  have hs : s ∈ (spinPMF 32 1 le_rfl).support := by
    rw [PMF.mem_support_iff, spinPMF_apply_toSpinState 32 (by decide), hw]
    exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.coe_ne_top⟩
  have h : ∃ t ∈ R.event, t ∈ (spinPMF 32 1 le_rfl).support := ⟨s, hsR, hs⟩
  have hsf : s ∈ ((spinPMF 32 1 le_rfl).filter R.event h).support := by
    rw [support_filter_revealEvent 32 (by decide) 1 le_rfl R h]
    exact ⟨hsR, hs⟩
  let μ := normalizedProjectedTorusSignedPMF 32 (by decide) 1 le_rfl R h
  have hz : toSignedState s ∈ μ.support := by
    change toSignedState s ∈ (normalizedProjectedTorusSignedPMF
      32 (by decide) 1 le_rfl R h).support
    rw [← map_filter_reveal_eq_normalizedProjectedTorusSignedPMF
      32 (by decide) 1 le_rfl R h]
    exact (PMF.mem_support_map_iff toSignedState
      ((spinPMF 32 1 le_rfl).filter R.event h) (toSignedState s)).mpr ⟨s, hsf, rfl⟩
  have hz0 : μ (toSignedState s) ≠ 0 := (PMF.mem_support_iff _ _).mp hz
  have hatom : 0 < μ (toSignedState s) := lt_of_le_of_ne bot_le (Ne.symm hz0)
  have hsingle : μ (toSignedState s) ≤ μ.toOuterMeasure
      (exteriorOpenEvent (negativeCircuitExterior Set.univ γ) ∅) := by
    calc
      μ (toSignedState s) = μ.toOuterMeasure {toSignedState s} :=
        (PMF.toOuterMeasure_apply_singleton _ _).symm
      _ ≤ _ := measure_mono (Set.singleton_subset_iff.mpr (by
        refine ⟨⟨Set.mem_univ _, hopenZ.2.1⟩, ?_⟩
        simp))
  have houter : 0 < μ.toOuterMeasure
      (exteriorOpenEvent (negativeCircuitExterior Set.univ γ) ∅) :=
    hatom.trans_le hsingle
  have hQ : 0 < μ.toMeasure.real
      (exteriorOpenEvent (negativeCircuitExterior Set.univ γ) ∅) :=
    CircuitBoundReduction.pmf_measureReal_pos_of_toOuterMeasure_pos _ _ houter
  have hfree : ∀ q ∈ circuitSquareIndices γ, q ∉ R.edgeSupport := by
    intro q hq
    exact finite_inner_circuit_edges_notMem_positiveOuterReveal hq
  have hatomE8 : 0 < e8PMF 32 1 le_rfl (includeZeroWinding a) :=
    lt_of_le_of_ne bot_le (Ne.symm ((PMF.mem_support_iff _ _).mp haE8))
  have hsingleE8 : e8PMF 32 1 le_rfl (includeZeroWinding a) ≤
      (e8PMF 32 1 le_rfl).toOuterMeasure
        (e8OpenBoundaryEvent outerDomain R.edgeSupport ∩
          (e8SignedEvent (negativeSpinEvent γ) ∩ zeroWindingEvent 32)) := by
    calc
      e8PMF 32 1 le_rfl (includeZeroWinding a) =
          (e8PMF 32 1 le_rfl).toOuterMeasure {includeZeroWinding a} :=
        (PMF.toOuterMeasure_apply_singleton _ _).symm
      _ ≤ _ := measure_mono (Set.singleton_subset_iff.mpr (by
        refine ⟨?_, ?_, finiteState.1.1.2⟩
        · exact (hR.event_iff 1 le_rfl haE8).mpr hsR
        · exact hopenZ.2.1))
  have hWV : 0 < (e8PMF 32 1 le_rfl).toOuterMeasure
      (e8OpenBoundaryEvent outerDomain R.edgeSupport ∩
        (e8SignedEvent (negativeSpinEvent γ) ∩ zeroWindingEvent 32)) :=
    hatomE8.trans_le hsingleE8
  have hfinal := pow_card_le_zeroWinding_negativeCircuitConditionalProbability
    (L := 32) (D := outerDomain) (R := R) (γ := γ) (by decide)
    outerDomain_interiorMargin hR 1 le_rfl h hopenInner.1 innerCircuit_support
    hfree hQ hWV
  simpa using hfinal

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior
