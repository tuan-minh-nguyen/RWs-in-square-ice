import SquareIce.TorusLimit.DKKLMExteriorFiniteEnergy
import SquareIce.TorusLimit.NondegenerateSurroundingCircuitBridge

set_option warningAsError true

/-!
# A nondegenerate changing-exterior client

The supported period-32 negative state discharges the positivity premises of
the aggregated signed-opening estimate. At square ice the lower bound is one:
all compatible signed edges are already open on support. This is a nonvacuity
client, not a scale-uniform circuit theorem.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open GeometricPartialCircuit SurroundingCircuitBridge
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected

/-- The nondegenerate negative circuit has conditional probability one on its
negative-spin exterior, with every premise constructed from a supported atom. -/
theorem nondegenerate_negativeCircuit_conditional_probability_one_le :
    let a := nondegenerateNegativeState
    let γ := nondegenerateCircuit
    let R := EvenSpinReveal.empty 32
    let s := toSpinState (includeZeroWinding a)
    let hs : s ∈ (spinPMF 32 1 le_rfl).support := by
      have hw : stateWeight 1 (includeZeroWinding a) = 1 := by
        simp [stateWeight, includeZeroWinding, a, ofZeroWinding,
          auxiliaryWeight_one (evenAgreements_union_oddAgreements _) _,
          nondegenerateNegativeState]
      rw [PMF.mem_support_iff, spinPMF_apply_toSpinState 32 (by decide), hw]
      exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.coe_ne_top⟩
    let h : ∃ t ∈ R.event, t ∈ (spinPMF 32 1 le_rfl).support :=
      ⟨s, by simp [R], hs⟩
    let μ := normalizedProjectedTorusSignedPMF 32 (by decide) 1 le_rfl R h
    1 ≤ μ.toMeasure.real (negativeFullOpenCircuitEvent γ ∩
        exteriorOpenEvent (negativeCircuitExterior Set.univ γ) ∅) /
      μ.toMeasure.real (exteriorOpenEvent (negativeCircuitExterior Set.univ γ) ∅) := by
  dsimp only
  let a := nondegenerateNegativeState
  let γ := nondegenerateCircuit
  let s := toSpinState (includeZeroWinding a)
  have hopen : actualOpenObservationCircuit a false γ := by
    apply actualOpenObservationCircuit_of_signedAgreementCircuit_of_canonicalEdges
      (a := a) (s := false) (γ := γ) (by decide)
    · exact nondegenerateNegativeState_circuit
    · rfl
  have hopenZ : OpenObservationCircuit
      (toSignedState s).1 (toSignedState s).2.2 false γ := hopen
  have hw : stateWeight 1 (includeZeroWinding a) = 1 := by
    simp [stateWeight, includeZeroWinding, a, ofZeroWinding,
      auxiliaryWeight_one (evenAgreements_union_oddAgreements _) _,
      nondegenerateNegativeState]
  have hs : s ∈ (spinPMF 32 1 le_rfl).support := by
    rw [PMF.mem_support_iff, spinPMF_apply_toSpinState 32 (by decide), hw]
    exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.coe_ne_top⟩
  let R := EvenSpinReveal.empty 32
  have h : ∃ t ∈ R.event, t ∈ (spinPMF 32 1 le_rfl).support :=
    ⟨s, by simp [R], hs⟩
  have hsf : s ∈ ((spinPMF 32 1 le_rfl).filter R.event h).support := by
    rw [support_filter_revealEvent 32 (by decide) 1 le_rfl R h]
    exact ⟨by simp [R], hs⟩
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
    intro q _hq
    simp [R, EvenSpinReveal.empty]
  have hfinal := pow_card_le_normalizedProjected_negativeCircuitConditionalProbability
    (L := 32) (by decide) 1 le_rfl R h hopen.1 Set.univ hfree hQ
  simpa using hfinal

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior
