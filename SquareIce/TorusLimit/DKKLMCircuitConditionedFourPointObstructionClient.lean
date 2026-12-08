import SquareIce.TorusLimit.DKKLMCircuitConditionedFourPointObstruction

set_option warningAsError true

/-!
# Actual-carrier client for the circuit-conditioned four-point obstruction -/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.CircuitConditionedFourPointObstruction

open InfiniteVolume DKKLMPolarExplored ProjectedSignedLaw OddSpinCompletion
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.DKKLMAuxiliary.Lemma18_5Transport
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit

noncomputable section

/-- The two source states are genuinely distinct, already at spin `(2,2)`. -/
theorem circuitFirstState_ne_circuitSecondState :
    circuitFirstState ≠ circuitSecondState := by
  intro h
  have hs := congrArg (fun a : ZeroWindingState 4 => (signedObservation a).1.1 (2, 2)) h
  rw [circuitFirst_spin22, circuitSecond_spin22] at hs
  contradiction

/-- A concrete nonvacuous client on the actual period-four both-zero carrier.
It supplies a positive conditioning denominator and two distinct states in
that same conditioning event. Their observed atoms have positive product,
while both lattice operations have zero projected mass. -/
theorem actualCarrier_circuitConditionedFourPointCounterexample :
    0 < (zeroWindingPMF 4 1 le_rfl).toOuterMeasure
        (positiveBoundaryPreimage sharedPositiveCircuit) ∧
      ∃ a b : ZeroWindingState 4, a ≠ b ∧
        a ∈ positiveBoundaryPreimage sharedPositiveCircuit ∧
        b ∈ positiveBoundaryPreimage sharedPositiveCircuit ∧
        0 < pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl) (signedObservation a) *
          pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl) (signedObservation b) ∧
        pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl)
          (signedObservation a ⊓ signedObservation b) = 0 ∧
        pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl)
          (signedObservation a ⊔ signedObservation b) = 0 := by
  refine ⟨zeroWindingPMF_sharedPositiveCircuit_pos,
    circuitFirstState, circuitSecondState, circuitFirstState_ne_circuitSecondState,
    circuitFirst_mem_positiveBoundaryPreimage, circuitSecond_mem_positiveBoundaryPreimage,
    mul_pos circuitFirst_projected_weight_pos circuitSecond_projected_weight_pos,
    circuitFirst_inf_circuitSecond_projected_weight_zero,
    circuitFirst_sup_circuitSecond_projected_weight_zero⟩

/-- The two exact source-atom weights at square ice are `1/1980`; projected
atoms can be larger because their observation fibres are summed. -/
theorem circuitFirstState_pmfRealWeight_eq :
    pmfRealWeight (zeroWindingPMF 4 1 le_rfl) circuitFirstState = 1 / 1980 := by
  norm_num [pmfRealWeight, zeroWindingPMF_one_apply, circuitFirstState,
    TorusLimit.NativeFourTorusFlatSectorFloor.card_zeroWinding_four]

theorem circuitSecondState_pmfRealWeight_eq :
    pmfRealWeight (zeroWindingPMF 4 1 le_rfl) circuitSecondState = 1 / 1980 := by
  norm_num [pmfRealWeight, zeroWindingPMF_one_apply, circuitSecondState,
    TorusLimit.NativeFourTorusFlatSectorFloor.card_zeroWinding_four]

end

end SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.CircuitConditionedFourPointObstruction
