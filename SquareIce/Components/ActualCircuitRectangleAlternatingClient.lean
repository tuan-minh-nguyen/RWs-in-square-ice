import SquareIce.Components.ActualCircuitRectangleAlternating
import SquareIce.TorusLimit.ChargedFrozenFibre

/-!
# A genuine length-four alternating rectangle family

The accepted period-four charged height has two further diagonal crossings,
obtained by shifting the accepted positive and negative paths down by four.
Together with the original paths they have start order `+,-,+,-` and charge
the literal full-plane crossing counter with at least four.
-/

namespace SquareIce.OrderedRectangleCrossings

open Components InfiniteVolume
open TorusLimit
open TorusLimit.ChargedFrozenFibre
open TorusLimit.DKKLMAuxiliary.WindingNonMeasurability

/-- A positive width-one diagonal four units below `chargedPlusPath`. -/
noncomputable def chargedPlusPathLower : List Lattice := [(1, -1), (2, -2)]

/-- A negative width-one diagonal four units below `chargedMinusPath`. -/
noncomputable def chargedMinusPathLower : List Lattice := [(1, -3), (2, -4)]

lemma chargedPlusPathLower_signed : SignedAgreementPath periodicHeight 1 chargedPlusPathLower := by
  norm_num [chargedPlusPathLower, SignedAgreementPath, AgreementDiagonal,
    periodicHeight, triangle, evenSpin, signPow, DiagonalAdjacent, EvenFace]

lemma chargedMinusPathLower_signed :
    SignedAgreementPath periodicHeight (-1) chargedMinusPathLower := by
  norm_num [chargedMinusPathLower, SignedAgreementPath, AgreementDiagonal,
    periodicHeight, triangle, evenSpin, signPow, DiagonalAdjacent, EvenFace]

lemma chargedPlusPathLower_crosses :
    CrossesFrom (SignedAgreementPath periodicHeight) 0 1 0 1 (1, -1) := by
  refine ⟨chargedPlusPathLower, (2, -2), by norm_num [chargedPlusPathLower],
    by norm_num [chargedPlusPathLower], ?_, ?_, ?_, chargedPlusPathLower_signed⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    norm_num [chargedPlusPathLower] at hv
    rcases hv with rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress,
        crossingOrder, crossingStart]

lemma chargedMinusPathLower_crosses :
    CrossesFrom (SignedAgreementPath periodicHeight) 0 1 0 (-1) (1, -3) := by
  refine ⟨chargedMinusPathLower, (2, -4), by norm_num [chargedMinusPathLower],
    by norm_num [chargedMinusPathLower], ?_, ?_, ?_, chargedMinusPathLower_signed⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    norm_num [chargedMinusPathLower] at hv
    rcases hv with rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress,
        crossingOrder, crossingStart]

/-- The four explicit diagonal arcs assemble through the arbitrary-length
constructor in the order positive, negative, positive, negative. -/
theorem chargedHeight_hasOrderedCrossings_four :
    HasOrderedCrossings periodicHeight 0 1 0 1 (2 * 2) := by
  let zPlus : Fin 2 → Lattice := ![ (1, 3), (1, -1) ]
  let zMinus : Fin 2 → Lattice := ![ (1, 1), (1, -3) ]
  apply hasOrderedCrossings_alternating (zPlus := zPlus) (zMinus := zMinus)
  · intro i
    fin_cases i
    · exact chargedPlusPath_crosses
    · exact chargedPlusPathLower_crosses
  · intro i
    fin_cases i
    · exact chargedMinusPath_crosses
    · exact chargedMinusPathLower_crosses
  · intro i
    fin_cases i <;> norm_num [zPlus, zMinus, crossingOrder]
  · intro j hj
    have hj0 : j = 0 := by omega
    subst j
    norm_num [zPlus, zMinus, crossingOrder]

/-- The literal charged full-plane environment has at least four crossings in
its east width-one rectangle at `t = 8`. -/
theorem chargedState_four_le_actualOrderedCrossingZ :
    4 ≤ actualOrderedCrossingZ (periodicLift chargedState.1) 0 8 0 := by
  have hm : HasOrderedCrossings
      (normalizedHeight (periodicLift chargedState.1)) 0 (crossingN 8) 0 1 (2 * 2) := by
    rw [normalizedHeight_chargedState]
    simpa [crossingN] using chargedHeight_hasOrderedCrossings_four
  have hfour := two_mul_le_actualOrderedCrossingZ hm
  norm_num at hfour
  exact hfour

end SquareIce.OrderedRectangleCrossings
