import SquareIce.CellMoserConvex

open scoped BigOperators
open SquareIce.CellMoserConvex

#check @SquareIce.CellMoserConvex.shift
#check @SquareIce.CellMoserConvex.phi
#check @SquareIce.CellMoserConvex.phiDeriv
#check @SquareIce.CellMoserConvex.halfPowerIncrementSq
#check @SquareIce.CellMoserConvex.tangentPowDefect_nonneg
#check @SquareIce.CellMoserConvex.bregman_sub_halfPowerIncrementSq
#check @SquareIce.CellMoserConvex.qconv_of_nonneg
#check @SquareIce.CellMoserConvex.qconv_even
#check @SquareIce.CellMoserConvex.weightedBregmanSum_eq_generatorPairing
#check @SquareIce.CellMoserConvex.weightedHalfPowerSum_le_generatorPairing

#print axioms SquareIce.CellMoserConvex.tangentPowDefect_nonneg
#print axioms SquareIce.CellMoserConvex.bregman_sub_halfPowerIncrementSq
#print axioms SquareIce.CellMoserConvex.qconv_of_nonneg
#print axioms SquareIce.CellMoserConvex.qconv_even
#print axioms SquareIce.CellMoserConvex.weightedBregmanSum_eq_generatorPairing
#print axioms SquareIce.CellMoserConvex.weightedHalfPowerSum_le_generatorPairing

namespace SquareIce.CellMoserConvex.Audit

/-- The nontrivial symmetric two-vertex chain, used to certify that the
invariance hypotheses are satisfiable away from the zero generator. -/
def switchRate : Fin 2 → Fin 2 → ℝ := fun x y => if x = y then -1 else 1

lemma switchRate_row (x : Fin 2) : ∑ y, switchRate x y = 0 := by
  fin_cases x <;> norm_num [switchRate, Fin.sum_univ_two]

lemma switchRate_col (y : Fin 2) : ∑ x, (1 : ℝ) * switchRate x y = 0 := by
  fin_cases y <;> norm_num [switchRate, Fin.sum_univ_two]

lemma switchRate_offDiag_nonneg (x y : Fin 2) (hxy : x ≠ y) :
    0 ≤ switchRate x y := by
  simp [switchRate, hxy]

/-- Nonvacuity: the general energy estimate applies to the symmetric
nontrivial two-state generator, arbitrary data, and exponent `k=4`. -/
theorem twoState_qconv_energy (f : Fin 2 → ℝ) :
    weightedHalfPowerSum 2 1 (fun _ => (1 : ℝ)) (offDiag switchRate) f ≤
      -∑ x, (1 : ℝ) * phiDeriv 2 1 (f x) * generatorIncrement switchRate f x := by
  exact weightedHalfPowerSum_le_generatorPairing 2 zero_lt_one
    (fun _ => 1) switchRate (fun _ => zero_le_one) switchRate_offDiag_nonneg
    switchRate_row switchRate_col f

#print axioms twoState_qconv_energy

end SquareIce.CellMoserConvex.Audit
