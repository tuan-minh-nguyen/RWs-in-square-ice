import SquareIce.Analysis.Comparison.ShortCellAveraging

/-! # Initial estimate for the finite-cell iteration -/

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set
open scoped BigOperators InnerProductSpace
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge RealPlanarRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem raw_first_le (Q : Rect) (g : Face Q → ℝ) {ν : ℝ} (hν : 0 < ν) :
    rawCellMatrix4 Q g ν hν 0 0 ≤ ν + 8 * ν⁻¹ * cellFaceMeanSq Q g := by
  let P := datum2Basis (finSumFinEquiv.symm 0)
  have h := cellCoarse_le_faceMeanSq Q g ν hν P
  have he : finSumFinEquiv.symm (0 : Fin (2 + 2)) = Sum.inl (0 : Fin 2) := rfl
  have hq : WithLp.snd P = 0 := by simp only [P, he, datum2Basis_inl, withLp_snd_pair]
  have hp : ‖WithLp.fst P‖ ^ 2 = 1 := by
    have hP : ‖P‖ = 1 := datum2Basis.norm_eq_one _
    rw [← show ‖P‖ ^ 2 = 1 by rw [hP, one_pow]]
    have hi : ‖P‖ ^ 2 = ‖WithLp.fst P‖ ^ 2 + ‖WithLp.snd P‖ ^ 2 :=
      norm_pair_sq (WithLp.fst P) (WithLp.snd P)
    simpa only [hq, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using hi.symm
  rw [hp, hq, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_one, mul_zero, add_zero] at h
  exact h

/-- We estimate the primal entry by testing with the constant field and
averaging the second moments over the faces. -/
theorem exists_planar_initial_mean_le (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) :
    ∃ C > (0 : ℝ), ∀ (k n : ℕ) {ν : ℝ} (hν : 1 ≤ ν),
      let Q := smallSquare (3 ^ k) (by positivity)
      let R : ℝ := 2 ^ n
      let g := RealRadiusCutoff.cellData (Iic (R - 2)) ⌈R⌉₊
        (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) Q 0
      (∫ ω, rawCellMatrix4 Q (g.toFun ω) ν (zero_lt_one.trans_le hν) 0 0 ∂law D) ≤
        ν + C * (1 + Real.log R) / ν := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_planarBand_and_cutoff_factorial_bounds D E hcross hS hf
  have hB₀ := zero_lt_one.trans_le hB
  have h₃ := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
  refine ⟨16 * A * B * (1 + Real.log 3), by positivity, ?_⟩
  intro k n ν hν Q R g
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hR₀ := zero_lt_one.trans_le hR
  have hM : R - 2 ≤ (⌈R⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil R]
  have hν₀ := zero_lt_one.trans_le hν
  let W := A * (B * (1 + Real.log (2 + R))) * 2
  have hI : (fun t : ℝ => t + 2) ⁻¹' Iic R ⊆ Iic ((⌈R⌉₊ : ℝ) + 1) := by
    rw [preimage_add_two_Iic]
    exact Iic_subset_Iic.mpr hM
  have hm (f : Face Q) : (∫ ω, g.toFun ω f ^ 2 ∂law D) ≤ W := by
    have hk (x : Lattice) :
        (∫ ω, cylinder (Iic R) (RealRadiusCutoff.candidates ⌈R⌉₊ x) x ω ^ 2 ∂D.π) ≤ W := by
      simpa [W, Nat.factorial, sq_abs] using (h 1 le_rfl).2 R hR ⌈R⌉₊ hM x
    simpa [g, RealRadiusCutoff.cellData, phaseField, preimage_add_two_Iic] using
      integral_phaseField_pow_le D (Iic R) ⌈R⌉₊ 2 hI hk (f.1.val, f.2.val)
  have havg : (∫ ω, cellFaceMeanSq Q (g.toFun ω) ∂law D) ≤ W := by
    unfold cellFaceMeanSq
    rw [integral_const_mul, integral_finsetSum _ (fun f _ =>
      g.integrable_comp (fun u => u f ^ 2))]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => hm f)
      (inv_nonneg.mpr (area_pos Q).le)).trans_eq ?_
    have hc : (Fintype.card (Face Q) : ℝ) = area Q := by simp [Face, area, Fintype.card_prod]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, ← mul_assoc,
      inv_mul_cancel₀ (area_ne_zero Q), one_mul]
  have hl : 1 + Real.log (2 + R) ≤ (1 + Real.log 3) * (1 + Real.log R) := by
    have he := Real.log_le_log (by positivity : 0 < 2 + R) (show 2 + R ≤ 3 * R by linarith)
    rw [Real.log_mul (by norm_num) hR₀.ne'] at he
    linarith only [he, mul_nonneg h₃.le (Real.log_nonneg hR)]
  have hi : Integrable (fun ω => cellFaceMeanSq Q (g.toFun ω)) (law D) :=
    g.integrable_comp (cellFaceMeanSq Q)
  refine (integral_mono (g.integrable_comp (fun u => rawCellMatrix4 Q u ν hν₀ 0 0))
    ((integrable_const ν).add (hi.const_mul (8 * ν⁻¹))) (fun ω => raw_first_le Q (g.toFun ω) hν₀)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const ν) (hi.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul]
  apply add_le_add_right
  refine (mul_le_mul_of_nonneg_left havg (by positivity : 0 ≤ 8 * ν⁻¹)).trans ?_
  dsimp only [W]
  convert mul_le_mul_of_nonneg_left hl (show 0 ≤ 16 * A * B / ν by positivity) using 1 <;> ring

end
end SquareIce.FiniteCell.ShortInterval
