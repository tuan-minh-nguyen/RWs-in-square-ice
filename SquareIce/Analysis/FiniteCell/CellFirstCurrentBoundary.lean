import SquareIce.Analysis.FiniteCell.CellCenteredStreamEnergy

/-! # Boundary error of the first constant-vector stream current -/

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators ENNReal

namespace SquareIce.CellGrid.Rect

noncomputable section

private theorem sum_boundary_coordWeight (N : ℕ) (hN : 0 < N) :
    (∑ i : Fin (N + 1), coordWeight N i * (if i.val = 0 ∨ i.val = N then (1 : ℝ) else 0)) = 1 := by
  classical
  have h (i : Fin (N + 1)) :
      coordWeight N i * (if i.val = 0 ∨ i.val = N then (1 : ℝ) else 0) =
        (if i = 0 then (1 / 2 : ℝ) else 0) + (if i = Fin.last N then (1 / 2 : ℝ) else 0) := by
    have h₀ : i.val = 0 ↔ i = 0 := by
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have h₁ : i.val = N ↔ i = Fin.last N := by
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    rcases eq_or_ne i 0 with rfl | hi₀
    · have hz : (0 : Fin (N + 1)) ≠ Fin.last N := by
        intro h
        have := Fin.val_eq_of_eq h
        simp only [Fin.val_zero, Fin.val_last] at this
        omega
      simp [coordWeight, hz]
    rcases eq_or_ne i (Fin.last N) with rfl | hi₁
    · simp [coordWeight, hi₀]
    · simp [coordWeight, h₀, h₁, hi₀, hi₁]
  simp_rw [h, Finset.sum_add_distrib]
  norm_num

private theorem integral_sub_sq_le_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {H : ℝ}
    (hfH : (∫ ω, f ω ^ 2 ∂μ) ≤ H) (hgH : (∫ ω, g ω ^ 2 ∂μ) ≤ H) :
    (∫ ω, (f ω - g ω) ^ 2 ∂μ) ≤ 4 * H := by
  calc
    _ ≤ ∫ ω, 2 * (f ω ^ 2 + g ω ^ 2) ∂μ :=
      integral_mono (hf.sub hg).integrable_sq ((hf.integrable_sq.add hg.integrable_sq).const_mul 2)
        (fun ω => by
          change (f ω - g ω) ^ 2 ≤ 2 * (f ω ^ 2 + g ω ^ 2)
          nlinarith only [sq_nonneg (f ω + g ω)])
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hf.integrable_sq hg.integrable_sq]
      linarith

/-- For the pure first-direction current, restricting the full-lattice
current and forming it on the cell differ only on the two vertical
boundaries. The estimate uses the actual half weights of these edges. -/
theorem integral_norm_sq_firstCurrent_boundary_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (U : Rect) (g : Ω → ℤ × ℤ → ℝ) {H : ℝ}
    (hg : ∀ z, MemLp (fun ω => g ω z) 2 μ) (hH : ∀ z, (∫ ω, g ω z ^ 2 ∂μ) ≤ H) :
    let P := constantField U ![1, 0]
    let F (ω : Ω) : EdgeField U := fun e => match e with
      | Sum.inl _ => 0
      | Sum.inr e => g ω (e.1.val, e.2.val) + g ω ((e.1.val : ℤ) - 1, e.2.val)
    (∫ ω, ‖streamOperator U (fun z => g ω (z.1.val, z.2.val)) P - F ω‖ ^ 2 ∂μ) ≤
      4 * H / (U.m : ℝ) := by
  intro P F
  let d (ω : Ω) := streamOperator U (fun z => g ω (z.1.val, z.2.val)) P - F ω
  have hh (ω : Ω) (e : HEdge U) : d ω (Sum.inl e) = 0 := by
    change streamOperator U _ P (Sum.inl e) - 0 = 0
    rw [(streamOperator_constantFirst_apply U (g ω)).1 e, sub_zero]
  have hv (ω : Ω) (e : VEdge U) : d ω (Sum.inr e) =
      if e.1.val = 0 then g ω (0, e.2.val) - g ω (-1, e.2.val)
      else if e.1.val = U.m then g ω ((U.m : ℤ) - 1, e.2.val) - g ω (U.m, e.2.val)
      else 0 := by
    change streamOperator U _ P (Sum.inr e) -
      (g ω (e.1.val, e.2.val) + g ω ((e.1.val : ℤ) - 1, e.2.val)) = _
    rw [(streamOperator_constantFirst_apply U (g ω)).2 e]
    by_cases h₀ : e.1.val = 0
    · rw [if_pos h₀, if_pos h₀, h₀]
      push_cast
      ring
    by_cases he : e.1.val = U.m
    · rw [if_neg h₀, if_neg h₀, if_pos he, if_pos he, he]
      ring
    simp [h₀, he]
  have hi (e : Edge U) : Integrable (fun ω => d ω e ^ 2) μ := by
    cases e with
    | inl e =>
      simp only [hh, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact integrable_zero _ _ _
    | inr e =>
      simp_rw [hv]
      by_cases h₀ : e.1.val = 0
      · simpa only [if_pos h₀, Pi.sub_apply] using
          ((hg (0, e.2.val)).sub (hg (-1, e.2.val))).integrable_sq
      by_cases he : e.1.val = U.m
      · simpa only [if_neg h₀, if_pos he, Pi.sub_apply] using
          ((hg ((U.m : ℤ) - 1, e.2.val)).sub (hg (U.m, e.2.val))).integrable_sq
      simp only [if_neg h₀, if_neg he, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact integrable_zero _ _ _
  have hvle (e : VEdge U) :
      (∫ ω, d ω (Sum.inr e) ^ 2 ∂μ) ≤
        if e.1.val = 0 ∨ e.1.val = U.m then 4 * H else 0 := by
    simp_rw [hv]
    by_cases h₀ : e.1.val = 0
    · simp only [h₀, true_or, ite_true]
      exact integral_sub_sq_le_four (hg _) (hg _) (hH _) (hH _)
    by_cases he : e.1.val = U.m
    · simp only [he, or_true, ite_true]
      have h := integral_sub_sq_le_four (hg ((U.m : ℤ) - 1, e.2.val)) (hg (U.m, e.2.val))
        (hH _) (hH _)
      simpa [U.hm.ne'] using h
    simp [h₀, he]
  have eq (ω : Ω) :
      ‖d ω‖ ^ 2 = (area U)⁻¹ * ∑ e : Edge U, edgeWeight U e * d ω e ^ 2 := by
    rw [norm_sq_eq_unnormalizedEnergy, unnormalizedEnergy]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    ring
  change (∫ ω, ‖d ω‖ ^ 2 ∂μ) ≤ _
  simp_rw [eq]
  rw [integral_const_mul, integral_finsetSum Finset.univ
    (f := fun e ω => edgeWeight U e * d ω e ^ 2) (fun e _ => (hi e).const_mul _)]
  simp_rw [integral_const_mul]
  rw [Fintype.sum_sum_type]
  simp only [hh, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero, mul_zero, Finset.sum_const_zero,
    zero_add]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (hvle e) (edgeWeight_pos U _).le) (inv_nonneg.mpr (area_pos U).le))
  have hvsum :
      (∑ e : VEdge U, edgeWeight U (Sum.inr e) *
        (if e.1.val = 0 ∨ e.1.val = U.m then 4 * H else 0)) = (U.n : ℝ) * (4 * H) := by
    change (∑ e : Fin (U.m + 1) × Fin U.n, coordWeight U.m e.1 *
      (if e.1.val = 0 ∨ e.1.val = U.m then 4 * H else 0)) = _
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i : Fin (U.m + 1), ((U.n : ℝ) * (4 * H)) * (coordWeight U.m i *
          (if i.val = 0 ∨ i.val = U.m then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        change (∑ _j : Fin U.n, coordWeight U.m i *
          (if i.val = 0 ∨ i.val = U.m then 4 * H else 0)) = _
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        split <;> ring
      _ = _ := by rw [← Finset.mul_sum, sum_boundary_coordWeight U.m U.hm, mul_one]
  have hn : (U.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr U.hn.ne'
  rw [hvsum, area]
  field_simp [hn]
  exact le_rfl

end
end SquareIce.CellGrid.Rect
