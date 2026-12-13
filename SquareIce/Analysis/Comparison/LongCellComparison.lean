import SquareIce.Analysis.Comparison.ShortCellEnergy
import SquareIce.Analysis.Comparison.WideInterval
import SquareIce.Components.Radius.RealRadiusCutoffMean
import SquareIce.TorusLimit.BalancedPlaneE1

/-! # The mean matrix in the long radius comparison -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator
open MeasureTheory Set
open SquareIce.CellGrid.Rect SquareIce.InfiniteVolume PhaseAugmented
open SquareIce.TorusLimit
open SquareIce.ComponentBandBridge.RealRadiusCutoff

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem abs_scalar_block_sub_le {a x y δ : ℝ}
    (ha : 1 ≤ a) (ha₂ : a ≤ 2) (hy : 0 < y) (hprod : 1 ≤ x * y)
    (hδ : 0 ≤ δ) (hxu : x ≤ a + δ) (hyu : y ≤ a⁻¹ + δ) :
    |x - a| ≤ 4 * δ ∧ |y - a⁻¹| ≤ 4 * δ := by
  have ha₀ : 0 < a := by linarith
  have hai : 0 < a⁻¹ := inv_pos.mpr ha₀
  have hxi : y⁻¹ ≤ x := by
    rw [← one_div]
    exact (div_le_iff₀ hy).2 hprod
  have hx : 0 < x := (inv_pos.mpr hy).trans_le hxi
  have hyi : x⁻¹ ≤ y := by
    rw [← one_div]
    exact (div_le_iff₀ hx).2 (by simpa only [mul_comm y x] using hprod)
  have hxl := ((inv_le_inv₀ (show 0 < a⁻¹ + δ by linarith) hy).2 hyu).trans hxi
  have hyl := ((inv_le_inv₀ (show 0 < a + δ by linarith) hx).2 hxu).trans hyi
  have hl₁ := WideInterval.inv_sub_inv_add_lower (a⁻¹) δ hai hδ
  have hl₂ := WideInterval.inv_sub_inv_add_lower a δ ha₀ hδ
  rw [inv_inv, div_eq_mul_inv, ← inv_pow, inv_inv] at hl₁
  have h₁ : δ * a ^ 2 ≤ 4 * δ := by
    calc
      _ ≤ δ * (2 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ha₀.le ha₂ 2) hδ
      _ = _ := by ring
  have h₂ : δ / a ^ 2 ≤ δ := div_le_self hδ (one_le_pow₀ ha)
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith only
    [hl₁, hl₂, h₁, h₂, hxl, hyl, hxu, hyu, hδ]

/-- At a planar cutoff, the two pure data suffice for the operator-norm
conclusion. The comparison uses the primal and flux diagonal entries of the
same normalized matrix, with the scalar blocks supplied by square symmetry. -/
theorem norm_planar_mean_sub_long_reference_le
    (plane : E1.BalancedPlaneLimit) (L : ℝ) (K : ℕ) (hK : L - 2 ≤ (K : ℝ) + 1)
    {N : ℕ} (hN : 0 < N) {ν s t δ : ℝ}
    (hν : 0 < ν) (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ 1) (hδ : 0 ≤ δ) :
    let U := smallSquare N hN
    let g := cellData (Iic (L - 2)) K (Iic_subset_Iic.mpr hK) U 0
    let B : Mat := fun i j => ∫ ω, normalizedCellMatrix4 U (g.toFun ω) ν hν
      (Real.sqrt s)⁻¹ i j ∂law plane.model
    B 0 0 ≤ 1 + t + δ → B 2 2 ≤ (1 + t)⁻¹ + δ →
    ‖B - Matrix.diagonal ![1 + t, 1 + t, (1 + t)⁻¹, (1 + t)⁻¹]‖ ≤ 4 * δ := by
  intro U g B h₀ h₂
  obtain ⟨a, b, hb, hab, _, hmean⟩ :=
    cellData_raw_mean_scalar plane.measurePreserving_reflect plane.measurePreserving_transpose
      plane.measurePreserving_reverse (L - 2) K hK hN hν
  have hd := normalizedCellMatrix4_mean_eq_of_raw (μ := law plane.model) g
    (t := (Real.sqrt s)⁻¹) hν hmean
  rw [inv_inv, Real.sq_sqrt hs.le, inv_pow, Real.sq_sqrt hs.le] at hd
  change B = _ at hd
  have hprod : 1 ≤ (s⁻¹ * a) * (s * b) := by
    rwa [show (s⁻¹ * a) * (s * b) = s⁻¹ * s * (a * b) by ring,
      inv_mul_cancel₀ hs.ne', one_mul]
  rw [hd] at h₀ h₂ ⊢
  have hu₀ : s⁻¹ * a ≤ 1 + t + δ := h₀
  have hu₂ : s * b ≤ (1 + t)⁻¹ + δ := h₂
  have ⟨hpx, hqy⟩ := abs_scalar_block_sub_le (a := 1 + t)
    (by linarith) (by linarith) (mul_pos hs hb) hprod hδ hu₀ hu₂
  rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) hδ)).2
  intro i
  fin_cases i <;> first | exact hpx | exact hqy

/-- The long-interval error at the two pure data controls the expected
normalized matrix with the same dependence on the defect, interval length
and symmetric coefficient. -/
theorem planar_long_comparison_of_two_upper_bounds
    (plane : E1.BalancedPlaneLimit) (L : ℝ) (K : ℕ) (hK : L - 2 ≤ (K : ℝ) + 1)
    {N : ℕ} (hN : 0 < N) {ν s d h V C : ℝ}
    (hν : 1 ≤ ν) (hs : 1 ≤ s) (hd : 0 ≤ d) (hC : 0 < C)
    (hs₀ : (2 * C) ^ 4 ≤ s) (hh : h ≤ 2 * s ^ (7 / 4 : ℝ))
    (hV : 0 ≤ V) (hVhi : V ≤ C * h) :
    let hν₀ : 0 < ν := zero_lt_one.trans_le hν
    let U := smallSquare N hN
    let g := cellData (Iic (L - 2)) K (Iic_subset_Iic.mpr hK) U 0
    let B : Mat := fun i j => ∫ ω, normalizedCellMatrix4 U (g.toFun ω) ν hν₀
      (Real.sqrt s)⁻¹ i j ∂law plane.model
    let t := V / s ^ 2
    let δ := d + h ^ 2 / s ^ 4 + Real.log s / (ν * s)
    B 0 0 ≤ 1 + t + C * δ → B 2 2 ≤ (1 + t)⁻¹ + C * δ →
    ‖B - Matrix.diagonal ![1 + t, 1 + t, (1 + t)⁻¹, (1 + t)⁻¹]‖ ≤ (4 * C) * δ := by
  intro hν₀ U g B t δ h₀ h₂
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hsmall : 2 * C ≤ s ^ (1 / 4 : ℝ) := by
    calc
      _ = ((2 * C) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hs₀ (by norm_num)
  have hVs : V ≤ s ^ 2 := by
    calc
      _ ≤ C * h := hVhi
      _ ≤ C * (2 * s ^ (7 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hh hC.le
      _ = (2 * C) * s ^ (7 / 4 : ℝ) := by ring
      _ ≤ s ^ (1 / 4 : ℝ) * s ^ (7 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hs_pos, show (1 / 4 : ℝ) + 7 / 4 = 2 by norm_num, Real.rpow_two]
  have ht₀ : 0 ≤ t := div_nonneg hV (sq_nonneg _)
  have ht₁ : t ≤ 1 := (div_le_one (by positivity)).2 hVs
  have hδ : 0 ≤ C * δ := by
    dsimp only [δ]
    exact mul_nonneg hC.le (add_nonneg
      (add_nonneg hd (div_nonneg (sq_nonneg _) (by positivity)))
      (div_nonneg (Real.log_nonneg hs) (by positivity)))
  have hcmp := norm_planar_mean_sub_long_reference_le plane L K hK hN hν₀ hs_pos ht₀ ht₁ hδ h₀ h₂
  simpa only [mul_assoc] using hcmp

/-- For two translates of the same cell with opposite relative phases,
the sum of the two phase-conditioned mean matrices is twice the mean
matrix at the origin. -/
theorem planar_normalized_phase_means_add {D : StationaryModel}
    (L : ℝ) (K : ℕ) (hK : L - 2 ≤ (K : ℝ) + 1)
    {N : ℕ} (hN : 0 < N) {ν s : ℝ} (hν : 0 < ν)
    (z z' : Lattice) (hz : phaseIncrement (z' - z) = 1) (σ : Phase) :
    let U := smallSquare N hN
    let g (x : Lattice) := cellData (Iic (L - 2)) K (Iic_subset_Iic.mpr hK) U x
    let B (x : Lattice) (ω : Ω) :=
      normalizedCellMatrix4 U ((g x).toFun ω) ν hν (Real.sqrt s)⁻¹
    let M (x : Lattice) (τ : Phase) : Mat := fun i j => ∫ ω, B x (ω, τ) i j ∂D.π
    M z σ + M z' σ = (2 : ℝ) • (fun i j => ∫ ω, B 0 ω i j ∂law D) := by
  intro U g B M
  have hfield (x : Lattice) (ω : Environment) (τ : Phase) :
      (g x).toFun (ω, τ) = (g 0).toFun (translate x ω, phaseIncrement x + τ) := by
    funext a
    change phaseValue (Iic (L - 2)) K τ
        (x + ((a.1.val : ℤ), (a.2.val : ℤ))) ω =
      phaseValue (Iic (L - 2)) K (phaseIncrement x + τ)
        (0 + ((a.1.val : ℤ), (a.2.val : ℤ))) (translate x ω)
    rw [zero_add, add_comm (phaseIncrement x), phaseValue_translate, add_comm x]
  have hphase (x : Lattice) (τ : Phase) (i j : Fin 4) :
      M x τ i j = M 0 (phaseIncrement x + τ) i j := by
    have h (ω : Environment) : B x (ω, τ) =
        B 0 (translate x ω, phaseIncrement x + τ) := by
      dsimp only [B]
      rw [hfield]
    simp_rw [M, h]
    exact MeasurePreserving.integral_comp' (f := translateEquiv x) (D.stationary x)
      (fun ω : Environment => B 0 (ω, phaseIncrement x + τ) i j)
  have hz' : phaseIncrement z' = 1 + phaseIncrement z := by
    rw [← hz, ← phaseIncrement_add, sub_add_cancel]
  ext i j
  have hi : Integrable (fun ω => B 0 ω i j) (law D) :=
    (g 0).integrable_comp (fun u => normalizedCellMatrix4 U u ν hν (Real.sqrt s)⁻¹ i j)
  change M z σ i j + M z' σ i j = 2 * ∫ ω, B 0 ω i j ∂law D
  rw [hphase z, hphase z', hz', add_assoc, integral_prod_symm _ hi]
  let f (τ : Phase) := M 0 τ i j
  change f (phaseIncrement z + σ) + f (1 + (phaseIncrement z + σ)) =
    2 * ∫ τ, f τ ∂phaseLaw
  generalize phaseIncrement z + σ = τ
  rw [phaseLaw, PMF.integral_eq_sum,
    show (Finset.univ : Finset Phase) = {0, 1} by decide]
  have h₂ : (1 : Phase) + 1 = 0 := by decide
  rcases ComponentBandBridge.phase_anchor_eq_zero_or_one τ with h | h <;> subst τ
  · simp [PMF.uniformOfFintype_apply, Finset.sum_insert]
    ring
  · simp [PMF.uniformOfFintype_apply, Finset.sum_insert, h₂, add_comm]
    ring

end
end SquareIce.FiniteCell.ShortInterval
