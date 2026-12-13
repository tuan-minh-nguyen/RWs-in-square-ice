/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.FiniteCell.GridComplexCellBound
import SquareIce.Analysis.Comparison.LongCellComparison

/-!
# Proposition 6.9, Step 3

The cutoff stream on each square has finite range. We write its expectation
as a finite sum to prove holomorphicity. We apply Lemma 6.10 and the
two-constants estimate on a Joukowski ellipse to each normalized diagonal
entry. By square symmetry the expected matrix is diagonal at each real rate.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Matrix Matrix.Norms.L2Operator
open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell.Grid
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.TorusLimit
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.Analysis.ComplexCellContinuation
open SquareIce.Analysis.GridComplexCellContinuation
open SquareIce.Analysis.JoukowskiTwoConstants

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem differentiableOn_finite_mean {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    (G : FiniteRangeMap α β) (f : β → ℂ → ℂ)
    (hf : ∀ b, DifferentiableOn ℂ (f b) rightHalfPlane) :
    DifferentiableOn ℂ (fun z => ∫ ω, f (G.toFun ω) z ∂μ) rightHalfPlane := by
  classical
  let I := G.finite_range.toFinset
  let S (b : β) := G.toFun ⁻¹' {b}
  have hS (b : β) : MeasurableSet (S b) := G.measurable_toFun (measurableSet_singleton b)
  have he (z : ℂ) : (∫ ω, f (G.toFun ω) z ∂μ) =
      ∑ b ∈ I, (μ.real (S b) : ℂ) * f b z := by
    let F (b : β) := (S b).indicator (fun _ => f b z)
    have h (ω : α) : f (G.toFun ω) z = ∑ b ∈ I, F b ω := by
      rw [Finset.sum_eq_single (G.toFun ω)]
      · simp [F, S]
      · intro b _ hb
        simp [F, S, Ne.symm hb]
      · intro hn
        exact (hn (G.finite_range.mem_toFinset.mpr ⟨ω, rfl⟩)).elim
    simp_rw [h]
    rw [integral_finsetSum _ (fun b _ => (integrable_const _).indicator (hS b))]
    apply Finset.sum_congr rfl
    intro b _
    rw [show F b = (S b).indicator (fun _ => f b z) from rfl,
      integral_indicator_const _ (hS b), Complex.real_smul]
  simp_rw [he]
  exact DifferentiableOn.fun_sum (fun b _ => (differentiableOn_const _).mul (hf b))

private theorem compact_joukowskiLayer (c L Q : ℝ) : IsCompact (joukowskiLayer c L Q) := by
  have hr : IsCompact (radialLayer Q) := by
    apply (isCompact_closedBall (0 : ℂ) Q).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro w hw
      simpa only [Metric.mem_closedBall, dist_zero_right] using hw.2
  have hi : ContinuousOn (fun w : ℂ => w⁻¹) (radialLayer Q) := by
    apply continuousOn_id.inv₀
    intro w hw h
    have h₁ : 1 ≤ ‖w‖ := hw.1
    norm_num [show w = 0 from h] at h₁
  exact hr.image_of_continuousOn
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.add hi)))

/-- A scalar estimate uniform in the rectangle, the law of the stream and
the datum. Only the mean at the reference point enters the bound on the
outer ellipse. -/
theorem exists_mean_datum_original_rate_bound {ν₀ : ℝ} (hν₀ : 2 ≤ ν₀) :
    ∃ θ K : ℝ, 0 < θ ∧ 1 ≤ K ∧
      ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
        (U : Rect) (G : FiniteRangeMap α (U.Face → ℝ)) (P : Datum2) {ε : ℝ},
        ε ≤ 1 →
        let b (ν : ℝ) (hν : 0 < ν) := ∫ ω, inner ℝ P
          (coarseOperator ν hν (U.streamOperator (G.toFun ω)) (datumConstant U)
            U.potZero U.solZero P) ∂μ
        (∀ ν ∈ Icc ν₀ (ν₀ + 1), ∀ hν : 0 < ν, ‖b ν hν - 1‖ ≤ ε) →
        ‖b 1 one_pos - 1‖ ≤ K * ε ^ θ := by
  let c := ν₀ + 1 / 2
  let L : ℝ := 1 / 4
  let Q := (c - 1) / L
  let q := joukowskiRadius Q
  let α := Real.log q / Real.log Q
  have hν : 0 < ν₀ := by linarith
  have hL : 0 < L := by norm_num [L]
  have hx : 1 < c - 2 * L := by dsimp [c, L]; linarith
  have ht : 2 < Q := (lt_div_iff₀ hL).mpr (by linarith)
  have hq : 1 < q := one_lt_joukowskiRadius ht
  have hQ : q < Q := by
    have hspec : q + q⁻¹ = Q := joukowskiRadius_spec ht
    linarith [inv_pos.mpr (zero_lt_one.trans hq)]
  have hθ : 0 < 1 - α := slitWeight_pos hq hQ
  have hα : 0 ≤ α := (div_pos (Real.log_pos hq) (Real.log_pos (hq.trans hQ))).le
  have hmargin : 0 < c - L * (Q + 1) := by dsimp [Q, L]; linarith
  have hsub := closure_joukowskiLayer_subset_rightHalfPlane hL.le hmargin
  obtain ⟨M, hM, hb⟩ := gridCoarseContinuation_uniform_bound hν
    (compact_joukowskiLayer c L Q) (subset_closure.trans hsub)
  refine ⟨1 - α, (2 * M + 1) ^ α, hθ, Real.one_le_rpow (by linarith) hα, ?_⟩
  intro Ω _ μ _ U G P ε hε b hreal
  let F (z : ℂ) := ∫ ω, gridDatumForm U (G.toFun ω) P z ∂μ
  have hF : DifferentiableOn ℂ F rightHalfPlane :=
    differentiableOn_finite_mean μ G (fun g => gridDatumForm U g P)
      (fun g => gridDatumForm_differentiableOn U g P)
  have he (ν : ℝ) (hp : 0 < ν) : F ν = (b ν hp : ℂ) := by
    unfold F
    simp_rw [gridDatumForm_ofReal U _ P ν hp]
    exact integral_ofReal
  have hle : b ν₀ hν ≤ 2 := by
    have h := hreal ν₀ ⟨le_rfl, by linarith⟩ hν
    rw [Real.norm_eq_abs] at h
    linarith [(le_abs_self (b ν₀ hν - 1))]
  have hbound (z : ℂ) (hz : z ∈ joukowskiLayer c L Q) : ‖F z - 1‖ ≤ 2 * M + 1 := by
    let f (g : U.Face → ℝ) := inner ℝ P
      (coarseOperator ν₀ hν (U.streamOperator g) (datumConstant U) U.potZero U.solZero P)
    have h₁ := G.integrable_comp (μ := μ) (fun g => gridDatumForm U g P z)
    have h₂ := G.integrable_comp (μ := μ) f
    have hnorm : ‖F z‖ ≤ M * b ν₀ hν := by
      calc
        _ ≤ ∫ ω, ‖gridDatumForm U (G.toFun ω) P z‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, M * f (G.toFun ω) ∂μ := integral_mono h₁.norm (h₂.const_mul M)
          (fun ω => (hb U (G.toFun ω)).2 P z hz)
        _ = _ := integral_const_mul M _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ M)]
  have hslit (ν : ℝ) (h : ν ∈ focalSlit c L) : ‖F ν - 1‖ ≤ ε := by
    have hmem : ν ∈ Icc ν₀ (ν₀ + 1) := by
      simp only [focalSlit, mem_Icc, c, L] at h
      constructor <;> linarith
    have hp := hν.trans_le hmem.1
    rw [he ν hp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    exact hreal ν hmem hp
  have h := norm_ofReal_left_le_of_differentiableOn (f := fun z => F z - 1)
    hL hx hQ hsub (hF.sub (differentiableOn_const _)) hbound hslit
  rw [he 1 one_pos, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    mul_comm] at h
  exact h

private lemma diagonal_norm_sub_one_iff {A : Mat} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ∃ v : Fin 4 → ℝ, A = Matrix.diagonal v) :
    ‖A - 1‖ ≤ δ ↔ ∀ i, ‖A i i - 1‖ ≤ δ := by
  obtain ⟨v, rfl⟩ := hA
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg hδ]
  simp

/-- Step 3 of Proposition 6.9, with the same real radius cutoff and the same
normalization throughout the interval and at the original rate. -/
theorem exists_planar_original_rate_bound (plane : E1.BalancedPlaneLimit)
    {ν₀ : ℝ} (hν₀ : 2 ≤ ν₀) :
    ∃ θ K : ℝ, 0 < θ ∧ 1 ≤ K ∧
      ∀ {r : ℕ} (hr : 0 < r) (R : ℝ) {s ε : ℝ}, 0 < s → 0 < ε → ε ≤ 1 →
        let U := smallSquare r hr
        let g := cellData (Iic (R - 2)) ⌈R⌉₊
          (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) U 0
        let B (ν : ℝ) (hν : 0 < ν) : Mat := fun i j =>
          ∫ ω, normalizedCellMatrix4 U (g.toFun ω) ν hν (Real.sqrt s)⁻¹ i j ∂law plane.model
        (∀ ν ∈ Icc ν₀ (ν₀ + 1), ∀ hν : 0 < ν, ‖B ν hν - 1‖ ≤ ε) →
        ‖B 1 one_pos - 1‖ ≤ K * ε ^ θ := by
  obtain ⟨θ, K, hθ, hK, hreturn⟩ := exists_mean_datum_original_rate_bound hν₀
  refine ⟨θ, K, hθ, hK, ?_⟩
  intro r hr R s ε _ hε hε' U g B hreal
  have hdiag (ν : ℝ) (hν : 0 < ν) : ∃ v : Fin 4 → ℝ, B ν hν = Matrix.diagonal v := by
    obtain ⟨a, b, _, _, _, hmean⟩ := cellData_raw_mean_scalar
      plane.measurePreserving_reflect plane.measurePreserving_transpose
      plane.measurePreserving_reverse (R - 2) ⌈R⌉₊ (by linarith [Nat.le_ceil R]) hr hν
    exact ⟨_, normalizedCellMatrix4_mean_eq_of_raw (μ := law plane.model) g
      (t := (Real.sqrt s)⁻¹) hν hmean⟩
  apply (diagonal_norm_sub_one_iff (by positivity) (hdiag 1 one_pos)).mpr
  intro i
  let P := datumDiagonalScale (Real.sqrt s)⁻¹ (datum2Basis (finSumFinEquiv.symm i))
  have he (ν : ℝ) (hν : 0 < ν) : B ν hν i i = ∫ ω, inner ℝ P
      (coarseOperator ν hν (U.streamOperator (g.toFun ω)) (datumConstant U)
        U.potZero U.solZero P) ∂law plane.model := by
    apply integral_congr_ae
    exact ae_of_all _ (fun ω => normalizedCellCoarse_inner_self U (g.toFun ω)
      ν hν (Real.sqrt s)⁻¹ (datum2Basis (finSumFinEquiv.symm i)))
  rw [he]
  apply hreturn (law plane.model) U g P hε'
  intro ν hν hp
  dsimp only
  rw [← he]
  exact (diagonal_norm_sub_one_iff hε.le (hdiag ν hp)).mp (hreal ν hν hp) i

end
end SquareIce.FiniteCell.ShortInterval
