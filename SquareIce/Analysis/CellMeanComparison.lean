import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import SquareIce.Analysis.CellResponse
import SquareIce.Analysis.CellShortInterval
import SquareIce.Analysis.O3NormalizedFluxExpectation

/-!
# Lower bound for the mean cell matrix in the long comparison

The finite-cell duality inequality is integrated in quadratic form.
A test datum determined by the scalar comparison matrix gives the lower bound.
-/

namespace SquareIce.FiniteCell.Grid

open MeasureTheory SquareIce.CellGrid SquareIce.CellGrid.Rect
open scoped InnerProductSpace

noncomputable section

/-- The sum of the two coarse quadratic forms controls the dual pairing. -/
theorem grid_coarse_pairing_le (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    let A := coarseOperator ν hν (streamOperator U g)
      (datumConstant U) (potZero U) (solZero U)
    2 * inner ℝ (exchange (EuclideanSpace ℝ (Fin 2)) P) Q ≤
      inner ℝ P (A P) + inner ℝ Q (A Q) := by
  let A := coarseOperator ν hν (streamOperator U g)
    (datumConstant U) (potZero U) (solZero U)
  let Aeq := coarseEquiv ν hν (streamOperator U g) (datumConstant U) (datumMean U)
    (potZero U) (solZero U) (datum_mean_constant U)
    (datum_mean_potZero U) (datum_mean_solZero U)
  let S := exchange (EuclideanSpace ℝ (Fin 2))
  let Z := Aeq.symm (S P)
  have hZ : A Z = S P := Aeq.apply_symm_apply _
  have hSZ : S (A Z) = P := by rw [hZ]; exact exchange_exchange P
  have hs (X Y : Datum2) : inner ℝ X (A Y) = inner ℝ Y (A X) :=
    (real_inner_comm _ _).trans (Response.coarseOperator_isSymmetric ν hν (streamOperator U g)
      (datumConstant U) (potZero U) (solZero U) Y X)
  have hd := grid_dualCoarse_le_coarse U g ν hν P
  rw [← hSZ] at hd
  have hd' := dualCoarseOperator_exchange_coarseOperator ν hν (streamOperator U g)
    (datumConstant U) (datumMean U) (potZero U) (solZero U) (datum_mean_constant U)
    (datum_mean_potZero U) (datum_mean_solZero U) Z
  change dualCoarseOperator ν hν (streamOperator U g) (datumConstant U) (datumMean U)
    (potZero U) (solZero U) (datum_mean_constant U) (datum_mean_potZero U)
    (datum_mean_solZero U) (S (A Z)) = S Z at hd'
  rw [hd', hSZ] at hd
  have hdual : inner ℝ Z (A Z) ≤ inner ℝ P (A P) := by
    rw [hZ, ← inner_exchange_left]
    simpa only [real_inner_comm] using hd
  have hpos : 0 ≤ inner ℝ (Q - Z) (A (Q - Z)) :=
    Response.coarseOperator_quadratic_nonneg ν hν (streamOperator U g)
      (datumConstant U) (potZero U) (solZero U) (Q - Z)
  simp only [map_sub, inner_sub_left, inner_sub_right] at hpos
  rw [hs Z Q, hZ] at hpos
  rw [hZ] at hdual
  change 2 * inner ℝ (S P) Q ≤ inner ℝ P (A P) + inner ℝ Q (A Q)
  rw [real_inner_comm Q (S P)]
  linarith

private lemma inner_datumDiagonalScale (a : ℝ) (P Q : Datum2) :
    inner ℝ P (datumDiagonalScale a Q) = inner ℝ (datumDiagonalScale a P) Q := by
  change inner ℝ (WithLp.fst P) (a • WithLp.fst Q) +
      inner ℝ (WithLp.snd P) (a⁻¹ • WithLp.snd Q) =
    inner ℝ (a • WithLp.fst P) (WithLp.fst Q) +
      inner ℝ (a⁻¹ • WithLp.snd P) (WithLp.snd Q)
  simp only [real_inner_smul_left, real_inner_smul_right]

/-- The normalized quadratic evaluates the coarse operator at the scaled datum. -/
theorem normalizedCellCoarse_inner_self (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (Q : Datum2) :
    inner ℝ Q (normalizedCellCoarse U g ν hν t Q) =
      inner ℝ (datumDiagonalScale t Q)
        (coarseOperator ν hν (streamOperator U g) (datumConstant U)
          (potZero U) (solZero U) (datumDiagonalScale t Q)) :=
  inner_datumDiagonalScale t Q _

/-- The normalized coarse operator is symmetric. -/
theorem normalizedCellCoarse_symmetric (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    (normalizedCellCoarse U g ν hν t).toLinearMap.IsSymmetric := by
  intro P Q
  change inner ℝ (datumDiagonalScale t (coarseOperator ν hν (streamOperator U g)
      (datumConstant U) (potZero U) (solZero U) (datumDiagonalScale t P))) Q =
    inner ℝ P (datumDiagonalScale t (coarseOperator ν hν (streamOperator U g)
      (datumConstant U) (potZero U) (solZero U) (datumDiagonalScale t Q)))
  rw [← inner_datumDiagonalScale t _ Q, inner_datumDiagonalScale t P _]
  exact Response.coarseOperator_isSymmetric ν hν (streamOperator U g) (datumConstant U)
    (potZero U) (solZero U) (datumDiagonalScale t P) (datumDiagonalScale t Q)

/-- Duality for the normalized potential and flux data. -/
theorem normalizedCellCoarse_pairing_le (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : s ≠ 0) (P Q : Datum2) :
    2 * inner ℝ (exchange (EuclideanSpace ℝ (Fin 2)) P) Q ≤
      inner ℝ P (normalizedCellCoarse U g ν hν s P) +
      inner ℝ Q (normalizedCellCoarse U g ν hν s Q) := by
  have h := grid_coarse_pairing_le U g ν hν (datumDiagonalScale s P) (datumDiagonalScale s Q)
  have hpair :
      inner ℝ (exchange (EuclideanSpace ℝ (Fin 2)) (datumDiagonalScale s P))
        (datumDiagonalScale s Q) = inner ℝ (exchange (EuclideanSpace ℝ (Fin 2)) P) Q := by
    change inner ℝ (s⁻¹ • WithLp.snd P) (s • WithLp.fst Q) +
        inner ℝ (s • WithLp.fst P) (s⁻¹ • WithLp.snd Q) =
      inner ℝ (WithLp.snd P) (WithLp.fst Q) + inner ℝ (WithLp.fst P) (WithLp.snd Q)
    simp only [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      inv_mul_cancel₀ hs, mul_inv_cancel₀ hs, one_mul]
  dsimp only at h
  rw [hpair] at h
  change _ ≤
    inner ℝ P (datumDiagonalScale s (coarseOperator ν hν (streamOperator U g)
      (datumConstant U) (potZero U) (solZero U) (datumDiagonalScale s P))) +
    inner ℝ Q (datumDiagonalScale s (coarseOperator ν hν (streamOperator U g)
      (datumConstant U) (potZero U) (solZero U) (datumDiagonalScale s Q)))
  rw [inner_datumDiagonalScale, inner_datumDiagonalScale]
  exact h

/-- The same duality inequality for the expectation of the normalized
finite-cell matrix. -/
theorem mean_normalizedCellCoarse_pairing_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Rect) (g : Ω → Face U → ℝ) (ν : ℝ) (hν : 0 < ν)
    {s : ℝ} (hs : s ≠ 0) (P Q : Datum2)
    (hP : Integrable (fun ω => inner ℝ P (normalizedCellCoarse U (g ω) ν hν s P)) μ)
    (hQ : Integrable (fun ω => inner ℝ Q (normalizedCellCoarse U (g ω) ν hν s Q)) μ) :
    2 * inner ℝ (exchange (EuclideanSpace ℝ (Fin 2)) P) Q ≤
      (∫ ω, inner ℝ P (normalizedCellCoarse U (g ω) ν hν s P) ∂μ) +
      (∫ ω, inner ℝ Q (normalizedCellCoarse U (g ω) ν hν s Q) ∂μ) := by
  have hconst : (∫ _ : Ω, 2 * inner ℝ (exchange (EuclideanSpace ℝ (Fin 2)) P) Q ∂μ) =
      2 * inner ℝ (exchange (EuclideanSpace ℝ (Fin 2)) P) Q := by simp
  rw [← integral_add hP hQ, ← hconst]
  apply integral_mono (integrable_const _) (hP.add hQ)
  exact fun ω => normalizedCellCoarse_pairing_le U (g ω) ν hν hs P Q

set_option maxHeartbeats 800000 in
/-- An upper Rayleigh bound at the reciprocal block diagonal matrix gives
the two-sided operator estimate for the mean coarse matrix. -/
theorem norm_mean_normalizedCellCoarse_sub_diagonalScale_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Rect) (g : Ω → Face U → ℝ) (ν : ℝ) (hν : 0 < ν)
    {s a δ : ℝ} (hs : s ≠ 0) (ha : 1 ≤ a) (ha' : a ≤ 2) (hδ : 0 ≤ δ)
    (B : Datum2 →L[ℝ] Datum2) (hB : B.toLinearMap.IsSymmetric)
    (hint : ∀ P : Datum2, Integrable
      (fun ω => inner ℝ P (normalizedCellCoarse U (g ω) ν hν s P)) μ)
    (hmean : ∀ P : Datum2, inner ℝ P (B P) =
      ∫ ω, inner ℝ P (normalizedCellCoarse U (g ω) ν hν s P) ∂μ)
    (hupper : ∀ P : Datum2,
      inner ℝ P (B P) ≤ inner ℝ P (datumDiagonalScale a P) + δ * ‖P‖ ^ 2) :
    ‖B - Module.End.toContinuousLinearMap (𝕜 := ℝ) Datum2 (datumDiagonalScale a)‖ ≤ 4 * δ := by
  let D := Module.End.toContinuousLinearMap (𝕜 := ℝ) Datum2 (datumDiagonalScale a)
  have hDa (P : Datum2) : D P = datumDiagonalScale a P := rfl
  have hDs : D.toLinearMap.IsSymmetric := fun P Q => (inner_datumDiagonalScale a P Q).symm
  apply ShortInterval.clm_norm_le_of_rayleigh_bounds (B - D) (hB.sub hDs) (by positivity)
  · intro P
    have h := hupper P
    have hh : δ * ‖P‖ ^ 2 ≤ (4 * δ) * ‖P‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left,
      RCLike.re_to_real, hDa]
    rw [real_inner_comm P (B P), real_inner_comm P (datumDiagonalScale a P)]
    linarith
  · intro P
    let Q := exchange (EuclideanSpace ℝ (Fin 2)) (D P)
    have hdual := mean_normalizedCellCoarse_pairing_le μ U g ν hν hs P Q (hint P) (hint Q)
    rw [← hmean P, ← hmean Q] at hdual
    have hP : inner ℝ (exchange (EuclideanSpace ℝ (Fin 2)) P) Q = inner ℝ P (D P) :=
      inner_exchange _ _
    have ha₀ : 0 < a := by linarith
    have ha_inv : a⁻¹ ≤ 1 := (inv_le_one₀ ha₀).2 ha
    have hQ : D Q = exchange (EuclideanSpace ℝ (Fin 2)) P := by
      apply pair_ext <;>
        simp [Q, hDa, datumDiagonalScale_fst, datumDiagonalScale_snd,
          smul_smul, mul_inv_cancel₀ ha₀.ne', inv_mul_cancel₀ ha₀.ne']
    have hQQ : inner ℝ Q (D Q) = inner ℝ P (D P) := by
      rw [hQ, real_inner_comm, hP]
    have hnorm : ‖Q‖ ^ 2 ≤ 4 * ‖P‖ ^ 2 := by
      change ‖pair (a⁻¹ • WithLp.snd P) (a • WithLp.fst P)‖ ^ 2 ≤ 4 * ‖P‖ ^ 2
      rw [norm_pair_sq, WithLp.prod_norm_sq_eq_of_L2 P]
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha₀.le,
        abs_of_nonneg (inv_nonneg.mpr ha₀.le), mul_pow]
      have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha₀.le) ha_inv 2
      have h2 := pow_le_pow_left₀ ha₀.le ha' 2
      have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖WithLp.snd P‖)
      have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖WithLp.fst P‖)
      nlinarith only [h3, h4, sq_nonneg ‖WithLp.snd P‖]
    have h := hupper Q
    rw [← hDa, hQQ] at h
    have hh := mul_le_mul_of_nonneg_left hnorm hδ
    rw [hP] at hdual
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left,
      RCLike.re_to_real]
    rw [real_inner_comm P (B P), real_inner_comm P (D P)]
    nlinarith only [hdual, h, hh]

/-- The two-sided comparison for the integral of the actual normalized
finite-cell operators. -/
theorem norm_integral_normalizedCellCoarse_sub_diagonalScale_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Rect) (g : Ω → Face U → ℝ) (ν : ℝ) (hν : 0 < ν)
    {s a δ : ℝ} (hs : s ≠ 0) (ha : 1 ≤ a) (ha' : a ≤ 2) (hδ : 0 ≤ δ)
    (hint : Integrable (fun ω => normalizedCellCoarse U (g ω) ν hν s) μ)
    (hupper : ∀ P : Datum2,
      (∫ ω, inner ℝ P (normalizedCellCoarse U (g ω) ν hν s P) ∂μ) ≤
        inner ℝ P (datumDiagonalScale a P) + δ * ‖P‖ ^ 2) :
    ‖(∫ ω, normalizedCellCoarse U (g ω) ν hν s ∂μ) -
      Module.End.toContinuousLinearMap (𝕜 := ℝ) Datum2 (datumDiagonalScale a)‖ ≤ 4 * δ := by
  let _ : CompleteSpace Datum2 :=
    WithLp.instProdCompleteSpace 2 (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  let A (ω : Ω) := normalizedCellCoarse U (g ω) ν hν s
  let B : Datum2 →L[ℝ] Datum2 := ∫ ω, A ω ∂μ
  have hA : Integrable A μ := hint
  have hi (Q : Datum2) : Integrable (fun ω => A ω Q) μ :=
    (ContinuousLinearMap.apply ℝ Datum2 Q).integrable_comp hA
  have hentry (P Q : Datum2) :
      inner ℝ P (B Q) = ∫ ω, inner ℝ P (A ω Q) ∂μ := by
    have hBQ : B Q = ∫ ω, A ω Q ∂μ := ContinuousLinearMap.integral_apply hA Q
    rw [hBQ]
    exact ((innerSL ℝ P).integral_comp_comm (hi Q)).symm
  have hsymm (ω : Ω) (P Q : Datum2) : inner ℝ Q (A ω P) = inner ℝ P (A ω Q) :=
    (real_inner_comm _ _).trans (normalizedCellCoarse_symmetric U (g ω) ν hν s P Q)
  have hB : B.toLinearMap.IsSymmetric := by
    intro P Q
    calc
      inner ℝ (B P) Q = inner ℝ Q (B P) := real_inner_comm _ _
      _ = ∫ ω, inner ℝ Q (A ω P) ∂μ := hentry Q P
      _ = ∫ ω, inner ℝ P (A ω Q) ∂μ := integral_congr_ae (ae_of_all μ fun ω => hsymm ω P Q)
      _ = inner ℝ P (B Q) := (hentry P Q).symm
  exact norm_mean_normalizedCellCoarse_sub_diagonalScale_le μ U g ν hν hs ha ha' hδ
    B hB (fun P => (innerSL ℝ P).integrable_comp (hi P)) (fun P => hentry P P)
    (fun P => (hentry P P).trans_le (hupper P))


end

end SquareIce.FiniteCell.Grid

namespace SquareIce.FiniteCell.ShortInterval

open Filter

/-- Recover the short-interval contraction from the normalized flux block
and the bound on the symmetric datum in the old normalization. -/
theorem short_comparison_of_symmetric_energy {θ Cb Ce : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (hCb : 0 ≤ Cb) (hCe : 0 ≤ Ce) :
    ∃ d₀ > (0 : ℝ), ∃ S ≥ (1 : ℝ), ∀ {s d a b : ℝ}, S ≤ s →
      0 ≤ d → d ≤ d₀ →
      |b - 1| ≤ Cb * (d + (Real.log s) ^ 2 / s) →
      a + b - 2 ≤ θ / 2 * d + Ce * (d ^ 2 + Real.log s / s) →
      2 * (a * b - 1) ≤ (1 + θ) / 2 * d + 4 * Ce * (Real.log s / s) ∧
      |s / b - s| ≤ 2 * Cb * (s * d + (Real.log s) ^ 2) := by
  let d₀ := (1 - θ) / (16 * (1 + Cb + Ce))
  have hden : 0 < 16 * (1 + Cb + Ce) := by positivity
  have hd₀ : 0 < d₀ := div_pos (sub_pos.mpr hθ') hden
  have hlim := (isLittleO_log_rpow_rpow_atTop (s := 1) 2 (by norm_num)).def hd₀
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1 hlim
  refine ⟨d₀, hd₀, max 1 S₀, le_max_left _ _, ?_⟩
  intro s d a b hs hd hd' hb hE
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hs0 : 0 < s := by linarith
  have hlog := hS₀ s ((le_max_right _ _).trans hs)
  have hlogs : (Real.log s) ^ 2 / s ≤ d₀ := by
    apply (div_le_iff₀ hs0).2
    simpa only [Real.rpow_one, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log s)),
      abs_of_pos hs0] using hlog
  have hd₀_eq : d₀ * (16 * (1 + Cb + Ce)) = 1 - θ := by
    dsimp only [d₀]
    exact div_mul_cancel₀ _ hden.ne'
  have h1 : 2 * Cb * d₀ ≤ (1 - θ) / 4 := by
    nlinarith only [hd₀_eq, hd₀, mul_nonneg hCb hd₀.le, mul_nonneg hCe hd₀.le]
  have h2 : 4 * Ce * d₀ ≤ (1 - θ) / 4 := by
    nlinarith only [hd₀_eq, hd₀, mul_nonneg hCb hd₀.le]
  have he := mul_le_mul_of_nonneg_left (add_le_add hd' hlogs) hCb
  have hblo : 1 / 2 ≤ b := by linarith only [(abs_le.mp hb).1, he, h1, hθ]
  have hbhi : b ≤ 2 := by linarith only [(abs_le.mp hb).2, he, h1, hθ]
  have hb0 : 0 ≤ b := by linarith
  refine ⟨(discrepancy_normalization_le hb0 hE).trans ?_,
    coefficient_change_le hs0 hblo hd hb⟩
  have hθb := mul_le_mul_of_nonneg_right
    (show b - 1 ≤ (1 - θ) / 4 by linarith only [(abs_le.mp hb).2, he, h1]) hθ
  have hθb' : b * θ ≤ θ + (1 - θ) / 4 := by
    have hθ1 := mul_le_mul_of_nonneg_left hθ'.le (by linarith : 0 ≤ (1 - θ) / 4)
    nlinarith only [hθb, hθ1]
  have hdCe := mul_le_mul_of_nonneg_left hd' (show 0 ≤ 4 * Ce by positivity)
  have hbCe := mul_le_mul_of_nonneg_right hbhi (show 0 ≤ 2 * Ce * d by positivity)
  have hdCb : b * θ + 2 * b * Ce * d ≤ (1 + θ) / 2 := by
    nlinarith only [hθb', h2, hdCe, hbCe]
  have hdterm := mul_le_mul_of_nonneg_right hdCb hd
  have hlog_nonneg := Real.log_nonneg hs1
  have hlogterm := mul_le_mul_of_nonneg_right hbhi
    (show 0 ≤ 2 * Ce * (Real.log s / s) by positivity)
  nlinarith only [hdterm, hlogterm]

end SquareIce.FiniteCell.ShortInterval
