/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ChangingCellMatrixMixing

/-!
# Native fourth moments of normalized cell responses

The second-moment rough estimate is squared pointwise.  Jensen applied to the
fourth face powers identifies the remaining average with eighth face moments.
The corrected coherent sign package supplies those moments, giving the actual
`L^4` input needed by the whole-region covariance estimate.
-/

open scoped BigOperators InnerProductSpace ENNReal Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.InfiniteVolume.NativeNormalizedCoarseFourth

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open InfiniteVolume.NativeO3LocalMoments
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean
open SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment
open SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Fourth moment of the normalized rough quadratic response, with the
manuscript's eighth-face-moment input and exact scale cancellation. -/
theorem integral_normalizedCoarse_four_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (U : Rect)
    (A : FiniteRangeMap α (Face U → ℝ)) (ν s : ℝ)
    (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s)
    {C : ℝ} (hC : ∀ z : Face U, (∫ a, A.toFun a z ^ 8 ∂μ) ≤ C) :
    (∫ a, (inner ℝ P (CelisoDuality.cellCoarse U (A.toFun a) ν
      (by linarith) P)) ^ 4 ∂μ) ≤
      2 * (18 * s ^ 2) ^ 2 + 2 * (128 * (s⁻¹) ^ 2) ^ 2 * C := by
  have hν0 : 0 < ν := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le hν0 hνs
  let Q := fun g : Face U → ℝ => inner ℝ P (CelisoDuality.cellCoarse U g ν hν0 P)
  let T := fun g : Face U → ℝ => (area U)⁻¹ * ∑ z : Face U, g z ^ 4
  let R := fun g : Face U → ℝ => (area U)⁻¹ * ∑ z : Face U, g z ^ 8
  let a0 : ℝ := 18 * s ^ 2
  let c0 : ℝ := 128 * (s⁻¹) ^ 2
  have ha : 0 ≤ a0 := by dsimp [a0]; positivity
  have hc : 0 ≤ c0 := by dsimp [c0]; positivity
  have hpoint (g : Face U → ℝ) : Q g ^ 4 ≤ 2 * a0 ^ 2 + 2 * c0 ^ 2 * R g := by
    have h0 : 0 ≤ Q g := CelisoDuality.cellCoarse_quadratic_nonneg U g ν hν0 P
    have h1 := cellCoarse_normalized_le_rough U g ν s hν hνs P hp hq
    have h2 : 0 ≤ 3 * s + 8 * s⁻¹ * cellFaceMeanSq U g :=
      add_nonneg (by positivity)
        (mul_nonneg (by positivity) (cellFaceMeanSq_nonneg U g))
    have h3 := (sq_le_sq₀ h0 h2).mpr h1
    have h4 : Q g ^ 2 ≤ a0 + c0 * T g := by
      dsimp only [a0, c0]
      have h5 : cellFaceMeanSq U g ^ 2 ≤ T g := by
        simpa only [T, show (1 : ℕ) + 1 = 2 by decide,
          show (2 : ℕ) * 2 = 4 by decide] using cellFaceMeanSq_pow_le_mean_even U g 1
      have h6 : Q g ^ 2 ≤ 18 * s ^ 2 + 128 * (s⁻¹) ^ 2 *
          (cellFaceMeanSq U g) ^ 2 := by
        nlinarith only [h3, sq_nonneg (3 * s - 8 * s⁻¹ * cellFaceMeanSq U g)]
      exact h6.trans (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left h5 (by positivity)))
    have hQ2 : Q g ^ 4 ≤ (a0 + c0 * T g) ^ 2 := by
      calc
        Q g ^ 4 = (Q g ^ 2) ^ 2 := by ring
        _ ≤ (a0 + c0 * T g) ^ 2 := pow_le_pow_left₀ (sq_nonneg (Q g)) h4 2
    have hsplit : (a0 + c0 * T g) ^ 2 ≤ 2 * a0 ^ 2 + 2 * (c0 * T g) ^ 2 := by
      nlinarith [sq_nonneg (a0 - c0 * T g)]
    have hT2 : T g ^ 2 ≤ R g := by
      have hJ := cellFaceMeanSq_pow_le_mean_even U (fun z => g z ^ 2) 1
      change T g ^ 2 ≤ R g
      simpa only [cellFaceMeanSq, T, R, show (1 : ℕ) + 1 = 2 by decide,
        show (2 : ℕ) * 2 = 4 by decide, ←pow_mul] using hJ
    calc
      Q g ^ 4 ≤ (a0 + c0 * T g) ^ 2 := hQ2
      _ ≤ 2 * a0 ^ 2 + 2 * (c0 * T g) ^ 2 := hsplit
      _ = 2 * a0 ^ 2 + 2 * c0 ^ 2 * T g ^ 2 := by ring
      _ ≤ 2 * a0 ^ 2 + 2 * c0 ^ 2 * R g := by
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hT2 (by positivity))
  have hcard : (Fintype.card (Face U) : ℝ) = area U := by
    simp [Face, area, Fintype.card_prod]
  have hR : (∫ a, R (A.toFun a) ∂μ) ≤ C := by
    dsimp only [R]
    rw [integral_const_mul, integral_finsetSum Finset.univ]
    · calc
        _ ≤ (area U)⁻¹ * ∑ _z : Face U, C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hC z)
            (inv_nonneg.mpr (area_pos U).le)
        _ = C := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
          field_simp [area_ne_zero U]
    · intro z _
      exact A.integrable_comp (fun g => g z ^ 8)
  change (∫ a, Q (A.toFun a) ^ 4 ∂μ) ≤ _
  calc
    _ ≤ ∫ a, (2 * a0 ^ 2 + 2 * c0 ^ 2 * R (A.toFun a)) ∂μ := by
      exact integral_mono (A.integrable_comp fun g => Q g ^ 4)
        (A.integrable_comp fun g => 2 * a0 ^ 2 + 2 * c0 ^ 2 * R g) (fun a => hpoint (A.toFun a))
    _ = 2 * a0 ^ 2 + 2 * c0 ^ 2 * (∫ a, R (A.toFun a) ∂μ) := by
      rw [integral_add (integrable_const _) (A.integrable_comp fun g => 2 * c0 ^ 2 * R g),
        integral_const_mul, integral_const]
      simp
      rw [integral_const_mul]
    _ ≤ 2 * a0 ^ 2 + 2 * c0 ^ 2 * C := by
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hR (by positivity))
    _ = 2 * (18 * s ^ 2) ^ 2 + 2 * (128 * (s⁻¹) ^ 2) ^ 2 * C := rfl

/-- Corrected-coherent native `L^4` moment for every normalized unit datum.
The same phase, offset, cutoff, cell and diagonal normalization are retained. -/
theorem coherent_native_normalizedCellQuadratic_fourth_uniform_unit_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L) (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x₀ : Lattice) (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (t : ℝ) (hts : t ^ 2 = s⁻¹) (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : Datum2, ‖Q‖ = 1 →
      (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (normalizedUnitCellQuadratic U ν (by linarith) t Q) x₀ ω ^ 4
        ∂D.π) ≤ (648 + 32768 * C * L ^ 4) * s ^ 4 := by
  obtain ⟨C, hC, hbound⟩ := coherent_exists_cumulativeOriginalNormalizedValue_even_bound
    D E hradius hcross S 4 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro Q hQ
  let hfinite := actualOddFiniteField D E hradius
  have hν0 : 0 < ν := by linarith
  let F : (Face U → ℝ) → ℝ := normalizedUnitCellQuadratic U ν hν0 t Q
  let P : Datum2 := datumDiagonalScale t Q
  let K : ℝ := (648 + 32768 * C * L ^ 4) * s ^ 4
  have hs0 : 0 < s := by linarith
  have htinv : (t⁻¹) ^ 2 = s := by simp [inv_pow, hts]
  have hpiece : ‖WithLp.fst Q‖ ^ 2 ≤ 1 ∧ ‖WithLp.snd Q‖ ^ 2 ≤ 1 := by
    have hf := WithLp.norm_fst_le (EuclideanSpace ℝ (Fin 2)) Q
    have hq := WithLp.norm_snd_le (EuclideanSpace ℝ (Fin 2)) Q
    rw [hQ] at hf hq
    exact ⟨by simpa using (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hf,
      by simpa using (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hq⟩
  have hpP : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹ := by
    change ‖t • WithLp.fst Q‖ ^ 2 ≤ s⁻¹
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hts]
    calc
      s⁻¹ * ‖WithLp.fst Q‖ ^ 2 ≤ s⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hpiece.1 (inv_nonneg.mpr hs0.le)
      _ = s⁻¹ := mul_one _
  have hqP : ‖WithLp.snd P‖ ^ 2 ≤ s := by
    change ‖t⁻¹ • WithLp.snd Q‖ ^ 2 ≤ s
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, htinv]
    calc
      s * ‖WithLp.snd Q‖ ^ 2 ≤ s * 1 := mul_le_mul_of_nonneg_left hpiece.2 hs0.le
      _ = s := mul_one _
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite Ncut
  let A := phaseCellDataFixedMapOfFiniteRange G hrange σ U θ x₀
  have hface (z : Rect.Face U) : (∫ ω, A.toFun ω z ^ 8 ∂D.π) ≤
      C * (Ncut + 1 : ℝ) ^ 4 := by
    change (∫ ω, ((cumulativeNormalizedPhaseField D hfinite Ncut).toFun σ ω
      (cellAnchor U θ x₀ + ((z.1.val : ℤ), (z.2.val : ℤ)))) ^ (2 * 4) ∂D.π) ≤ _
    rw [integral_cumulativePhase_even_eq_original]
    exact hbound Ncut _
  have hraw := integral_normalizedCoarse_four_le D.π U A ν s hν hνs P hpP hqP hface
  have hN4 : (Ncut + 1 : ℝ) ^ 4 ≤ (L * s ^ 2) ^ 4 := by
    have hnon : 0 ≤ L * s ^ 2 := mul_nonneg hL (sq_nonneg s)
    have hbase : 0 ≤ (Ncut + 1 : ℝ) := by positivity
    have h2 := (sq_le_sq₀ hbase hnon).mpr hscale
    simpa only [← pow_mul] using (sq_le_sq₀ (sq_nonneg _) (sq_nonneg _)).mpr h2
  have hrawBound : (∫ ω, (inner ℝ P (CelisoDuality.cellCoarse U
      (augmentedCellFaceData G U ((ω, σ), θ) x₀) ν hν0 P)) ^ 4 ∂D.π) ≤ K := by
    calc
      _ ≤ 2 * (18 * s ^ 2) ^ 2 + 2 * (128 * (s⁻¹) ^ 2) ^ 2 *
          (C * (Ncut + 1 : ℝ) ^ 4) := hraw
      _ ≤ 2 * (18 * s ^ 2) ^ 2 + 2 * (128 * (s⁻¹) ^ 2) ^ 2 *
          (C * (L * s ^ 2) ^ 4) := by
        exact add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hN4 hC.le) (by positivity))
      _ = K := by
        dsimp only [K]
        field_simp [hs0.ne']
        ring
  simpa only [cumulativeCellObservable, F, normalizedUnitCellQuadratic,
    normalizedCellCoarse_quadratic, P, K, hfinite] using hrawBound

/-- Convert an actual fourth-moment cap into the real-valued `L^4` norm cap
used by the whole-region coupling estimate. -/
theorem lpNorm_le_of_integral_norm_four_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (F : α → ℝ)
    (hF : MemLp F 4 μ) {K : ℝ}
    (hraw : (∫ a, F a ^ 4 ∂μ) ≤ K) :
    lpNorm F 4 μ ≤ K ^ (1 / 4 : ℝ) := by
  have habs (a : ℝ) : |a| ^ 4 = a ^ 4 := by
    calc
      |a| ^ 4 = (|a| ^ 2) ^ 2 := by ring
      _ = (a ^ 2) ^ 2 := by rw [sq_abs]
      _ = a ^ 4 := by ring
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
    (by norm_num : (4 : ℝ≥0∞) ≠ ∞) hF.1]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  have hraw' : (∫ a, ‖F a‖ ^ (4 : ℝ) ∂μ) ≤ K := by
    convert hraw using 1
    apply integral_congr_ae
    exact ae_of_all _ fun a => by
      simpa only [Real.norm_eq_abs] using (by exact_mod_cast habs (F a))
  simpa only [Real.norm_eq_abs, one_div] using
    (Real.rpow_le_rpow (x := ∫ a, ‖F a‖ ^ (4 : ℝ) ∂μ) (y := K)
      (z := (1 / 4 : ℝ)) (integral_nonneg fun a => by positivity) hraw' (by norm_num))

end
end SquareIce.InfiniteVolume.NativeNormalizedCoarseFourth
