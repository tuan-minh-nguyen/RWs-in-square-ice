import SquareIce.Analysis.Comparison.LongBlockVariation

/-! # Edge moments of the two scalar tests on an intermediate square -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory
open scoped ENNReal NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent
open SquareIce.FiniteCell.Grid
open SquareIce.Components
open SquareIce.Analysis.O3WideCorrectorMacroMoments
open SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

open SquareIce.Analysis.RealPlanarRadiusSpectral SquareIce.Analysis.O3CelwideScalarTrial
open SquareIce.Analysis.O3CelwideSmoothCutoff
open PhaseAugmented.StreamResolvent O2StationaryComparison PhaseAugmented.FinitePVector
open SquareIce.TorusLimit ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.NonperiodicWalkEnergy SquareIce.Analysis.O2AveragingWeights
open SquareIce.Analysis.O2ActualBandLowFrequency

local instance : Fact (1 ≤ (8 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem lpNorm_cutoff_difference_le {D : StationaryModel}
    {u : phaseH D} {v : Lp ℂ 8 (law D)}
    (h : (u : Ω → ℂ) =ᵐ[law D] (v : Ω → ℂ))
    (χ : Lattice → ℝ) (z k : Lattice) {b M G μ : ℝ}
    (hχ : |χ (z + k)| ≤ 1) (hdχ : |χ (z + k) - χ z| ≤ 1 / b)
    (hb : 0 < b) (hμ : 0 < μ) (hw : (b⁻¹) ^ 2 * μ⁻¹ ≤ 144)
    (hM : 0 ≤ M) (hv : ‖v‖ ≤ (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * M)
    (hgrad : ‖differenceLp D 8 k v‖ ≤ G * M) :
    let X := fun ω => χ (z + k) * spatialReal D u (z + k) ω - χ z * spatialReal D u z ω
    MemLp X 8 (law D) ∧ lpNorm X 8 (law D) ≤ (G + 96 * Real.sqrt Real.pi) * M := by
  intro X
  let V := χ (z + k) • spatialLp D v (z + k) - χ z • spatialLp D v z
  have ht (x : Lattice) : (fun ω => (spatialLp D v x ω).re) =ᵐ[law D] spatialReal D u x := by
    filter_upwards [MemLp.coeFn_toLp (memLp_spatial D v x),
      ae_comp (measurePreserving_augTranslate D x) h] with ω hz hω
    exact congrArg Complex.re (hz.trans hω.symm)
  have he : (fun ω => (V ω).re) =ᵐ[law D] X := by
    filter_upwards [Lp.coeFn_sub (χ (z + k) • spatialLp D v (z + k))
      (χ z • spatialLp D v z), Lp.coeFn_smul (χ (z + k)) (spatialLp D v (z + k)),
      Lp.coeFn_smul (χ z) (spatialLp D v z), ht (z + k), ht z] with ω hω h₁ h₂ h₃ h₄
    simp only [V, X, hω, Pi.sub_apply, h₁, h₂, Pi.smul_apply,
      Complex.sub_re, Complex.smul_re, smul_eq_mul, h₃, h₄]
  have hX : MemLp X 8 (law D) := (Lp.memLp V).re.ae_eq he
  have hnorm : lpNorm X 8 (law D) ≤ ‖V‖ := by
    rw [← toReal_eLpNorm hX.1, ← eLpNorm_congr_ae he, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    apply eLpNorm_mono_enorm
    intro ω
    simpa only [enorm_le_iff_norm_le, Real.norm_eq_abs] using Complex.abs_re_le_norm (V ω)
  have hbw : (Real.sqrt μ)⁻¹ / b ≤ 12 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [div_pow, inv_pow, Real.sq_sqrt hμ.le, div_eq_mul_inv, mul_comm, ← inv_pow]
    exact hw.trans_eq (by norm_num)
  have hdecomp : V = χ (z + k) • spatialLp D (differenceLp D 8 k v) z +
      (χ (z + k) - χ z) • spatialLp D v z := by
    rw [← spatialLp_sub]
    dsimp [V]
    module
  refine ⟨hX, hnorm.trans ?_⟩
  rw [hdecomp]
  apply (norm_add_le _ _).trans
  simp only [norm_smul, Real.norm_eq_abs, norm_spatialLp]
  refine (add_le_add (mul_le_mul hχ hgrad (norm_nonneg _) (by norm_num))
    (mul_le_mul hdχ hv (norm_nonneg _) (by positivity))).trans ?_
  have hh := mul_le_mul_of_nonneg_right hbw (by positivity : 0 ≤ 8 * Real.sqrt Real.pi * M)
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

private theorem lpNorm_cutoff_trial_le {D : StationaryModel}
    {u : phaseH D} {u₈ : Lp ℂ 8 (law D)}
    (h : (u : Ω → ℂ) =ᵐ[law D] (u₈ : Ω → ℂ))
    (U : Rect) {b : ℕ} (hb : 0 < b) {μ : ℝ} (hμ : 0 < μ)
    (hw : ((b : ℝ)⁻¹) ^ 2 * μ⁻¹ ≤ 144) (e : Edge U) :
    let v := comparisonV D 2 μ u 1 0
    let w := comparisonW D 2 μ u 1 0
    let f (ω : Ω) := smoothCutoffGradient U b (fun z => spatialReal D v z ω) e
    let j (ω : Ω) := smoothCutoffCurl U b (fun z => spatialReal D w z ω) e
    let G := ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant (8 : ℝ≥0) +
      4 + 96 * Real.sqrt Real.pi
    MemLp f 8 (law D) ∧ lpNorm f 8 (law D) ≤ G * ‖u₈‖ ∧
    MemLp j 8 (law D) ∧ lpNorm j 8 (law D) ≤ G * ‖u₈‖ := by
  intro v w f j G
  let _ : Fact (1 ≤ ((8 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  let C := ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant (8 : ℝ≥0)
  let χ := latticeSmoothCutoff U b
  let z := edgeBase e
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hv := norm_comparisonV_le D 8 hμ u₈ 1 0
  have hw' := norm_comparisonW_le D 8 hμ u₈ 1 0
  simp only [norm_one, norm_zero, add_zero, mul_one] at hv hw'
  rw [Real.sqrt_div Real.pi_pos.le, div_eq_mul_inv, ← mul_assoc] at hw'
  have hvd := norm_difference_comparisonV_le D (8 : ℝ≥0) (by norm_num) hμ u₈ 1 0 (edgeDirection e)
  simp only [norm_zero, norm_one, add_zero, mul_one] at hvd
  have hfd : ‖differenceLp D 8 (step (edgeDirection e)) (comparisonV D 8 μ u₈ 1 0)‖ ≤
      (C + 4) * ‖u₈‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 4) (norm_nonneg _))
    convert hvd using 1 <;> rfl
  have hf := lpNorm_cutoff_difference_le (ae_comparisonV_first_of_ae_eq h hμ) χ z (step (edgeDirection e))
    (abs_latticeSmoothCutoff_le_one U b _) (abs_latticeSmoothCutoff_forwardDifference_le U hb _ _)
    hb' hμ hw (norm_nonneg _) hv hfd
  have hj (i : Fin 2) :=
    lpNorm_cutoff_difference_le (ae_comparisonW_first_of_ae_eq h hμ) χ z (-step i)
      (abs_latticeSmoothCutoff_le_one U b _) (by
        simpa only [χ, forwardDifference, sub_add_cancel, abs_sub_comm, ← sub_eq_add_neg] using
          abs_latticeSmoothCutoff_forwardDifference_le U hb i (z - step i))
      hb' hμ hw (norm_nonneg _) hw' (G := C + 4) (by
        have hwd := norm_difference_comparisonW_le D (8 : ℝ≥0) (by norm_num) hμ u₈ 1 0 i
        simp only [norm_zero, norm_one, add_zero, mul_one] at hwd
        rw [add_comm C]
        convert hwd using 1 <;> rfl)
  refine ⟨?_, ?_, ?_⟩
  · simp only [f, smoothCutoffGradient_apply, forwardDifference]
    exact hf.1
  · simp only [f, smoothCutoffGradient_apply, forwardDifference]
    exact hf.2
  simp only [j, smoothCutoffCurl_apply]
  rcases (show edgeDirection e = 0 ∨ edgeDirection e = 1 by omega) with hi | hi
  · have h₁ := hj 1
    let Z := fun ω => χ (z - step 1) * spatialReal D w (z - step 1) ω - χ z * spatialReal D w z ω
    have hm : MemLp Z 8 (law D) := h₁.1
    have hn : lpNorm Z 8 (law D) ≤ G * ‖u₈‖ := h₁.2
    have ht : MemLp (-Z) 8 (law D) ∧ lpNorm (-Z) 8 (law D) ≤ G * ‖u₈‖ :=
      ⟨hm.neg, by rw [lpNorm_neg]; exact hn⟩
    simpa only [hi, backwardCurl, Matrix.cons_val_zero, Z, Pi.neg_def, neg_sub, χ, z] using ht
  · simp only [hi, backwardCurl, Matrix.cons_val_one]
    exact hj 0


private theorem lower_moment_le {D : StationaryModel} {p q : ℝ≥0∞} (hpq : p ≤ q)
    {X : Ω → ℝ} {A B : ℝ} (h : MemLp X q (law D) ∧ lpNorm X q (law D) ≤ A) (hAB : A ≤ B) :
    MemLp X p (law D) ∧ (eLpNorm X p (law D)).toReal ≤ B := by
  refine ⟨h.1.mono_exponent hpq, le_trans ?_ (h.2.trans hAB)⟩
  rw [← toReal_eLpNorm h.1.1]
  exact ENNReal.toReal_mono h.1.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le hpq h.1.1)

/-- The absolute edge moments and the variation of both pure trials on
the scales used in the insertion estimate. -/
theorem exists_planar_trial_edge_bounds
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (a : ℕ) (ha : 1 ≤ a) (hpower : 32 ≤ (a : ℝ) * S.beta)
    {K : ℝ} (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ m ≥ n,
      ∀ {W N r : ℕ} (hW : 0 < W) (hN : 0 < N) (hr : 0 < r),
      ∀ {x B d b : ℕ} {s L : ℝ}, 1 ≤ s → 0 < L → 0 < b →
      2 * a + 9 ≤ x → 2 * B ≤ d →
      let R := ((N * r : ℕ) : ℝ)
      let μ := L⁻¹ ^ 2 * s ^ (4 * B)
      2 ≤ R → (n : ℝ) + 1 ≤ K * s ^ 2 → R * s ^ x ≤ 10 * (2 : ℝ) ^ n →
      (2 : ℝ) ^ m ≤ L / s ^ d → Real.sqrt (2 + ((m - n : ℕ) : ℝ)) ≤ K * s →
      ((b : ℝ)⁻¹) ^ 2 * μ⁻¹ ≤ 144 →
      let U := largeSquare (W * N) r (Nat.mul_pos hW hN) hr
      let t := (Real.sqrt s)⁻¹
      let u := ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
        weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
      let v := comparisonV D 2 μ u 1 0
      let w := comparisonW D 2 μ u 1 0
      let f (ω : Ω) := smoothCutoffGradient U b (fun z => spatialReal D v z ω)
      let j (ω : Ω) := smoothCutoffCurl U b (fun z => spatialReal D w z ω)
      let e := constantField U ![1, 0]
      ∀ F J : Ω → EdgeField U,
      (F = (fun _ => t • e) ∧ J = (fun ω => t • j ω)) ∨
      (F = (fun ω => t • (s⁻¹ • f ω)) ∧ J = (fun _ => Real.sqrt s • e)) →
      (∀ a, MemLp (fun ω => F ω a) 8 (law D) ∧
        lpNorm (fun ω => F ω a) 8 (law D) ≤ C / Real.sqrt s) ∧
      (∀ a, MemLp (fun ω => J ω a) 4 (law D) ∧
        lpNorm (fun ω => J ω a) 4 (law D) ≤ C * Real.sqrt s) ∧
      (∀ a a', edgeDirection a = edgeDirection a' →
        lInfinityDist (edgeBase a) (edgeBase a') ≤ 2 * R + 1 →
        MemLp (fun ω => F ω a - F ω a') 4 (law D) ∧
          (eLpNorm (fun ω => F ω a - F ω a') 4 (law D)).toReal ≤ C * s⁻¹ ^ 8) ∧
      (∀ a a', edgeDirection a = edgeDirection a' →
        lInfinityDist (edgeBase a) (edgeBase a') ≤ R →
        MemLp (fun ω => J ω a - J ω a') 2 (law D) ∧
          (eLpNorm (fun ω => J ω a - J ω a') 2 (law D)).toReal ≤ C * s⁻¹ ^ 5) := by
  let _ : Fact (1 ≤ ((2 * 4 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hpow : 8 * ((4 : ℕ) : ℝ) ≤ (a : ℝ) * S.beta := by norm_num; exact hpower
  obtain ⟨A, hA, n₁, hn₁, hvar⟩ := exists_planar_trial_sub_blockMean_le S E hcross hS 4 a
    (by decide) ha hpow hK
  obtain ⟨D₀, hD₀, n₂, hn₂, hnorm⟩ := exists_planarAveragesLp_norm_and_difference_bounds
    S E hcross hS 4 a (by decide) ha hpow
  let G := ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant (8 : ℝ≥0) +
    4 + 96 * Real.sqrt Real.pi
  have hG : 0 < G := by
    have := streamGradientMassUniformConstant_nonneg (8 : ℝ≥0)
    dsimp only [G]
    positivity
  let C := max A (max 1 (G * (D₀ * K)))
  have hCA : A ≤ C := le_max_left _ _
  have hC : 0 < C := hA.trans_le hCA
  have hC₁ : 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCG : G * (D₀ * K) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC, max n₁ n₂, by omega, ?_⟩
  intro n hn m hnm W N r hW hN hr x B d b s L hs hL hb hx hd R μ hR hn' hscale hρ hh hI
    U t u v w f j e F J hFJ
  have hs₀ := zero_lt_one.trans_le hs
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  let u₈ := averagedPlanarIntervalLp D 8 a n m
  have hu : (u : Ω → ℂ) =ᵐ[law D] (u₈ : Ω → ℂ) :=
    (coeFn_averagedPlanarIntervalLp D 8 a n m).symm
  have hu₈ : ‖u₈‖ ≤ D₀ * Real.sqrt (2 + ((m - n : ℕ) : ℝ)) := by
    convert (hnorm n (by omega) m hnm).2.1 using 1; rfl
  have hGu : G * ‖u₈‖ ≤ C * s := by
    calc
      _ ≤ G * (D₀ * (K * s)) :=
        mul_le_mul_of_nonneg_left (hu₈.trans (mul_le_mul_of_nonneg_left hh hD₀.le)) hG.le
      _ = G * (D₀ * K) * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCG hs₀.le
  have hV := hvar n (by omega) m hnm hW hN hr (x := x) (q := 8) hs hL hb hx hd
    hR hn' hscale hρ hh hI
  have hV' (a a' : Edge U) (he : edgeDirection a = edgeDirection a')
      (hdist : lInfinityDist (edgeBase a) (edgeBase a') ≤ 2 * R + 1)
      (H : Ω → EdgeField U) (hH : H = (fun ω => t • (s⁻¹ • f ω)) ∨ H = (fun ω => t • j ω)) :
      MemLp (fun ω => H ω a - H ω a') 8 (law D) ∧
      lpNorm (fun ω => H ω a - H ω a') 8 (law D) ≤ A / s ^ 8 := by
    convert (hV H hH).1 a a' he hdist using 1 <;> rfl
  have hA₈ : A / s ^ 8 ≤ C * s⁻¹ ^ 8 := by
    rw [inv_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hCA (by positivity)
  have hA₅ : A / s ^ 8 ≤ C * s⁻¹ ^ 5 := by
    rw [inv_pow, ← div_eq_mul_inv]
    exact div_le_div₀ hC.le hCA (by positivity) (pow_le_pow_right₀ hs (by decide))
  have hconst (a : Edge U) : |e a| ≤ 1 := by cases a <;> simp [e]
  have hsame (a a' : Edge U) (he : edgeDirection a = edgeDirection a') : e a = e a' := by
    have he' (c : Edge U) : e c = (![1, 0] : Fin 2 → ℝ) (edgeDirection c) := by cases c <;> rfl
    rw [he' a, he' a', he]
  rcases hFJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro a
      refine ⟨memLp_const _, ?_⟩
      rw [lpNorm_const (by norm_num) (by exact NeZero.ne _),
        probReal_univ, Real.one_rpow, mul_one, edgeField_smul_apply, Real.norm_eq_abs,
        abs_mul, abs_of_pos ht, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left ((hconst a).trans hC₁) ht.le
    · intro a
      obtain ⟨_, _, hj, hj'⟩ := lpNorm_cutoff_trial_le hu U hb hμ hI a
      have hj₈ : MemLp (fun ω => t * j ω a) 8 (law D) ∧
          lpNorm (fun ω => t * j ω a) 8 (law D) ≤ C * Real.sqrt s := by
        refine ⟨hj.const_mul t, ?_⟩
        change lpNorm (t • (fun ω => j ω a)) 8 (law D) ≤ _
        rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_pos ht]
        refine (mul_le_mul_of_nonneg_left (hj'.trans hGu) ht.le).trans_eq ?_
        have he : t * s = Real.sqrt s := by
          rw [show t = (Real.sqrt s)⁻¹ from rfl, ← div_eq_inv_mul, div_eq_iff (by positivity),
            ← pow_two, Real.sq_sqrt hs₀.le]
        rw [mul_left_comm, he]
      have ht' := lower_moment_le (by norm_num : (4 : ℝ≥0∞) ≤ 8) hj₈ le_rfl
      rw [toReal_eLpNorm ht'.1.1] at ht'
      exact ht'
    · intro a a' he _
      simp only [hsame a a' he, edgeField_smul_apply, sub_self]
      refine ⟨MemLp.zero, ?_⟩
      change (eLpNorm (0 : Ω → ℝ) 4 (law D)).toReal ≤ _
      rw [eLpNorm_zero, ENNReal.toReal_zero]
      positivity
    · intro a a' he hdist
      exact lower_moment_le (by norm_num : (2 : ℝ≥0∞) ≤ 8)
        (hV' a a' he (hdist.trans (by linarith only [hR])) _ (Or.inr rfl)) hA₅
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro a
      obtain ⟨hf, hf', _⟩ := lpNorm_cutoff_trial_le hu U hb hμ hI a
      refine ⟨(hf.const_mul s⁻¹).const_mul t, ?_⟩
      change lpNorm (t • (s⁻¹ • (fun ω => f ω a))) 8 (law D) ≤ _
      rw [lpNorm_const_smul, lpNorm_const_smul, coe_nnnorm, coe_nnnorm, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos ht, abs_of_pos (by positivity : 0 < s⁻¹), div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_left _ ht.le
      rw [← div_eq_inv_mul, div_le_iff₀ hs₀]
      exact hf'.trans hGu
    · intro a
      refine ⟨memLp_const _, ?_⟩
      rw [lpNorm_const (by norm_num) (by exact NeZero.ne _),
        probReal_univ, Real.one_rpow, mul_one, edgeField_smul_apply, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm C]
      exact mul_le_mul_of_nonneg_left ((hconst a).trans hC₁) (Real.sqrt_nonneg _)
    · intro a a' he hdist
      exact lower_moment_le (by norm_num : (4 : ℝ≥0∞) ≤ 8)
        (hV' a a' he hdist _ (Or.inl rfl)) hA₈
    · intro a a' he _
      simp only [hsame a a' he, edgeField_smul_apply, sub_self]
      refine ⟨MemLp.zero, ?_⟩
      change (eLpNorm (0 : Ω → ℝ) 2 (law D)).toReal ≤ _
      rw [eLpNorm_zero, ENNReal.toReal_zero]
      positivity

/-- Control of both interval indices by the largest scale. -/
theorem planar_trial_index_bounds {n m l : ℕ} {s C : ℝ}
    (hnm : n ≤ m) (hml : m ≤ l) (hs : 1 ≤ s) (hC : 0 < C)
    (hl : (l : ℝ) + 1 ≤ C * s ^ 2) :
    (n : ℝ) + 1 ≤ (C + 2) * s ^ 2 ∧
      Real.sqrt (2 + ((m - n : ℕ) : ℝ)) ≤ (C + 2) * s := by
  have hnl : (n : ℝ) ≤ l := by exact_mod_cast hnm.trans hml
  have hmn : ((m - n : ℕ) : ℝ) ≤ l := by exact_mod_cast (Nat.sub_le m n).trans hml
  have hs₂ : 1 ≤ s ^ 2 := one_le_pow₀ hs
  refine ⟨by linarith only [hnl, hl, hs₂], (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩⟩
  rw [mul_pow]
  exact le_trans (by linarith only [hmn, hl, hs₂] :
      2 + ((m - n : ℕ) : ℝ) ≤ (C + 2) * s ^ 2)
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C]) (sq_nonneg _))

end
end SquareIce.FiniteCell.ShortInterval
