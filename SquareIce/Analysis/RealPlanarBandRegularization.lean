import SquareIce.Components.BandMoments
import SquareIce.Components.RealPlanarRadiusMasking
import SquareIce.InfiniteVolume.PhaseFaceGradient

/-! # Local averaging of the bands of filled planar components -/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open SquareIce.Components InfiniteVolume PhaseAugmented
open ComponentBandBridge ComponentBandBridge.RealPlanarRadiusCutoff

private theorem fourth_translate_sub_le
    (D : StationaryModel) (V : AugmentedCutoffSpectral.H D)
    (hV : MemLp (fun b => V b) 4 (law D)) (z : Lattice) {M : ℝ}
    (hM : (∫ b, ‖V b‖ ^ 4 ∂law D) ≤ M) :
    MemLp (fun b => (translateLp D 2 z V - V) b) 4 (law D) ∧
      (∫ b, ‖(translateLp D 2 z V - V) b‖ ^ 4 ∂law D) ≤ 16 * M := by
  let W := translateLp D 2 z V
  have hW : MemLp (fun b => W b) 4 (law D) :=
    MemLp.ae_eq (coeFn_translateLp D 2 z V).symm
      (hV.comp_measurePreserving (measurePreserving_augTranslate D z))
  have hsub := Lp.coeFn_sub W V
  have h₁ : Integrable (fun b => ‖V b‖ ^ 4) (law D) := hV.integrable_norm_pow' (p := 4)
  have h₂ : Integrable (fun b => ‖W b‖ ^ 4) (law D) := hW.integrable_norm_pow' (p := 4)
  have htr : (∫ b, ‖W b‖ ^ 4 ∂law D) = ∫ b, ‖V b‖ ^ 4 ∂law D := by
    calc
      _ = ∫ b, ‖V (augTranslateEquiv z b)‖ ^ 4 ∂law D :=
        integral_congr_ae ((coeFn_translateLp D 2 z V).fun_comp (fun v => ‖v‖ ^ 4))
      _ = _ := MeasurePreserving.integral_comp' (f := augTranslateEquiv z)
        (measurePreserving_augTranslate D z) (fun b => ‖V b‖ ^ 4)
  refine ⟨MemLp.ae_eq hsub.symm (hW.sub hV), ?_⟩
  calc
    _ = ∫ b, ‖W b - V b‖ ^ 4 ∂law D :=
      integral_congr_ae (hsub.fun_comp (fun v => ‖v‖ ^ 4))
    _ ≤ ∫ b, 8 * (‖W b‖ ^ 4 + ‖V b‖ ^ 4) ∂law D := by
      apply integral_mono ((hW.sub hV).integrable_norm_pow' (p := 4))
        ((h₂.add h₁).const_mul 8)
      intro b
      change ‖W b - V b‖ ^ 4 ≤ _
      have h := add_pow_le (norm_nonneg (W b)) (norm_nonneg (V b)) 4
      norm_num at h
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (W b) (V b)) 4).trans h
    _ ≤ _ := by
      rw [integral_const_mul, integral_add h₂ h₁, htr]
      linarith

theorem memLp_planarDyadicObservable (D : StationaryModel) (j : ℕ) (p : ℝ≥0∞) :
    MemLp (fun b => (planarDyadicObservable D j) b) p (law D) := by
  let G := phaseField _ _ (planarDyadicRadius_preimage_subset j)
  have hcoe := AugmentedCutoffSpectral.translateLp_fieldObservable D G 0
  rw [translateLp_zero] at hcoe
  apply MemLp.of_bound (Lp.aestronglyMeasurable _) G.bound
  filter_upwards [hcoe] with b hb
  change ‖(AugmentedCutoffSpectral.fieldObservable D G) b‖ ≤ G.bound
  rw [hb, Complex.norm_real]
  exact G.norm_le b.2 b.1 0

/-- A uniform fourth-moment bound for the original band transfers to the
phase-augmented observable. -/
theorem planarDyadicObservable_fourth_le
    (D : StationaryModel) (j : ℕ) {C : ℝ}
    (hband : ∀ x : Lattice, (∫ ω, |cylinder (Ioc ((2 : ℝ) ^ j) (2 ^ (j + 1)))
      (RealRadiusCutoff.candidates ⌈(2 : ℝ) ^ (j + 1)⌉₊ x) x ω| ^ 4 ∂D.π) ≤ C) :
    (∫ b, ‖(planarDyadicObservable D j) b‖ ^ 4 ∂law D) ≤ C := by
  let f (ω : Environment) (x : Lattice) :=
    cylinder (Ioc ((2 : ℝ) ^ j) (2 ^ (j + 1)))
      (RealRadiusCutoff.candidates ⌈(2 : ℝ) ^ (j + 1)⌉₊ x) x ω
  have he := translateLp_planarObservable D (planarDyadicRadius_preimage_subset j) 0
  rw [translateLp_zero] at he
  let g (b : PhaseAugmented.Ω) :=
    |f (translate (phaseAnchor b.2) b.1) (0 - phaseAnchor b.2)| ^ 4
  have hg : (fun b => ‖(planarDyadicObservable D j) b‖ ^ 4) =ᵐ[law D] g := by
    filter_upwards [he] with b hb
    change (planarDyadicObservable D j) b = _ at hb
    rw [hb, Complex.norm_real, Real.norm_eq_abs]
  have hi := ((memLp_planarDyadicObservable D j 4).integrable_norm_pow' (p := 4)).congr hg
  rw [integral_congr_ae hg, integral_prod_symm _ hi]
  calc
    _ ≤ ∫ _s : Phase, C ∂phaseLaw := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => by positivity)
        (integrable_const _)
      apply ae_of_all
      intro σ
      change (∫ ω, |f (translate (phaseAnchor σ) ω) (0 - phaseAnchor σ)| ^ 4 ∂D.π) ≤ _
      exact (MeasurePreserving.integral_comp' (f := translateEquiv (phaseAnchor σ))
        (D.stationary (phaseAnchor σ)) (fun ω => |f ω (0 - phaseAnchor σ)| ^ 4)).trans_le
        (hband _)
    _ = C := by simp

private theorem bandJ_two_pow {n m : ℕ} (hnm : n ≤ m) :
    BandMoments.bandJ ((2 : ℝ) ^ n) (2 ^ m) = 2 + (m - n) := by
  have hp : (2 : ℝ) ^ m / 2 ^ n = 2 ^ (m - n) := by
    have he : (2 : ℝ) ^ m = 2 ^ (m - n) * 2 ^ n := by
      nth_rw 1 [show m = m - n + n by omega, pow_add]
    rw [he, mul_div_cancel_right₀ _ (by positivity)]
  unfold BandMoments.bandJ
  rw [hp, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  simp

/-- The fourth moments stated for real radius intervals give uniform
fourth moments for the stationary dyadic observables. -/
theorem exists_uniform_planarDyadicObservable_fourth
    (D : StationaryModel) (C : ℝ) (hC : 0 < C)
    (hband : ∀ (r R : ℝ), 1 ≤ r → r ≤ R → ∀ x : Lattice,
      (∫ ω, |cylinder (Ioc r R) (RealRadiusCutoff.candidates ⌈R⌉₊ x) x ω| ^ 4 ∂D.π) ≤
        C * (BandMoments.bandJ r R : ℝ) ^ 2) :
    ∃ M > (0 : ℝ), ∀ j, (∫ b, ‖(planarDyadicObservable D j) b‖ ^ 4 ∂law D) ≤ M := by
  refine ⟨9 * C, by positivity, fun j => ?_⟩
  apply planarDyadicObservable_fourth_le D j
  intro x
  have h₁ : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have h₂ : (2 : ℝ) ^ j ≤ 2 ^ (j + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hj : BandMoments.bandJ ((2 : ℝ) ^ j) (2 ^ (j + 1)) = 3 := by
    rw [bandJ_two_pow (Nat.le_succ j)]
    omega
  have h := hband _ _ h₁ h₂ x
  rw [hj] at h
  norm_num at h
  simpa only [mul_comm] using h

/-- The radius-interval second moment passes to the augmented law with
linear dependence on the number of dyadic bands. -/
theorem norm_planarInterval_sq_le_of_band_second_moment (D : StationaryModel)
    {C : ℝ}
    (hband : ∀ (r R : ℝ), 1 ≤ r → r ≤ R → ∀ x : Lattice,
      (∫ ω, |cylinder (Ioc r R) (RealRadiusCutoff.candidates ⌈R⌉₊ x) x ω| ^ 2 ∂D.π) ≤
        C * (BandMoments.bandJ r R : ℝ))
    {n m : ℕ} (hnm : n ≤ m) :
    ‖planarObservable D (Ioc ((2 : ℝ) ^ n) (2 ^ m)) ⌈(2 : ℝ) ^ m⌉₊
      (by rw [preimage_add_two_Ioc]
          intro r hr
          exact (mem_Ioc.mp hr).2.trans (by linarith [Nat.le_ceil ((2 : ℝ) ^ m)]))‖ ^ 2 ≤
        C * ((2 + (m - n) : ℕ) : ℝ) := by
  have hM : (2 : ℝ) ^ m - 2 ≤ (⌈(2 : ℝ) ^ m⌉₊ : ℝ) + 1 :=
    by linarith [Nat.le_ceil ((2 : ℝ) ^ m)]
  rw [planarObservable_Ioc_eq D _ _ _ hM]
  apply RealRadiusCutoffSpectral.norm_observable_sq_le_of_integral_le D _
  intro x
  have hb := hband ((2 : ℝ) ^ n) (2 ^ m) (one_le_pow₀ (by norm_num))
    (pow_le_pow_right₀ (by norm_num) hnm) x
  simp only [cylinder_Ioc_eq_dual, sq_abs, bandJ_two_pow hnm] at hb
  exact hb

/-- The summable local averaging estimate for the actual planar-radius
bands on the augmented law. The moment bound is at the origin. -/
theorem exists_norm_planarAverages_sub_le_of_uniform_fourth
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (a : ℕ) (ha : 1 ≤ a) (hpower : 8 ≤ (a : ℝ) * S.beta)
    (K : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ) (N₀ : ℕ)
    (hη : ∀ j ≥ N₀, ∀ z ∈ K j, 0 ≤ η j z)
    (hsum : ∀ j ≥ N₀, ∑ z ∈ K j, η j z = 1)
    (hsupport : ∀ j ≥ N₀, ∀ z ∈ K j,
      z ∈ centeredFaceBox 0 ⌊(2 : ℝ) ^ j / ((j : ℝ) + 1) ^ a⌋₊)
    {C₄ : ℝ} (hC₄ : 0 < C₄)
    (hfour : ∀ j ≥ N₀, (∫ b, ‖(planarDyadicObservable D j) b‖ ^ 4 ∂law D) ≤ C₄) :
    ∃ C > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ m ≥ n,
      ∀ (M : ℕ) (hM : (2 : ℝ) ^ m - 2 ≤ (M : ℝ) + 1),
      ‖(∑ j ∈ Finset.Ico n m, ∑ z ∈ K j, η j z • translateLp D 2 z
          (planarDyadicObservable D j)) -
        planarObservable D (Ioc ((2 : ℝ) ^ n) (2 ^ m)) M
          (by rw [preimage_add_two_Ioc]; exact fun _ h => (mem_Ioc.mp h).2.trans hM)‖ ≤
        C / (n : ℝ) := by
  let F (j : ℕ) (ω : Environment) (z : Lattice) : ℝ :=
    cylinder (Ioc ((2 : ℝ) ^ j) (2 ^ (j + 1)))
      (RealRadiusCutoff.candidates ⌈(2 : ℝ) ^ (j + 1)⌉₊ z) z ω
  have hfield (j : ℕ) (z : Lattice) :
      translateLp D 2 z (planarDyadicObservable D j) =ᵐ[law D]
        fun b => (F j (translate (phaseAnchor b.2) b.1) (z - phaseAnchor b.2) : ℂ) :=
    translateLp_planarObservable D (planarDyadicRadius_preimage_subset j) z
  have herror := exists_norm_planarAverages_sub_le_of_masked_height S a ha hpower K η N₀
    F (planarDyadicObservable D) hη hsum hsupport hfield (by
      intro j
      filter_upwards [ae_forall_finiteComponentAt_phase D (ae_finiteComponentAt_of_source S)]
        with b hb
      refine fun {_ _} hvw hv => ?_
      have h := cylinder_sub_eq_masked_height _ (planarDyadicRadius_preimage_subset j) hvw hv hb
      split_ifs at h ⊢ <;> exact h) (show 0 < 16 * C₄ by positivity) (by
      intro j hj z _
      exact fourth_translate_sub_le D _ (memLp_planarDyadicObservable D j 4) z (hfour j hj))
  obtain ⟨C, hC, N, hN, h⟩ := herror
  refine ⟨C, hC, N, hN, fun n hn m hm M hM => ?_⟩
  rw [← sum_planarDyadicObservable_eq_Ioc D hm hM]
  exact h n hn m hm

end SquareIce.Analysis.RealPlanarRadiusSpectral

namespace SquareIce.Analysis.RealRadiusCutoffSpectral

open InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent
open PhaseAugmented.StreamResolvent.O2ForwardProjection

noncomputable section

/-- The bound after replacing the stream by an L² approximation, for the
two actual projected currents. -/
theorem transverseEnergy_bounds_of_L2_approximation (D : StationaryModel)
    (u v : phaseH D) {ε : ℝ} (hclose : ‖u - v‖ ≤ ε) :
    transverseEnergy D u / 2 - 8 * ε ^ 2 ≤ transverseEnergy D v ∧
      transverseEnergy D v ≤ 2 * transverseEnergy D u + 16 * ε ^ 2 := by
  let A : phaseH D →L[ℂ] PiLp 2 (fun _ : Fin 2 => phaseH D) :=
    (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![0, ContinuousLinearMap.id ℂ _ + phaseTranslate D (-step 0)])
  let B : phaseH D →L[ℂ] PiLp 2 (fun _ : Fin 2 => phaseH D) :=
    (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![-ContinuousLinearMap.id ℂ _ - phaseTranslate D (-step 1), 0])
  have hA (w : phaseH D) : A w = streamCurrentOne D w := by
    ext i
    fin_cases i <;> rfl
  have hB (w : phaseH D) : B w = streamCurrentTwo D w := by
    ext i
    fin_cases i <;> rfl
  let W := (forwardGradient D).range.topologicalClosure
  let P := W.starProjection.comp A
  let Q := W.starProjection.comp B
  have hP : ‖P‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    change ‖W.starProjection (A w)‖ ≤ 2 * ‖w‖
    refine (W.norm_starProjection_apply_le _).trans ?_
    rw [hA, PiLp.norm_eq_of_L2, Fin.sum_univ_two,
      streamCurrentOne_zero, streamCurrentOne_one]
    simp only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      zero_add, Real.sqrt_sq (norm_nonneg _)]
    calc
      _ ≤ ‖w‖ + ‖phaseTranslate D (-step 0) w‖ := norm_add_le _ _
      _ = 2 * ‖w‖ := by simp [phaseTranslate, two_mul]
  have hQ : ‖Q‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    change ‖W.starProjection (B w)‖ ≤ 2 * ‖w‖
    refine (W.norm_starProjection_apply_le _).trans ?_
    rw [hB, PiLp.norm_eq_of_L2, Fin.sum_univ_two,
      streamCurrentTwo_zero, streamCurrentTwo_one]
    simp only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      add_zero, Real.sqrt_sq (norm_nonneg _)]
    calc
      _ ≤ ‖-w‖ + ‖phaseTranslate D (-step 1) w‖ := norm_sub_le _ _
      _ = 2 * ‖w‖ := by simp [phaseTranslate, two_mul]
  have he (w : phaseH D) : ‖P w‖ ^ 2 + ‖Q w‖ ^ 2 = transverseEnergy D w := by
    change ‖W.starProjection (A w)‖ ^ 2 + ‖W.starProjection (B w)‖ ^ 2 = _
    rw [hA, hB]
    rfl
  have hsum : ‖P‖ ^ 2 + ‖Q‖ ^ 2 ≤ 8 := by
    calc
      _ ≤ 2 ^ 2 + 2 ^ 2 := add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) hP _) (pow_le_pow_left₀ (norm_nonneg _) hQ _)
      _ = _ := by norm_num
  have herr := mul_le_mul_of_nonneg_right hsum (sq_nonneg ε)
  obtain ⟨hl, hu⟩ := Analysis.transverseEnergy_bounds_of_approximation P Q u v hclose
  rw [he u, he v] at hl hu
  exact ⟨by linarith, by linarith⟩

theorem transverseEnergy_le_sixteen_norm_sq (D : StationaryModel) (v : phaseH D) :
    transverseEnergy D v ≤ 16 * ‖v‖ ^ 2 := by
  have hz₁ : streamCurrentOne D 0 = 0 := by
    ext i
    fin_cases i <;> simp
  have hz₂ : streamCurrentTwo D 0 = 0 := by
    ext i
    fin_cases i <;> simp
  have hz : transverseEnergy D 0 = 0 := by simp [transverseEnergy, hz₁, hz₂]
  simpa only [hz, mul_zero, zero_add] using
    (transverseEnergy_bounds_of_L2_approximation D 0 v (ε := ‖v‖) (by simp)).2

end
end SquareIce.Analysis.RealRadiusCutoffSpectral

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open SquareIce.Components InfiniteVolume PhaseAugmented
open ComponentBandBridge ComponentBandBridge.RealPlanarRadiusCutoff
open RealRadiusCutoffSpectral

/-- The projected energy of the actual averaged field is bounded above
by a constant times one plus the number of dyadic bands. -/
theorem exists_transverseEnergy_planarAverages_le_of_band_moments
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (a : ℕ) (ha : 1 ≤ a) (hpower : 8 ≤ (a : ℝ) * S.beta)
    (K : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ) (N₀ : ℕ)
    (hη : ∀ j ≥ N₀, ∀ z ∈ K j, 0 ≤ η j z)
    (hsum : ∀ j ≥ N₀, ∑ z ∈ K j, η j z = 1)
    (hsupport : ∀ j ≥ N₀, ∀ z ∈ K j,
      z ∈ centeredFaceBox 0 ⌊(2 : ℝ) ^ j / ((j : ℝ) + 1) ^ a⌋₊)
    {C₂ C₄ : ℝ} (hC₂ : 0 < C₂) (hC₄ : 0 < C₄)
    (h₂ : ∀ (r R : ℝ), 1 ≤ r → r ≤ R → ∀ x : Lattice,
      (∫ ω, |cylinder (Ioc r R) (RealRadiusCutoff.candidates ⌈R⌉₊ x) x ω| ^ 2 ∂D.π) ≤
        C₂ * (BandMoments.bandJ r R : ℝ))
    (h₄ : ∀ (r R : ℝ), 1 ≤ r → r ≤ R → ∀ x : Lattice,
      (∫ ω, |cylinder (Ioc r R) (RealRadiusCutoff.candidates ⌈R⌉₊ x) x ω| ^ 4 ∂D.π) ≤
        C₄ * (BandMoments.bandJ r R : ℝ) ^ 2) :
    ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n,
      transverseEnergy D (∑ j ∈ Finset.Ico n m, ∑ z ∈ K j,
        η j z • translateLp D 2 z (planarDyadicObservable D j)) ≤
        C * ((1 + (m - n) : ℕ) : ℝ) := by
  obtain ⟨B, hB, hfour⟩ := exists_uniform_planarDyadicObservable_fourth D C₄ hC₄ h₄
  obtain ⟨A, hA, N, hN, herror⟩ := exists_norm_planarAverages_sub_le_of_uniform_fourth
    S a ha hpower K η N₀ hη hsum hsupport hB (fun j _ => hfour j)
  refine ⟨64 * C₂ + 16 * A ^ 2, by positivity, N, fun n hn m hm => ?_⟩
  let M := ⌈(2 : ℝ) ^ m⌉₊
  have hM : (2 : ℝ) ^ m - 2 ≤ (M : ℝ) + 1 := by
    dsimp only [M]
    linarith [Nat.le_ceil ((2 : ℝ) ^ m)]
  let u := planarObservable D (Ioc ((2 : ℝ) ^ n) (2 ^ m)) M
    (by rw [preimage_add_two_Ioc]; exact fun _ ht => (mem_Ioc.mp ht).2.trans hM)
  let v := ∑ j ∈ Finset.Ico n m, ∑ z ∈ K j,
    η j z • translateLp D 2 z (planarDyadicObservable D j)
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (hN.trans_le hn)
  have hclose : ‖u - v‖ ≤ A := by
    rw [norm_sub_rev]
    exact (herror n hn m hm M hM).trans (div_le_self hA.le hn₁)
  have hE := (transverseEnergy_bounds_of_L2_approximation D u v hclose).2
  have hu : ‖u‖ ^ 2 ≤ C₂ * ((2 + (m - n) : ℕ) : ℝ) :=
    norm_planarInterval_sq_le_of_band_second_moment D h₂ hm
  have hEu := transverseEnergy_le_sixteen_norm_sq D u
  change transverseEnergy D v ≤ _
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hu ⊢
  have hd : 0 ≤ ((m - n : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith only [hE, hEu, hu, mul_nonneg hC₂.le hd, mul_nonneg (sq_nonneg A) hd]

end SquareIce.Analysis.RealPlanarRadiusSpectral
