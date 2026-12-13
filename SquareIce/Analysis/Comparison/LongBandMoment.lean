import SquareIce.Analysis.Circuits.CircuitProbability
import SquareIce.Analysis.Circuits.CircuitMoment
import SquareIce.Analysis.Comparison.LongTransverseEnergy
import SquareIce.Analysis.Comparison.CellScaleIteration
import SquareIce.Components.Radius.PlanarRadiusBandMoments

/-! # Logarithmic second moment of a planar radius interval -/

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators InnerProductSpace InnerProduct

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open SquareIce.Components InfiniteVolume PhaseAugmented ComponentBandBridge
open ComponentNormalized CompatibleO1.CoherentConsumer
open RealPlanarRadiusCutoff RealRadiusCutoffSpectral
open CumulativePhysicalOrthogonality
open SquareIce.FiniteCell.ShortInterval
open O2NativeCelwideFixedRatioSecondMoment O2NativeCelwideFixedRatioProbability

noncomputable section

theorem planar_band_count_le {r R : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R) :
    (BandMoments.bandJ r R : ℝ) ≤ (3 + (Real.log 2)⁻¹) * (1 + Real.log (R / r)) := by
  have h₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have h := Real.log_nonneg ((one_le_div (zero_lt_one.trans_le hr)).2 hrR)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 (R / r) by
    rw [Real.logb]; positivity)
  rw [Real.logb, div_eq_mul_inv] at hceil
  rw [BandMoments.bandJ, Nat.cast_add, Real.logb]
  norm_num
  rw [div_eq_mul_inv (Real.log (R / r))]
  linarith only [hceil, h, inv_nonneg.mpr h₂.le]

private theorem norm_sum_dyadic_sq (D : StationaryModel) (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) (s : Finset ℕ) :
    ‖∑ q ∈ s, dyadicObservable D hf q‖ ^ 2 = ∑ q ∈ s, ‖dyadicObservable D hf q‖ ^ 2 := by
  classical
  have horth {i j : ℕ} (hij : i ≠ j) :
      ⟪dyadicObservable D hf i, dyadicObservable D hf j⟫_ℂ = 0 := by
    let M := ⌈max (2 * dyadicScale i) (2 * dyadicScale j)⌉₊
    have hM₀ : 2 * dyadicScale i ≤ (M : ℝ) + 1 := by
      dsimp only [M]
      linarith [le_max_left (2 * dyadicScale i) (2 * dyadicScale j),
        Nat.le_ceil (max (2 * dyadicScale i) (2 * dyadicScale j))]
    have hM₁ : 2 * dyadicScale j ≤ (M : ℝ) + 1 := by
      dsimp only [M]
      linarith [le_max_right (2 * dyadicScale i) (2 * dyadicScale j),
        Nat.le_ceil (max (2 * dyadicScale i) (2 * dyadicScale j))]
    have hd : Disjoint (Ioc (dyadicScale i) (2 * dyadicScale i))
        (Ioc (dyadicScale j) (2 * dyadicScale j)) := by
      rw [two_mul_dyadicScale_eq_succ, two_mul_dyadicScale_eq_succ]
      rcases lt_or_gt_of_ne hij with h | h
      · exact Ioc_disjoint_Ioc_of_le (strictMono_dyadicScale.monotone h)
      · exact (Ioc_disjoint_Ioc_of_le (strictMono_dyadicScale.monotone h)).symm
    have h := inner_translate_eq_zero_of_disjoint S hf
      (fun _ h => (mem_Ioc.mp h).2.trans hM₀) (fun _ h => (mem_Ioc.mp h).2.trans hM₁) hd 0 0
    simpa only [translateLp_zero, observable_Ioc_dyadicScale_eq D hf i M hM₀,
      observable_Ioc_dyadicScale_eq D hf j M hM₁] using h
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [pow_two]
    apply norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro j hj
    exact horth (by intro e; subst j; exact ha hj)

private theorem norm_dyadic_sq_phase_average (D : StationaryModel)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) (q : ℕ) :
    ‖dyadicObservable D hf q‖ ^ 2 = ∫ σ,
      ∫ ω, (AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hf q)
        (0 - phaseAnchor σ) ω) ^ 2 ∂D.π ∂phaseLaw := by
  let M := ⌈2 * dyadicScale q⌉₊
  have hM : 2 * dyadicScale q ≤ (M : ℝ) + 1 := by
    dsimp only [M]
    linarith [Nat.le_ceil (2 * dyadicScale q)]
  have hI : Ioc (dyadicScale q) (2 * dyadicScale q) ⊆ Iic ((M : ℝ) + 1) :=
    fun _ h => (mem_Ioc.mp h).2.trans hM
  have hObs : observable D _ M hI = dyadicObservable D hf q :=
    observable_Ioc_dyadicScale_eq D hf q M hM
  rw [← hObs]
  exact (norm_observable_sq_eq_integral D hI).trans (by
    simp only [RealRadiusCutoff.value_Ioc_dyadicScale_eq D hf q M hM])

private theorem ratio128_moment_le_sum (D : StationaryModel) (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (P : OppositeCircuitBound D) (k : ℕ) (hk : 5 ≤ k) :
    4 * P.mass.toReal ^ 2 ≤ ∑ q ∈ Finset.Ico k (k + 7), ‖dyadicObservable D hf q‖ ^ 2 := by
  simp_rw [norm_dyadic_sq_phase_average D hf]
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  calc
    _ = ∫ _ : Phase, (4 * P.mass.toReal ^ 2 : ℝ) ∂phaseLaw := by simp
    _ ≤ _ := by
      apply integral_mono (integrable_const _) Integrable.of_finite
      intro σ
      let z := 0 - phaseAnchor σ
      have hA : 4 ≤ 2 * ratio128Scale k := by
        have := sixteen_le_ratio128Scale k hk
        omega
      have hmass : P.mass.toReal ^ 2 ≤
          D.π.real (actualFixedRatioTwoOrientationCircuitEvent z (ratio128Scale k)) := by
        rw [← ENNReal.toReal_pow]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (P.mass_sq_le z _ hA)
      refine ((mul_le_mul_of_nonneg_left hmass (by norm_num : (0 : ℝ) ≤ 4)).trans
        (four_mul_measureReal_le_sum_integral_ratio128_physical hf k hk z)).trans_eq ?_
      apply Finset.sum_congr rfl
      intro q _
      exact (coherent_integral_originalSecondMoment_eq_physical S hf q z).symm

/-- The complete ratio-128 intervals contained in the actual planar radius
interval give a logarithmic lower bound on its squared L² norm. -/
theorem planarInterval_norm_sq_log_lower {D : StationaryModel}
    (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (P : OppositeCircuitBound D) {n m M : ℕ} (hn : 5 ≤ n) (hnm : n < m)
    (hM : (2 : ℝ) ^ m - 2 ≤ (M : ℝ) + 1) :
    let c := 4 * P.mass.toReal ^ 2
    c / Real.log 128 * Real.log ((2 : ℝ) ^ m / 2 ^ n) - c ≤
      ‖planarObservable D (Ioc ((2 : ℝ) ^ n) (2 ^ m)) M
        (by rw [preimage_add_two_Ioc]; exact fun _ h => (mem_Ioc.mp h).2.trans hM)‖ ^ 2 := by
  dsimp only
  let c := 4 * P.mass.toReal ^ 2
  let N := (m - (n + 1)) / 7
  have hN : n + 1 + 7 * N ≤ m := by
    have hdiv := Nat.div_add_mod (m - (n + 1)) 7
    dsimp only [N]
    omega
  have hcount : ((m - n : ℕ) : ℝ) ≤ 7 * (N : ℝ) + 7 := by
    have hdiv := Nat.div_add_mod (m - (n + 1)) 7
    have hrem := Nat.mod_lt (m - (n + 1)) (by norm_num : 0 < (7 : ℕ))
    have hg : m - n ≤ 7 * N + 7 := by
      dsimp only [N]
      omega
    exact_mod_cast hg
  have hsum (j : ℕ) : (j : ℝ) * c ≤
      ∑ q ∈ Finset.Ico (n + 1) (n + 1 + 7 * j), ‖dyadicObservable D hf q‖ ^ 2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have he : n + 1 + 7 * (j + 1) = (n + 1 + 7 * j) + 7 := by omega
      rw [he, ← Finset.sum_Ico_consecutive _ (show n + 1 ≤ n + 1 + 7 * j by omega)
        (Nat.le_add_right (n + 1 + 7 * j) 7)]
      have hb := ratio128_moment_le_sum D S hf P (n + 1 + 7 * j) (by omega)
      simpa only [Nat.cast_succ, add_mul, one_mul] using add_le_add ih hb
  have hsubset : Finset.Ico (n + 1) (n + 1 + 7 * N) ⊆ Finset.Ico (n + 1) m := by
    intro j hj
    obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp hj
    exact Finset.mem_Ico.mpr ⟨ha, hb.trans_le hN⟩
  have hraw := (hsum N).trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun j _ _ => sq_nonneg ‖dyadicObservable D hf j‖))
  rw [← norm_sum_dyadic_sq D S hf] at hraw
  have hscale : dyadicScale m ≤ (2 : ℝ) ^ m - 2 := by
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 2 ≤ m by omega)
    unfold dyadicScale
    linarith
  have hI : Ioc (dyadicScale (n + 1)) (dyadicScale m) ⊆
      Ioc ((2 : ℝ) ^ n - 2) (2 ^ m - 2) := by
    intro t ht
    obtain ⟨ht₁, ht₂⟩ := mem_Ioc.mp ht
    rw [dyadicScale_succ] at ht₁
    exact mem_Ioc.mpr ⟨by linarith, ht₂.trans hscale⟩
  rw [sum_dyadicObservable_eq_Ioc D hf (by omega : n + 1 ≤ m) (hscale.trans hM)] at hraw
  rw [planarObservable_Ioc_eq D _ _ _ hM]
  have hmono := norm_observable_sq_le_of_subset S hf
    (fun _ h => (mem_Ioc.mp h).2.trans (hscale.trans hM))
    (fun _ h => (mem_Ioc.mp h).2.trans hM) hI
  have hlog : Real.log ((2 : ℝ) ^ m / 2 ^ n) =
      ((m - n : ℕ) : ℝ) * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_sub hnm.le]
    ring
  have h128 : Real.log 128 = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
    norm_num
  have hlg := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  change c / Real.log 128 * Real.log ((2 : ℝ) ^ m / 2 ^ n) - c ≤ _
  rw [hlog, h128]
  calc
    _ = (((m - n : ℕ) : ℝ) / 7 - 1) * c := by field_simp [hlg]
    _ ≤ (N : ℝ) * c := mul_le_mul_of_nonneg_right (by linarith only [hcount]) (by positivity)
    _ ≤ _ := hraw.trans hmono

/-- The transverse energy of the locally averaged planar bands is comparable
to the logarithmic length of a long interval after the intermediate cutoff. -/
theorem exists_transverseEnergy_planarAverages_log_comparison
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : TorusLimit.O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (P : OppositeCircuitBound D)
    (a : ℕ) (ha : 1 ≤ a) (hpower : 8 ≤ (a : ℝ) * S.beta)
    (K : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ) (N₀ : ℕ)
    (hη : ∀ j ≥ N₀, ∀ z ∈ K j, 0 ≤ η j z)
    (hsum : ∀ j ≥ N₀, ∑ z ∈ K j, η j z = 1)
    (hsupport : ∀ j ≥ N₀, ∀ z ∈ K j,
      z ∈ centeredFaceBox 0 ⌊(2 : ℝ) ^ j / ((j : ℝ) + 1) ^ a⌋₊) :
    ∃ c C H : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ H ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n, ∀ h ≥ H,
      h / 2 ≤ Real.log ((2 : ℝ) ^ m / 2 ^ n) → Real.log ((2 : ℝ) ^ m / 2 ^ n) ≤ h →
      let v := ∑ j ∈ Finset.Ico n m, ∑ z ∈ K j,
        η j z • translateLp D 2 z (planarDyadicObservable D j)
      c * h ≤ transverseEnergy D v / 2 ∧ transverseEnergy D v / 2 ≤ C * h := by
  let hf := ae_finiteComponentAt_of_source S
  obtain ⟨A, B, hA, hB, hmoment⟩ := exists_planarBand_and_cutoff_factorial_bounds D E hcross hS hf
  have h₂ (r R : ℝ) (hr : 1 ≤ r) (hR : r ≤ R) (x : Lattice) :
      (∫ ω, |cylinder (Ioc r R) (RealRadiusCutoff.candidates ⌈R⌉₊ x) x ω| ^ 2 ∂D.π) ≤
        (2 * A * B) * (BandMoments.bandJ r R : ℝ) := by
    have h := (hmoment 1 (by decide)).1 r R hr hR ⌈R⌉₊ (by linarith [Nat.le_ceil R]) x
    convert h using 1
    norm_num
    ring
  have h₄ (r R : ℝ) (hr : 1 ≤ r) (hR : r ≤ R) (x : Lattice) :
      (∫ ω, |cylinder (Ioc r R) (RealRadiusCutoff.candidates ⌈R⌉₊ x) x ω| ^ 4 ∂D.π) ≤
        (24 * A * B ^ 2) * (BandMoments.bandJ r R : ℝ) ^ 2 := by
    have h := (hmoment 2 (by decide)).1 r R hr hR ⌈R⌉₊ (by linarith [Nat.le_ceil R]) x
    convert h using 1
    norm_num
    ring
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨B₁, hB₁, hfour⟩ := exists_uniform_planarDyadicObservable_fourth D _ (by positivity) h₄
  obtain ⟨A₁, hA₁, N₁, hN₁, happrox⟩ := exists_norm_planarAverages_sub_le_of_uniform_fourth
    S a ha hpower K η N₀ hη hsum hsupport hB₁ (fun j _ => hfour j)
  obtain ⟨C₁, hC₁, N₂, hupper⟩ := exists_transverseEnergy_planarAverages_le_of_band_moments
    S a ha hpower K η N₀ hη hsum hsupport (by positivity) (by positivity) h₂ h₄
  let c₀ := 4 * P.mass.toReal ^ 2
  let b := c₀ / Real.log 128
  have hc₀ : 0 < c₀ := mul_pos (by norm_num) (sq_pos_of_pos P.mass_toReal_pos)
  have hb : 0 < b := div_pos hc₀ (Real.log_pos (by norm_num))
  have hlog₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  let H := max 1 (4 * (c₀ + 1 + 8 * A₁ ^ 2) / b)
  refine ⟨b / 8, C₁ * (1 + (Real.log 2)⁻¹) / 2, H, by positivity, by positivity,
    le_max_left _ _, max 5 (max N₁ N₂), ?_⟩
  intro n hn m hnm h hh hlo hhi v
  have hn₅ := (le_max_left _ _).trans hn
  have hn₁ := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₂ := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hh₁ : 1 ≤ h := (le_max_left _ _).trans hh
  have hnm' : n < m := by
    refine lt_of_le_of_ne hnm ?_
    intro he
    subst m
    rw [div_self (by positivity), Real.log_one] at hlo
    linarith only [hlo, hh₁]
  let M := ⌈(2 : ℝ) ^ m⌉₊
  have hM : (2 : ℝ) ^ m - 2 ≤ (M : ℝ) + 1 := by dsimp only [M]; linarith [Nat.le_ceil ((2 : ℝ) ^ m)]
  have hI : (fun r : ℝ => r + 2) ⁻¹' Ioc ((2 : ℝ) ^ n) (2 ^ m) ⊆ Iic ((M : ℝ) + 1) := by
    rw [preimage_add_two_Ioc]
    exact fun _ ht => (mem_Ioc.mp ht).2.trans hM
  let u := planarObservable D (Ioc ((2 : ℝ) ^ n) (2 ^ m)) M hI
  have hnn : 1 ≤ (n : ℝ) := by exact_mod_cast (hN₁.trans_le hn₁)
  have hclose : ‖u - v‖ ≤ A₁ := by
    rw [norm_sub_rev]
    exact (happrox n hn₁ m hnm M hM).trans (div_le_self hA₁.le hnn)
  have hnorm : b * Real.log ((2 : ℝ) ^ m / 2 ^ n) - c₀ ≤ ‖u‖ ^ 2 :=
    planarInterval_norm_sq_log_lower hS hf P hn₅ hnm' hM
  have hlow := transverseEnergy_approx_planarObservable_lower hS hf hI v hclose hnorm
  have hbudget := (div_le_iff₀ hb).1 ((le_max_right _ _).trans hh)
  have hlow' := mul_le_mul_of_nonneg_left hlo hb.le
  constructor
  · nlinarith only [hlow, hlow', hbudget]
  · have hlog : Real.log ((2 : ℝ) ^ m / 2 ^ n) = ((m - n : ℕ) : ℝ) * Real.log 2 := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_sub hnm]
      ring
    have hcount : ((m - n : ℕ) : ℝ) ≤ h / Real.log 2 :=
      (le_div_iff₀ hlog₂).2 (hlog ▸ hhi)
    have hbnd := hupper n hn₂ m hnm
    change transverseEnergy D v ≤ _ at hbnd
    simp only [Nat.cast_add, Nat.cast_one] at hbnd
    have hsum' : 1 + ((m - n : ℕ) : ℝ) ≤ (1 + (Real.log 2)⁻¹) * h := by
      calc
        _ ≤ h + h / Real.log 2 := add_le_add hh₁ hcount
        _ = _ := by rw [div_eq_mul_inv]; ring
    nlinarith only [hbnd, mul_le_mul_of_nonneg_left hsum' hC₁.le]

/-- The intermediate dyadic radius in the long comparison retains
transverse energy comparable to the logarithmic length of the full interval. -/
theorem exists_long_planar_transverseEnergy
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : TorusLimit.O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (P : OppositeCircuitBound D)
    (a : ℕ) (ha : 1 ≤ a) (hpower : 8 ≤ (a : ℝ) * S.beta)
    (K : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ) (N₀ : ℕ)
    (hη : ∀ j ≥ N₀, ∀ z ∈ K j, 0 ≤ η j z)
    (hsum : ∀ j ≥ N₀, ∑ z ∈ K j, η j z = 1)
    (hsupport : ∀ j ≥ N₀, ∀ z ∈ K j,
      z ∈ centeredFaceBox 0 ⌊(2 : ℝ) ^ j / ((j : ℝ) + 1) ^ a⌋₊)
    (x b : ℕ) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ c C s₀ M₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ s₀ ∧ 0 < M₀ ∧
      ∀ (k k' n n' : ℕ) (s : ℝ), k ≤ k' → s₀ ≤ s →
        let r : ℝ := 3 ^ k
        let L : ℝ := 3 ^ k'
        let R : ℝ := 2 ^ n
        let R' : ℝ := 2 ^ n'
        let h := Real.log (R' / R)
        c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log R →
        R / r ≤ 10 * s ^ x → s ^ x ≤ R' / L → R' / L < 2 * s ^ x →
        M₀ * Real.log s ≤ h →
        ∃ m : ℕ, n ≤ m ∧ m ≤ n' ∧
          L / s ^ b / 2 ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ L / s ^ b ∧
          0 ≤ Real.log (R' / (2 : ℝ) ^ m) ∧
          Real.log (R' / (2 : ℝ) ^ m) ≤ ((x : ℝ) + b + 2) * Real.log s ∧
          let v := ∑ j ∈ Finset.Ico n m, ∑ z ∈ K j,
            η j z • translateLp D 2 z (planarDyadicObservable D j)
          c * h ≤ transverseEnergy D v / 2 ∧ transverseEnergy D v / 2 ≤ C * h := by
  obtain ⟨c, C, H, hc, hC, hH, N, hV⟩ :=
    exists_transverseEnergy_planarAverages_log_comparison
      S E hcross hS P a ha hpower K η N₀ hη hsum hsupport
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M₀ := max (2 * ((x : ℝ) + b + 2)) (H / Real.log 2)
  let s₀ := max 2 (max ((((x : ℝ) + b + 1 + Real.log 10) / c₁) ^ 2)
    ((1 + (N : ℝ) * Real.log 2) / c₁))
  refine ⟨c, C, s₀, M₀, hc, hC, le_max_left _ _,
    (show 0 < 2 * ((x : ℝ) + b + 2) by positivity).trans_le (le_max_left _ _), ?_⟩
  intro k k' n n' s hk hs r L R R' h hR hratio hL₀ hL₁ hwidth
  have hs₂ : 2 ≤ s := (le_max_left _ _).trans hs
  have hs₁ : 1 ≤ s := by linarith
  have hlogs : 0 ≤ Real.log s := Real.log_nonneg hs₁
  have hcut := FiniteCell.ScaleIteration.exists_long_comparison_core_cutoff
    k k' n n' x b hc₁ hs₂ hk ((le_max_left _ _).trans ((le_max_right _ _).trans hs))
      hR hratio hL₀ hL₁
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) hlogs).trans hwidth)
  obtain ⟨m, hnm, hmn', hm₀, hm₁, hhalf, hfull, htail₀, htail₁⟩ := hcut
  have hNs : ((1 + (N : ℝ) * Real.log 2) / c₁) ≤ s :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  have hp : s ≤ s ^ (3 / 2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one s]
    exact Real.rpow_le_rpow_of_exponent_le hs₁ (by norm_num)
  have hNs' := (div_le_iff₀ hc₁).mp hNs
  rw [mul_comm s c₁] at hNs'
  have hNn := hNs'.trans
    ((mul_le_mul_of_nonneg_left hp hc₁.le).trans hR)
  change _ ≤ 1 + Real.log ((2 : ℝ) ^ n) at hNn
  rw [Real.log_pow] at hNn
  have hn : N ≤ n := by
    exact_mod_cast (le_of_mul_le_mul_right (by linarith only [hNn]) hlog₂ : (N : ℝ) ≤ n)
  have hHh : H ≤ h := calc
    H = (H / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog₂.ne').symm
    _ ≤ M₀ * Real.log s := mul_le_mul (le_max_right _ _)
      (Real.log_le_log (by norm_num) hs₂) hlog₂.le
        (div_nonneg (zero_le_one.trans hH) hlog₂.le |>.trans (le_max_right _ _))
    _ ≤ h := hwidth
  exact ⟨m, hnm, hmn', hm₀, hm₁, htail₀, htail₁, hV n hn m hnm h hHh hhalf hfull⟩

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
