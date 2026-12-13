import SquareIce.Analysis.Multipliers.ActionTransference

/-!
# Finite-window transference at every finite positive exponent

This is the `p`-power version of `ActionTransference.lean`.  The raw operator,
its counting-measure constant, and the finite kernel support are unchanged.
No untruncated-kernel conclusion is asserted.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.Transference

noncomputable section

lemma memLp_count_orbitIndicator {G Ω : Type*} [Countable G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [VAdd G Ω] [Zero G]
    (S : Finset G) (f : Ω → ℂ) (x : Ω) (p : ℝ≥0∞) :
    MemLp (orbitIndicator S f x) p Measure.count := by
  classical
  let a := orbitIndicator S f x
  let B := ∑ n ∈ S, ‖a n‖
  have haB : ∀ n, ‖a n‖ ≤ B := by
    intro n
    by_cases hn : n ∈ S
    · exact Finset.single_le_sum (fun i _ => norm_nonneg (a i)) hn
    · have ha : a n = 0 := by simp [a, orbitIndicator, hn]
      rw [ha, norm_zero]
      exact Finset.sum_nonneg fun i _ => norm_nonneg (a i)
  apply BoundedFiniteSupport.memLp (p := p) ?_
  constructor
  · exact memLp_top_of_bound (measurable_of_countable _).aestronglyMeasurable B
      (ae_of_all _ haB)
  · rw [Measure.count_apply_lt_top]
    apply S.finite_toSet.subset
    intro n hn
    by_contra hns
    have hns' : n ∉ S := hns
    have ha : a n = 0 := by simp [a, orbitIndicator, hns']
    exact hn ha

/-- Exact finite-orbit average of an arbitrary real power of the norm. -/
lemma lintegral_orbitIndicator_rpow {G Ω : Type*} [AddCommGroup G] [AddAction G Ω]
    [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : ∀ n : G, MeasurePreserving (n +ᵥ ·) μ μ)
    (S : Finset G) {f : Ω → ℂ} (hf : Measurable f) (q : ℝ) :
    ∫⁻ x, ∫⁻ n in (S : Set G), ‖f (n +ᵥ x)‖ₑ ^ q ∂Measure.count ∂μ =
      (S.card : ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ ^ q ∂μ := by
  simp_rw [lintegral_finset, Measure.count_singleton, mul_one]
  rw [lintegral_finsetSum _ (fun n hn => by
    simpa only [Function.comp_apply] using (hf.comp (τ n).measurable).enorm.pow_const q)]
  calc
    _ = ∑ _n ∈ S, ∫⁻ x, ‖f x‖ₑ ^ q ∂μ := by
      apply Finset.sum_congr rfl
      intro n hn
      exact (τ n).lintegral_comp (hf.enorm.pow_const q)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Finite-window transference of a raw strong-`(p,p)` estimate, expressed
as the equivalent inequality of `p`th powers. -/
theorem window_rpow_transfer_bound {G Ω : Type*} [AddCommGroup G] [AddAction G Ω]
    [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (τ : ∀ n : G, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : G → ℂ} {C : ℝ≥0∞} {S F H : Finset G} {p : ℝ≥0} (hp : p ≠ 0)
    (hraw : HasStrongType (discreteConvolution K) p p
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0)
    (hFH : ∀ n ∈ F, ∀ z ∈ S, n - z ∈ H)
    {f : Ω → ℂ} (hf : Measurable f) :
    (F.card : ℝ≥0∞) * eLpNorm (finiteActionConvolution K S f) p μ ^ (p : ℝ) ≤
      C ^ (p : ℝ) * (H.card : ℝ≥0∞) * eLpNorm f p μ ^ (p : ℝ) := by
  have hpR : 0 < (p : ℝ) := (NNReal.coe_pos.trans pos_iff_ne_zero).mpr hp
  let g := finiteActionConvolution K S f
  have hg : Measurable g := measurable_finiteActionConvolution (fun z =>
    (τ z).measurable) S hf
  have hpoint (x : Ω) :
      ∫⁻ n in (F : Set G),
          ‖discreteConvolution K (orbitIndicator H f x) n‖ₑ ^ (p : ℝ) ∂Measure.count ≤
        C ^ (p : ℝ) * ∫⁻ n in (H : Set G),
          ‖f (n +ᵥ x)‖ₑ ^ (p : ℝ) ∂Measure.count := by
    have hweak := (eLpNorm_mono_measure (p := (p : ℝ≥0∞))
      (discreteConvolution K (orbitIndicator H f x))
      (show Measure.count.restrict (F : Set G) ≤ Measure.count from
        Measure.restrict_le_self)).trans
      (hraw _ (memLp_count_orbitIndicator H f x p)).2
    have hpow := ENNReal.rpow_le_rpow hweak hpR.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpR.le,
      eLpNorm_nnreal_pow_eq_lintegral hp,
      eLpNorm_nnreal_pow_eq_lintegral hp] at hpow
    calc
      _ ≤ C ^ (p : ℝ) * ∫⁻ n, ‖orbitIndicator H f x n‖ₑ ^ (p : ℝ) ∂Measure.count := hpow
      _ = C ^ (p : ℝ) * ∫⁻ n in (H : Set G),
          ‖f (n +ᵥ x)‖ₑ ^ (p : ℝ) ∂Measure.count := by
        congr 1
        have hsupport : Function.support
            (fun n => ‖orbitIndicator H f x n‖ₑ ^ (p : ℝ)) ⊆ (H : Set G) := by
          intro n hn
          by_contra hnH
          have hnH' : n ∉ H := hnH
          exact hn (by simp [orbitIndicator, hnH', ENNReal.zero_rpow_of_pos hpR])
        calc
          _ = ∫⁻ n in (H : Set G), ‖orbitIndicator H f x n‖ₑ ^ (p : ℝ) ∂Measure.count :=
            (setLIntegral_eq_of_support_subset hsupport).symm
          _ = _ := by
            simp_rw [lintegral_finset, Measure.count_singleton, mul_one]
            apply Finset.sum_congr rfl
            intro n hn
            rw [show orbitIndicator H f x n = f (n +ᵥ x) from by
              simp [orbitIndicator, hn]]
  have hpoint' (x : Ω) :
      ∫⁻ n in (F : Set G), ‖g (n +ᵥ x)‖ₑ ^ (p : ℝ) ∂Measure.count ≤
        C ^ (p : ℝ) * ∫⁻ n in (H : Set G),
          ‖f (n +ᵥ x)‖ₑ ^ (p : ℝ) ∂Measure.count := by
    calc
      _ = ∫⁻ n in (F : Set G),
          ‖discreteConvolution K (orbitIndicator H f x) n‖ₑ ^ (p : ℝ) ∂Measure.count := by
        apply setLIntegral_congr_fun F.measurableSet
        intro n hn
        dsimp only
        rw [discreteConvolution_orbitIndicator_eq hK f x hFH hn]
      _ ≤ _ := hpoint x
  have hintegrated := lintegral_mono (μ := μ) hpoint'
  have hright_meas : Measurable (fun x =>
      ∫⁻ n in (H : Set G), ‖f (n +ᵥ x)‖ₑ ^ (p : ℝ) ∂Measure.count) := by
    simp_rw [lintegral_finset, Measure.count_singleton, mul_one]
    apply Finset.measurable_sum
    intro n hn
    simpa only [Function.comp_apply] using
      (hf.comp (τ n).measurable).enorm.pow_const (p : ℝ)
  rw [lintegral_const_mul _ hright_meas,
    lintegral_orbitIndicator_rpow τ F hg, ← eLpNorm_nnreal_pow_eq_lintegral hp,
    lintegral_orbitIndicator_rpow τ H hf, ← eLpNorm_nnreal_pow_eq_lintegral hp] at hintegrated
  calc
    _ = (F.card : ℝ≥0∞) * eLpNorm g p μ ^ (p : ℝ) := rfl
    _ ≤ C ^ (p : ℝ) * ((H.card : ℝ≥0∞) * eLpNorm f p μ ^ (p : ℝ)) := hintegrated
    _ = C ^ (p : ℝ) * (H.card : ℝ≥0∞) * eLpNorm f p μ ^ (p : ℝ) := by ring

/-- The Følner-window limit in `p`th-power form. -/
theorem eLpNorm_finiteActionConvolution_rpow_le_of_windows_tendsto
    {G Ω : Type*} [AddCommGroup G] [AddAction G Ω]
    [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (τ : ∀ n : G, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : G → ℂ} {C : ℝ≥0∞} (hC : C ≠ ∞) {p : ℝ≥0} (hp : p ≠ 0) (S : Finset G)
    (F H : ℕ → Finset G) (hF : ∀ N, (F N).Nonempty)
    (hraw : HasStrongType (discreteConvolution K) p p
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0)
    (hFH : ∀ N, ∀ n ∈ F N, ∀ z ∈ S, n - z ∈ H N)
    (hcard : Tendsto (fun N => (H N).card / (F N).card : ℕ → ℝ)
      atTop (𝓝 1))
    {f : Ω → ℂ} (hfm : Measurable f) (hf : MemLp f p μ) :
    eLpNorm (finiteActionConvolution K S f) p μ ^ (p : ℝ) ≤
      C ^ (p : ℝ) * eLpNorm f p μ ^ (p : ℝ) := by
  have hpR : 0 < (p : ℝ) := (NNReal.coe_pos.trans pos_iff_ne_zero).mpr hp
  let g := finiteActionConvolution K S f
  have hg : MemLp g p μ := memLp_finiteActionConvolution τ S hf
  have htop (N : ℕ) : C ^ (p : ℝ) * (H N).card * eLpNorm f p μ ^ (p : ℝ) ≠ ∞ := by
    finiteness [hC, hf.eLpNorm_ne_top]
  have hupper (N : ℕ) :
      (eLpNorm g p μ ^ (p : ℝ)).toReal ≤
        C.toReal ^ (p : ℝ) * ((H N).card / (F N).card : ℝ) *
          (eLpNorm f p μ ^ (p : ℝ)).toReal := by
    have hwin := window_rpow_transfer_bound τ hp hraw hK (hFH N) hfm
    have hreal := ENNReal.toReal_mono (htop N) hwin
    simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_natCast] at hreal
    have hpos : (0 : ℝ) < (F N).card := by
      exact_mod_cast (Finset.card_pos.mpr (hF N))
    calc
      _ ≤ (C.toReal ^ (p : ℝ) * (H N).card *
          (eLpNorm f p μ ^ (p : ℝ)).toReal) / (F N).card := by
        apply (le_div_iff₀ hpos).2
        simpa only [← ENNReal.toReal_rpow, mul_comm, mul_left_comm, mul_assoc] using hreal
      _ = _ := by field_simp
  have ht : Tendsto (fun N =>
      C.toReal ^ (p : ℝ) * ((H N).card / (F N).card : ℝ) *
        (eLpNorm f p μ ^ (p : ℝ)).toReal) atTop
      (𝓝 (C.toReal ^ (p : ℝ) * (1 : ℝ) *
        (eLpNorm f p μ ^ (p : ℝ)).toReal)) :=
    (hcard.const_mul (C.toReal ^ (p : ℝ))).mul_const
      (eLpNorm f p μ ^ (p : ℝ)).toReal
  have hreal : (eLpNorm g p μ ^ (p : ℝ)).toReal ≤
      (C ^ (p : ℝ) * eLpNorm f p μ ^ (p : ℝ)).toReal := by
    have hle := ge_of_tendsto ht (Eventually.of_forall hupper)
    simpa only [mul_one, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using hle
  exact (ENNReal.toReal_le_toReal
    (ENNReal.rpow_ne_top_of_nonneg hpR.le hg.eLpNorm_ne_top)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hpR.le hC)
      (ENNReal.rpow_ne_top_of_nonneg hpR.le hf.eLpNorm_ne_top))).mp hreal

/-- Unsquared Følner-window transference, with exactly the raw constant. -/
theorem eLpNorm_finiteActionConvolution_le_of_windows_tendsto_general
    {G Ω : Type*} [AddCommGroup G] [AddAction G Ω]
    [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (τ : ∀ n : G, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : G → ℂ} {C : ℝ≥0∞} (hC : C ≠ ∞) {p : ℝ≥0} (hp : p ≠ 0) (S : Finset G)
    (F H : ℕ → Finset G) (hF : ∀ N, (F N).Nonempty)
    (hraw : HasStrongType (discreteConvolution K) p p
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0)
    (hFH : ∀ N, ∀ n ∈ F N, ∀ z ∈ S, n - z ∈ H N)
    (hcard : Tendsto (fun N => (H N).card / (F N).card : ℕ → ℝ)
      atTop (𝓝 1))
    {f : Ω → ℂ} (hfm : Measurable f) (hf : MemLp f p μ) :
    eLpNorm (finiteActionConvolution K S f) p μ ≤ C * eLpNorm f p μ := by
  have hpR : 0 < (p : ℝ) := (NNReal.coe_pos.trans pos_iff_ne_zero).mpr hp
  apply (ENNReal.rpow_le_rpow_iff hpR).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpR.le]
  exact eLpNorm_finiteActionConvolution_rpow_le_of_windows_tendsto
    τ hC hp S F H hF hraw hK hFH hcard hfm hf

/-- Concrete finite-support `Lᵖ` action transference on `TwoIndex`. -/
theorem eLpNorm_finiteActionConvolution_twoIndex_le_general
    {Ω : Type*} [MeasurableSpace Ω] [AddAction MassiveMultiplier.TwoIndex Ω]
    {μ : Measure Ω} [SFinite μ]
    (τ : ∀ n : MassiveMultiplier.TwoIndex,
      MeasurePreserving (n +ᵥ ·) μ μ)
    {K : MassiveMultiplier.TwoIndex → ℂ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    {p : ℝ≥0} (hp : p ≠ 0) (S : Finset MassiveMultiplier.TwoIndex)
    (hraw : HasStrongType (discreteConvolution K) p p
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0)
    {f : Ω → ℂ} (hfm : Measurable f) (hf : MemLp f p μ) :
    eLpNorm (finiteActionConvolution K S f) p μ ≤ C * eLpNorm f p μ :=
  eLpNorm_finiteActionConvolution_le_of_windows_tendsto_general τ hC hp S squareWindow
    (fun N => squareWindow (N + supportRadius S)) squareWindow_nonempty hraw hK
    (fun _ n hn z hz => squareWindow_sub_mem_enlarged _ n hn z hz)
    (tendsto_squareWindow_card_div (supportRadius S)) hfm hf

/-- Full `HasStrongType` form at every finite positive exponent, including
AE-defined `MemLp` observables. -/
theorem hasStrongType_finiteActionConvolution_twoIndex_general
    {Ω : Type*} [MeasurableSpace Ω] [AddAction MassiveMultiplier.TwoIndex Ω]
    {μ : Measure Ω} [SFinite μ]
    (τ : ∀ n : MassiveMultiplier.TwoIndex, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : MassiveMultiplier.TwoIndex → ℂ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    {p : ℝ≥0} (hp : p ≠ 0) (S : Finset MassiveMultiplier.TwoIndex)
    (hraw : HasStrongType (discreteConvolution K) p p
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0) :
    HasStrongType (finiteActionConvolution K S) p p μ μ C := by
  intro f hf
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hgm : Measurable g := hf.aestronglyMeasurable.measurable_mk
  have hg : MemLp g p μ := MemLp.ae_eq hfg hf
  have hbound := eLpNorm_finiteActionConvolution_twoIndex_le_general
    τ hC hp S hraw hK hgm hg
  have heq : finiteActionConvolution K S g =ᵐ[μ] finiteActionConvolution K S f := by
    have hall : ∀ᵐ x ∂μ, ∀ z : MassiveMultiplier.TwoIndex,
        g ((-z) +ᵥ x) = f ((-z) +ᵥ x) := by
      rw [ae_all_iff]
      intro z
      have hz := (τ (-z)).quasiMeasurePreserving.tendsto_ae.eventually hfg.symm
      simpa only [Function.comp_apply] using hz
    filter_upwards [hall] with x hx
    unfold finiteActionConvolution
    apply Finset.sum_congr rfl
    intro z hz
    rw [hx z]
  refine ⟨(memLp_finiteActionConvolution (K := K) τ S hf).1, ?_⟩
  calc
    eLpNorm (finiteActionConvolution K S f) p μ =
        eLpNorm (finiteActionConvolution K S g) p μ := eLpNorm_congr_ae heq.symm
    _ ≤ C * eLpNorm g p μ := hbound
    _ = C * eLpNorm f p μ := by rw [eLpNorm_congr_ae hfg.symm]

end

end SquareIce.Transference
