import SquareIce.InfiniteVolume.GeneralPPhaseConvolutionTransference
import SquareIce.InfiniteVolume.FirstDiagonalFinitePPhaseRows
import SquareIce.Analysis.B1A1RawWeakOneOne

/-!
# Weak-`(1,1)` transference and untruncated phase-action consequences

The raw convolution orientation is the one in `ActionTransference.lean`.
No Fourier periodization, strong-`L¹` conclusion, or raw weak-estimate proof is
asserted here. The new input is a raw weak-`(1,1)` estimate; its transferred
finite-cutoff statements retain an explicit factor two when an `ℓ¹` tail is
removed by weak subadditivity.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter
open SquareIce.Transference.Untruncated SquareIce.MassiveMultiplier
open SquareIce.InfiniteVolume.PhaseAugmented.UntruncatedL2

namespace SquareIce.Transference.Weak

noncomputable section

set_option maxHeartbeats 800000

/-- Distribution on a finite subset of countable discrete space as a finite
superlevel sum. -/
lemma distribution_restrict_count_finset {G : Type*} [Countable G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (a : G → ℂ) (F : Finset G) (t : ℝ≥0∞) :
    distribution a t (Measure.count.restrict (F : Set G)) =
      ∑ n ∈ F, if t < ‖a n‖ₑ then 1 else 0 := by
  classical
  rw [distribution]
  change (Measure.count.restrict (F : Set G)) (superlevelSet a t) = _
  rw [Measure.restrict_apply
    (measurableSet_superlevelSet (measurable_of_countable a))]
  have hset : (superlevelSet a t) ∩ (F : Set G) =
      ↑(F.filter fun n => t < ‖a n‖ₑ) := by
    ext n
    simp [superlevelSet, and_comm]
  rw [hset, Measure.count_apply_finset]
  simp

/-- First-power orbit average, with the orientation used by transference. -/
lemma lintegral_orbitIndicator_one {G Ω : Type*} [AddCommGroup G] [AddAction G Ω]
    [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : ∀ n : G, MeasurePreserving (n +ᵥ ·) μ μ)
    (S : Finset G) {f : Ω → ℂ} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ n in (S : Set G), ‖f (n +ᵥ x)‖ₑ ∂Measure.count ∂μ =
      (S.card : ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  simp_rw [lintegral_finset, Measure.count_singleton, mul_one]
  rw [lintegral_finsetSum _ (fun n hn => by
    simpa only [Function.comp_apply] using (hf.comp (τ n).measurable).enorm)]
  calc
    _ = ∑ _n ∈ S, ∫⁻ x, ‖f x‖ₑ ∂μ := by
      apply Finset.sum_congr rfl
      intro n hn
      exact (τ n).lintegral_comp hf.enorm
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The one-power raw orbit norm is exactly its finite support sum. -/
lemma eLpNorm_one_orbitIndicator {G Ω : Type*} [AddCommGroup G] [AddAction G Ω]
    [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace Ω]
    (S : Finset G) (f : Ω → ℂ) (x : Ω) :
    eLpNorm (orbitIndicator S f x) 1 Measure.count =
      ∑ n ∈ S, ‖f (n +ᵥ x)‖ₑ := by
  classical
  rw [eLpNorm_one_eq_lintegral_enorm]
  have hsupport : Function.support (fun n => ‖orbitIndicator S f x n‖ₑ) ⊆
      (S : Set G) := by
    intro n hn
    by_contra hnS
    have hnS' : n ∉ S := hnS
    exact hn (by simp [orbitIndicator, hnS'])
  calc
    _ = ∫⁻ n in (S : Set G), ‖orbitIndicator S f x n‖ₑ ∂Measure.count :=
      (setLIntegral_eq_of_support_subset hsupport).symm
    _ = _ := by
      simp_rw [lintegral_finset, Measure.count_singleton, mul_one]
      apply Finset.sum_congr rfl
      intro n hn
      rw [show orbitIndicator S f x n = f (n +ᵥ x) from by
        simp [orbitIndicator, hn]]

/-- Translation invariance of a superlevel integral. -/
lemma lintegral_superlevel_translate {G Ω : Type*} [VAdd G Ω]
    [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : ∀ n : G, MeasurePreserving (n +ᵥ ·) μ μ)
    {g : Ω → ℂ} (hg : Measurable g) (t : ℝ≥0∞) (n : G) :
    ∫⁻ x, (if t < ‖g (n +ᵥ x)‖ₑ then 1 else 0) ∂μ = distribution g t μ := by
  let E : Set Ω := superlevelSet g t
  have hE : MeasurableSet E := measurableSet_superlevelSet hg
  have hEn : MeasurableSet (superlevelSet (fun x => g (n +ᵥ x)) t) :=
    measurableSet_superlevelSet (hg.comp (τ n).measurable)
  have hind : (fun x => if t < ‖g (n +ᵥ x)‖ₑ then (1 : ℝ≥0∞) else 0) =
      (superlevelSet (fun x => g (n +ᵥ x)) t).indicator 1 := by
    funext x
    by_cases hx : t < ‖g (n +ᵥ x)‖ₑ <;>
      simp [Set.indicator, superlevelSet, hx]
  rw [hind, lintegral_indicator_one hEn]
  exact (τ n).measure_preimage hE.nullMeasurableSet

/-- A finite window transfers a raw weak-`(1,1)` estimate with its raw
constant, before division by the window cardinality. -/
theorem window_weak_one_transfer_bound {G Ω : Type*} [AddCommGroup G]
    [AddAction G Ω] [Countable G] [MeasurableSpace G]
    [MeasurableSingletonClass G] [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : ∀ n : G, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : G → ℂ} {C : ℝ≥0∞} {S F H : Finset G}
    (hraw : HasWeakType (discreteConvolution K) 1 1
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0)
    (hFH : ∀ n ∈ F, ∀ z ∈ S, n - z ∈ H)
    {f : Ω → ℂ} (hf : Measurable f) (t : ℝ≥0∞) :
    (F.card : ℝ≥0∞) * t * distribution (finiteActionConvolution K S f) t μ ≤
      C * (H.card : ℝ≥0∞) * eLpNorm f 1 μ := by
  let g := finiteActionConvolution K S f
  have hg : Measurable g := measurable_finiteActionConvolution
    (fun z => (τ z).measurable) S hf
  have hmem (H' : Finset G) (f' : Ω → ℂ) (x : Ω) :
      MemLp (orbitIndicator H' f' x) 1 Measure.count := by
    let a := orbitIndicator H' f' x
    let B := ∑ n ∈ H', ‖a n‖
    have haB : ∀ n, ‖a n‖ ≤ B := by
      intro n
      by_cases hn : n ∈ H'
      · exact Finset.single_le_sum (fun i _ => norm_nonneg (a i)) hn
      · have ha : a n = 0 := by simp [a, orbitIndicator, hn]
        rw [ha, norm_zero]
        exact Finset.sum_nonneg fun i _ => norm_nonneg (a i)
    apply BoundedFiniteSupport.memLp (p := 1) ?_
    constructor
    · exact memLp_top_of_bound (measurable_of_countable _).aestronglyMeasurable B
        (ae_of_all _ haB)
    · rw [Measure.count_apply_lt_top]
      apply H'.finite_toSet.subset
      intro n hn
      by_contra hnH
      have hnH' : n ∉ H' := hnH
      exact hn (by simp [orbitIndicator, hnH'])
  have hpoint (x : Ω) :
      t * ∑ n ∈ F, (if t < ‖discreteConvolution K (orbitIndicator H f x) n‖ₑ
        then (1 : ℝ≥0∞) else 0) ≤ C * ∑ n ∈ H, ‖f (n +ᵥ x)‖ₑ := by
    have hw := (hraw _ (hmem H f x)).2
    have ht : t * distribution (discreteConvolution K (orbitIndicator H f x)) t
        Measure.count ≤ C * eLpNorm (orbitIndicator H f x) 1 Measure.count := by
      have hle := le_iSup (fun q : ℝ≥0 => (q : ℝ≥0∞) *
        distribution (discreteConvolution K (orbitIndicator H f x)) q Measure.count)
        t.toNNReal
      apply le_trans _ hw
      by_cases ht : t = ∞
      · subst t
        simp
      · simpa [wnorm, wnorm', ht, ENNReal.coe_toNNReal ht] using hle
    calc
      _ ≤ t * distribution (discreteConvolution K (orbitIndicator H f x)) t
          Measure.count := by
        rw [← distribution_restrict_count_finset]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Measure.restrict_le_self _
      _ ≤ _ := ht
      _ = _ := by rw [eLpNorm_one_orbitIndicator]
  have hpoint' (x : Ω) :
      t * ∑ n ∈ F, (if t < ‖g (n +ᵥ x)‖ₑ then (1 : ℝ≥0∞) else 0) ≤
        C * ∑ n ∈ H, ‖f (n +ᵥ x)‖ₑ := by
    calc
      _ = t * ∑ n ∈ F, (if t < ‖discreteConvolution K (orbitIndicator H f x) n‖ₑ
          then (1 : ℝ≥0∞) else 0) := by
        congr 1
        apply Finset.sum_congr rfl
        intro n hn
        rw [discreteConvolution_orbitIndicator_eq hK f x hFH hn]
      _ ≤ _ := hpoint x
  have hintegrated := lintegral_mono (μ := μ) hpoint'
  have hleft_meas (n : G) : Measurable
      (fun x => if t < ‖g (n +ᵥ x)‖ₑ then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite (measurableSet_superlevelSet (hg.comp (τ n).measurable))
      measurable_const measurable_const
  have hright_meas : Measurable (fun x => ∑ n ∈ H, ‖f (n +ᵥ x)‖ₑ) := by
    apply Finset.measurable_sum
    intro n hn
    exact (hf.comp (τ n).measurable).enorm
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun n _ => hleft_meas n)),
    lintegral_const_mul _ hright_meas] at hintegrated
  rw [lintegral_finsetSum _ (fun n _ => hleft_meas n)] at hintegrated
  have hrightint : (∫⁻ x, ∑ n ∈ H, ‖f (n +ᵥ x)‖ₑ ∂μ) =
      ∑ n ∈ H, ∫⁻ x, ‖f (n +ᵥ x)‖ₑ ∂μ :=
    lintegral_finsetSum _ (fun n _ => (hf.comp (τ n).measurable).enorm)
  rw [hrightint] at hintegrated
  have hrightsum : (∑ _n ∈ H, ∫⁻ x, ‖f x‖ₑ ∂μ) =
      (H.card : ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hrighttrans : (∑ n ∈ H, ∫⁻ x, ‖f (n +ᵥ x)‖ₑ ∂μ) =
      ∑ _n ∈ H, ∫⁻ x, ‖f x‖ₑ ∂μ := by
    apply Finset.sum_congr rfl
    intro n hn
    exact (τ n).lintegral_comp hf.enorm
  rw [hrighttrans, hrightsum] at hintegrated
  simp_rw [lintegral_superlevel_translate τ hg t] at hintegrated
  simp only [Finset.sum_const, nsmul_eq_mul] at hintegrated
  rw [eLpNorm_one_eq_lintegral_enorm]
  calc
    _ = t * ((F.card : ℝ≥0∞) * distribution g t μ) := by ring
    _ ≤ C * ((H.card : ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ ∂μ) := hintegrated
    _ = _ := by ring


/-- Fixed-threshold weak transference in the Følner-window limit. -/
theorem superlevel_finiteActionConvolution_le_of_windows_tendsto
    {G Ω : Type*} [AddCommGroup G] [AddAction G Ω]
    [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (τ : ∀ n : G, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : G → ℂ} {C : ℝ≥0∞} (hC : C ≠ ∞) (S : Finset G)
    (F H : ℕ → Finset G) (hF : ∀ N, (F N).Nonempty)
    (hraw : HasWeakType (discreteConvolution K) 1 1
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0)
    (hFH : ∀ N, ∀ n ∈ F N, ∀ z ∈ S, n - z ∈ H N)
    (hcard : Tendsto (fun N => (H N).card / (F N).card : ℕ → ℝ)
      atTop (𝓝 1))
    {f : Ω → ℂ} (hfm : Measurable f) (hf : MemLp f 1 μ) (t : ℝ≥0) :
    (t : ℝ≥0∞) * distribution (finiteActionConvolution K S f) t μ ≤
      C * eLpNorm f 1 μ := by
  let g := finiteActionConvolution K S f
  have hg : MemLp g 1 μ := memLp_finiteActionConvolution (K := K) τ S hf
  by_cases ht : t = 0
  · subst t
    simp
  have htpos : 0 < t := bot_lt_iff_ne_bot.mpr ht
  have hA : (t : ℝ≥0∞) * distribution g t μ ≠ ∞ := by
    apply ENNReal.mul_ne_top ENNReal.coe_ne_top
    exact ne_of_lt (distribution_lt_top hg (by norm_num) (by norm_num) htpos)
  have htop (N : ℕ) : C * (H N).card * eLpNorm f 1 μ ≠ ∞ := by
    finiteness [hC, hf.eLpNorm_ne_top]
  have hupper (N : ℕ) :
      ((t : ℝ≥0∞) * distribution g t μ).toReal ≤
        C.toReal * ((H N).card / (F N).card : ℝ) * (eLpNorm f 1 μ).toReal := by
    have hwin := window_weak_one_transfer_bound τ hraw hK (hFH N) hfm (t : ℝ≥0∞)
    have hreal := ENNReal.toReal_mono (htop N) hwin
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
    have hpos : (0 : ℝ) < (F N).card := by
      exact_mod_cast (Finset.card_pos.mpr (hF N))
    calc
      _ ≤ (C.toReal * (H N).card * (eLpNorm f 1 μ).toReal) /
          (F N).card := by
        apply (le_div_iff₀ hpos).2
        simpa only [ENNReal.toReal_mul, mul_comm, mul_left_comm, mul_assoc] using hreal
      _ = _ := by field_simp
  have htend : Tendsto (fun N =>
      C.toReal * ((H N).card / (F N).card : ℝ) * (eLpNorm f 1 μ).toReal)
      atTop (𝓝 (C.toReal * (1 : ℝ) * (eLpNorm f 1 μ).toReal)) :=
    (hcard.const_mul C.toReal).mul_const (eLpNorm f 1 μ).toReal
  have hreal : ((t : ℝ≥0∞) * distribution g t μ).toReal ≤
      (C * eLpNorm f 1 μ).toReal := by
    have hle := ge_of_tendsto htend (Eventually.of_forall hupper)
    simpa only [mul_one, ENNReal.toReal_mul] using hle
  exact (ENNReal.toReal_le_toReal hA
    (by finiteness [hC, hf.eLpNorm_ne_top])).mp hreal

/-- Weak-`L¹` transference on a general asymptotically Følner window family. -/
theorem wnorm_finiteActionConvolution_le_of_windows_tendsto
    {G Ω : Type*} [AddCommGroup G] [AddAction G Ω]
    [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (τ : ∀ n : G, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : G → ℂ} {C : ℝ≥0∞} (hC : C ≠ ∞) (S : Finset G)
    (F H : ℕ → Finset G) (hF : ∀ N, (F N).Nonempty)
    (hraw : HasWeakType (discreteConvolution K) 1 1
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0)
    (hFH : ∀ N, ∀ n ∈ F N, ∀ z ∈ S, n - z ∈ H N)
    (hcard : Tendsto (fun N => (H N).card / (F N).card : ℕ → ℝ)
      atTop (𝓝 1))
    {f : Ω → ℂ} (hfm : Measurable f) (hf : MemLp f 1 μ) :
    wnorm (finiteActionConvolution K S f) 1 μ ≤ C * eLpNorm f 1 μ := by
  rw [wnorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ∞)]
  simp [wnorm']
  intro t
  exact superlevel_finiteActionConvolution_le_of_windows_tendsto
    τ hC S F H hF hraw hK hFH hcard hfm hf t

/-- Concrete finite-support weak-`(1,1)` action transference on `TwoIndex`. -/
theorem wnorm_finiteActionConvolution_twoIndex_le
    {Ω : Type*} [MeasurableSpace Ω] [AddAction MassiveMultiplier.TwoIndex Ω]
    {μ : Measure Ω} [SFinite μ]
    (τ : ∀ n : MassiveMultiplier.TwoIndex, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : MassiveMultiplier.TwoIndex → ℂ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (S : Finset MassiveMultiplier.TwoIndex)
    (hraw : HasWeakType (discreteConvolution K) 1 1
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0)
    {f : Ω → ℂ} (hfm : Measurable f) (hf : MemLp f 1 μ) :
    wnorm (finiteActionConvolution K S f) 1 μ ≤ C * eLpNorm f 1 μ :=
  wnorm_finiteActionConvolution_le_of_windows_tendsto τ hC S squareWindow
    (fun N => squareWindow (N + supportRadius S)) squareWindow_nonempty hraw hK
    (fun _ n hn z hz => squareWindow_sub_mem_enlarged _ n hn z hz)
    (tendsto_squareWindow_card_div (supportRadius S)) hfm hf

/-- The weak seminorm is invariant under almost-everywhere equality. -/
lemma wnorm_congr_ae {Ω ε : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [ENorm ε] {f g : Ω → ε} (p : ℝ≥0∞) (h : f =ᵐ[μ] g) :
    wnorm f p μ = wnorm g p μ := by
  unfold wnorm
  split_ifs
  · exact eLpNormEssSup_congr_ae h
  · unfold wnorm'
    apply iSup_congr
    intro t
    rw [distribution_congr_ae h]

/-- Full `HasWeakType` form, including AE-defined `MemLp` observables. -/
theorem hasWeakType_finiteActionConvolution_twoIndex
    {Ω : Type*} [MeasurableSpace Ω] [AddAction MassiveMultiplier.TwoIndex Ω]
    {μ : Measure Ω} [SFinite μ]
    (τ : ∀ n : MassiveMultiplier.TwoIndex, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : MassiveMultiplier.TwoIndex → ℂ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (S : Finset MassiveMultiplier.TwoIndex)
    (hraw : HasWeakType (discreteConvolution K) 1 1
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0) :
    HasWeakType (finiteActionConvolution K S) 1 1 μ μ C := by
  intro f hf
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hgm : Measurable g := hf.aestronglyMeasurable.measurable_mk
  have hg : MemLp g 1 μ := MemLp.ae_eq hfg hf
  have hbound := wnorm_finiteActionConvolution_twoIndex_le
    τ hC S hraw hK hgm hg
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
    wnorm (finiteActionConvolution K S f) 1 μ =
        wnorm (finiteActionConvolution K S g) 1 μ := wnorm_congr_ae 1 heq.symm
    _ ≤ C * eLpNorm g 1 μ := hbound
    _ = C * eLpNorm f 1 μ := by rw [eLpNorm_congr_ae hfg.symm]


/-- The real `ℓ¹` norm of the complementary raw kernel. -/
noncomputable def weakKernelTail (K : TwoIndex → ℂ) (s : Finset TwoIndex) : ℝ :=
  ∑' z : {z // z ∉ s}, ‖K z‖

lemma weakKernelTail_nonneg (K : TwoIndex → ℂ) (s : Finset TwoIndex) :
    0 ≤ weakKernelTail K s := tsum_nonneg fun _ => norm_nonneg _

lemma tendsto_weakKernelTail (K : TwoIndex → ℂ) :
    Tendsto (weakKernelTail K) atTop (𝓝 0) :=
  tendsto_tsum_compl_atTop_zero (fun z => ‖K z‖)

/-- A raw weak-`(1,1)` estimate controls every sharp finite cutoff. The
explicit additive tail and factor two are both retained. -/
theorem hasWeakType_cutoffCoefficient_add_tail {K : TwoIndex → ℂ}
    (hK : Summable K) {C : ℝ≥0∞}
    (hraw : HasWeakType (kernelConvolution K) 1 1 Measure.count Measure.count C)
    (s : Finset TwoIndex) :
    HasWeakType (kernelConvolution (cutoffCoefficient s K)) 1 1
      Measure.count Measure.count
      (2 * (C + ENNReal.ofReal (weakKernelTail K s))) := by
  have hcut := summable_cutoffCoefficient hK s
  have hcomp := summable_complementCoefficient hK s
  have htailStrong := hasStrongType_kernelConvolution_of_summable 1 hcomp
  rw [tsum_norm_complementCoefficient] at htailStrong
  have htailWeak := htailStrong.hasWeakType (by norm_num : (0 : ℝ≥0∞) < 1)
  have hneg := htailWeak.const_smul' (by norm_num : (1 : ℝ≥0∞) ≠ 0) (-1 : ℂ)
  have hadd := hasWeakType_one_one_add_low hraw hneg
  change HasWeakType (kernelConvolution (cutoffCoefficient s K)) 1 1
    Measure.count Measure.count
    (2 * (C + ENNReal.ofReal (∑' z : {z // z ∉ s}, ‖K z‖)))
  intro f hf
  have hsplit : kernelConvolution K f =
      kernelConvolution (cutoffCoefficient s K) f +
        kernelConvolution (complementCoefficient s K) f := by
    funext n
    calc
      kernelConvolution K f n =
          kernelConvolution (fun z => cutoffCoefficient s K z +
            complementCoefficient s K z) f n := by
        apply tsum_congr
        intro m
        change K (n - m) * f m =
          (cutoffCoefficient s K (n - m) + complementCoefficient s K (n - m)) * f m
        rw [cutoffCoefficient_add_complementCoefficient]
      _ = _ := kernelConvolution_add_coefficient hcut hcomp (by norm_num) hf n
  have hcutEq : kernelConvolution (cutoffCoefficient s K) f =
      kernelConvolution K f - kernelConvolution (complementCoefficient s K) f := by
    funext n
    have hn := congrFun hsplit n
    change kernelConvolution (cutoffCoefficient s K) f n =
      kernelConvolution K f n - kernelConvolution (complementCoefficient s K) f n
    rw [hn]
    simp only [Pi.add_apply]
    abel
  have hh := hadd f hf
  have heq : (fun n => kernelConvolution K f n +
      (((-1 : ℂ) • kernelConvolution (complementCoefficient s K)) f) n) =
      kernelConvolution (cutoffCoefficient s K) f := by
    rw [hcutEq]
    funext n
    simp [sub_eq_add_neg]
  change AEStronglyMeasurable (fun n => kernelConvolution K f n +
      (((-1 : ℂ) • kernelConvolution (complementCoefficient s K)) f) n)
      Measure.count ∧ _ at hh
  simp only [heq] at hh
  simpa only [enorm_neg, enorm_one, one_mul] using hh

/-- Literal untruncated convolution along an action. `tsum` is zero on a
nonsummable orbit, so this is total without any summability assertion in the
definition itself. -/
def actionConvolution {G Ω : Type*} [Neg G] [VAdd G Ω]
    (K : G → ℂ) (f : Ω → ℂ) (x : Ω) : ℂ :=
  ∑' z, K z * f ((-z) +ᵥ x)

/-- Sharp cutoffs of `actionConvolution` are exactly the finite action sums. -/
lemma actionConvolution_cutoff {Ω : Type*} [AddAction TwoIndex Ω]
    (K : TwoIndex → ℂ) (f : Ω → ℂ) (s : Finset TwoIndex) (x : Ω) :
    actionConvolution (cutoffCoefficient s K) f x = finiteActionConvolution K s f x := by
  classical
  unfold actionConvolution finiteActionConvolution
  calc
    _ = ∑ z ∈ s, cutoffCoefficient s K z * f ((-z) +ᵥ x) := by
      apply tsum_eq_sum
      intro z hz
      simp [cutoffCoefficient, hz]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z hz
      simp [cutoffCoefficient, hz]

/-- Weighted superlevel lower semicontinuity with a convergent sequence of
bounds. No measurability or finite-measure hypothesis is needed: the proof
uses increasing tail intersections and the definition of `liminf` on `ℕ`. -/
theorem mul_distribution_le_of_tendsto_nat {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (w : ℝ≥0∞) (f : ℕ → Ω → ℂ) (g : Ω → ℂ)
    (B : ℕ → ℝ≥0∞) (L : ℝ≥0∞) (t : ℝ≥0∞)
    (hbound : ∀ n, w * distribution (f n) t μ ≤ B n)
    (htend : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hB : Tendsto B atTop (𝓝 L)) :
    w * distribution g t μ ≤ L := by
  let E : ℕ → Set Ω := fun n => superlevelSet (f n) t
  let s : ℕ → Set Ω := fun N => ⋂ n : {n // N ≤ n}, E n
  have hsmono : Monotone s := by
    intro N M hNM x hx
    simp only [s, Set.mem_iInter] at hx ⊢
    intro n
    exact hx ⟨n, le_trans hNM n.property⟩
  have hsub : ∀ᵐ x ∂μ, x ∈ superlevelSet g t → x ∈ ⋃ N, s N := by
    filter_upwards [htend] with x hx
    intro hxt
    have hev : ∀ᶠ n in atTop, x ∈ E n := by
      simpa only [E, superlevelSet, Set.mem_ofPred_eq] using
        hx.enorm.eventually (Ioi_mem_nhds hxt)
    rcases mem_atTop_sets.mp hev with ⟨N, hN⟩
    apply Set.mem_iUnion.mpr ⟨N, ?_⟩
    apply Set.mem_iInter.mpr
    intro n
    exact hN n n.property
  have hs_le (N n : ℕ) (hn : N ≤ n) : w * μ (s N) ≤ B n := by
    have hset : s N ⊆ E n := by
      intro x hx
      exact Set.mem_iInter.mp hx ⟨n, hn⟩
    exact (mul_le_mul_of_nonneg_left (measure_mono hset) (by positivity)).trans
      (hbound n)
  calc
    w * distribution g t μ = w * μ (superlevelSet g t) := rfl
    _ ≤ w * μ (⋃ N, s N) :=
      mul_le_mul_of_nonneg_left (measure_mono_ae hsub) (by positivity)
    _ = ⨆ N, w * μ (s N) := by rw [hsmono.measure_iUnion, ENNReal.mul_iSup]
    _ ≤ ⨆ N, ⨅ n, ⨅ (_ : n ≥ N), B n := by
      apply iSup_mono
      intro N
      apply le_iInf
      intro n
      apply le_iInf
      intro hn
      exact hs_le N n hn
    _ = liminf B atTop := Filter.liminf_eq_iSup_iInf_of_nat.symm
    _ = L := hB.liminf_eq

/-- Measurability of the literal untruncated action series, inherited from
measurability of every translated observable. -/
lemma measurable_actionConvolution {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [AddAction TwoIndex Ω]
    (τ : ∀ n : TwoIndex, MeasurePreserving (n +ᵥ ·) μ μ)
    (K : TwoIndex → ℂ) {f : Ω → ℂ} (hf : Measurable f) :
    Measurable (actionConvolution K f) := by
  unfold actionConvolution
  apply Measurable.tsum
  intro z
  exact measurable_const.mul (hf.comp (τ (-z)).measurable)


/-- Extraction of one weak-`L¹` superlevel term from `wnorm`. -/
lemma coe_mul_distribution_le_wnorm_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f : Ω → ℂ) (q : ℝ≥0) :
    (q : ℝ≥0∞) * distribution f q μ ≤ wnorm f 1 μ := by
  have hle := le_iSup (fun q : ℝ≥0 =>
    (q : ℝ≥0∞) * distribution f q μ) q
  simpa [wnorm, wnorm'] using hle

/-- Every finite subset of `TwoIndex` is eventually contained in the square
window system. -/
lemma mem_squareWindow_of_mem_of_radius_le {S : Finset TwoIndex}
    {z : TwoIndex} (hz : z ∈ S) {N : ℕ} (hN : supportRadius S ≤ N) :
    z ∈ squareWindow N := by
  rw [squareWindow, Finset.mem_Icc]
  have hcoord (i : Fin 2) : |z i| ≤ (N : ℤ) := by
    have hzi : |z i| ≤ (supportRadius S : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast mem_supportRadius_le hz i
    have hRN : (supportRadius S : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    exact hzi.trans hRN
  constructor
  · intro i
    exact (abs_le.mp (hcoord i)).1
  · intro i
    exact (abs_le.mp (hcoord i)).2

lemma tendsto_squareWindow_atTop : Tendsto squareWindow atTop atTop := by
  apply tendsto_atTop.2
  intro S
  filter_upwards [eventually_ge_atTop (supportRadius S)] with N hN
  intro z hz
  exact mem_squareWindow_of_mem_of_radius_le hz hN

/-- Finite-cutoff action transference with the explicit raw complementary
`ℓ¹` tail. -/
theorem hasWeakType_finiteActionConvolution_twoIndex_add_tail
    {Ω : Type*} [MeasurableSpace Ω] [AddAction TwoIndex Ω]
    {μ : Measure Ω} [SFinite μ]
    (τ : ∀ n : TwoIndex, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : TwoIndex → ℂ} (hK : Summable K) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hraw : HasWeakType (kernelConvolution K) 1 1 Measure.count Measure.count C)
    (s : Finset TwoIndex) :
    HasWeakType (finiteActionConvolution K s) 1 1 μ μ
      (2 * (C + ENNReal.ofReal (weakKernelTail K s))) := by
  have hcut := hasWeakType_cutoffCoefficient_add_tail hK hraw s
  have htop : (2 : ℝ≥0∞) * (C + ENNReal.ofReal (weakKernelTail K s)) ≠ ∞ := by
    finiteness [hC]
  have htrans := hasWeakType_finiteActionConvolution_twoIndex τ htop s hcut
    (fun z hz => by simp [cutoffCoefficient, hz])
  have heq : finiteActionConvolution (Ω := Ω) (cutoffCoefficient s K) s =
      finiteActionConvolution K s := by
    funext (f : Ω → ℂ) (x : Ω)
    unfold finiteActionConvolution
    apply Finset.sum_congr rfl
    intro z hz
    simp [cutoffCoefficient, hz]
  rwa [heq] at htrans

/-- AE pointwise absolute summability of the raw action terms at `L¹`.
Measure preservation computes the series of term norms exactly. -/
lemma ae_summable_norm_actionConvolution_terms
    {Ω : Type*} [MeasurableSpace Ω] [AddAction TwoIndex Ω]
    {μ : Measure Ω}
    (τ : ∀ n : TwoIndex, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : TwoIndex → ℂ} (hK : Summable K) {f : Ω → ℂ} (hf : MemLp f 1 μ) :
    ∀ᵐ x ∂μ, Summable (fun z => ‖K z * f ((-z) +ᵥ x)‖) := by
  have hmeas (z : TwoIndex) : AEStronglyMeasurable
      (fun x => K z * f ((-z) +ᵥ x)) μ :=
    ((hf.comp_measurePreserving (τ (-z))).1).const_mul (K z)
  have hnorm (z : TwoIndex) :
      eLpNorm (fun x => K z * f ((-z) +ᵥ x)) 1 μ =
        ‖K z‖ₑ * eLpNorm f 1 μ := by
    have heq : (fun x => K z * f ((-z) +ᵥ x)) =
        K z • (f ∘ fun x => (-z) +ᵥ x) := by
      funext x
      rfl
    rw [heq, eLpNorm_const_smul,
      eLpNorm_comp_measurePreserving hf.1 (τ (-z))]
  have hseries : (∑' z, eLpNorm (fun x => K z * f ((-z) +ᵥ x)) 1 μ) =
      (∑' z, ‖K z‖ₑ) * eLpNorm f 1 μ := by
    calc
      _ = ∑' z, ‖K z‖ₑ * eLpNorm f 1 μ := tsum_congr hnorm
      _ = _ := ENNReal.tsum_mul_right
  have htop : (∑' z, eLpNorm (fun x => K z * f ((-z) +ᵥ x)) 1 μ) ≠ ∞ := by
    rw [hseries]
    exact ENNReal.mul_ne_top
      (tsum_enorm_ne_top_iff_summable_norm.2 hK.norm) hf.eLpNorm_ne_top
  exact summable_norm_of_tsum_eLpNorm_ne_top (by norm_num) hmeas htop

/-- AE convergence of square-window action sums for an arbitrary `L¹`
observable, with no pointwise boundedness hypothesis. -/
lemma ae_tendsto_finiteActionConvolution_squareWindow
    {Ω : Type*} [MeasurableSpace Ω] [AddAction TwoIndex Ω]
    {μ : Measure Ω}
    (τ : ∀ n : TwoIndex, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : TwoIndex → ℂ} (hK : Summable K) {f : Ω → ℂ} (hf : MemLp f 1 μ) :
    ∀ᵐ x ∂μ, Tendsto (fun N => finiteActionConvolution K (squareWindow N) f x)
      atTop (𝓝 (actionConvolution K f x)) := by
  filter_upwards [ae_summable_norm_actionConvolution_terms τ hK hf] with x hx
  have ha : Summable (fun z => K z * f ((-z) +ᵥ x)) := Summable.of_norm hx
  have ht := ha.hasSum.comp tendsto_squareWindow_atTop
  simpa only [Function.comp_def, actionConvolution, finiteActionConvolution] using ht

/-- The literal action convolution is AE strongly measurable for every
arbitrary `L¹` representative. -/
lemma aestronglyMeasurable_actionConvolution
    {Ω : Type*} [MeasurableSpace Ω] [AddAction TwoIndex Ω]
    {μ : Measure Ω}
    (τ : ∀ n : TwoIndex, MeasurePreserving (n +ᵥ ·) μ μ)
    (K : TwoIndex → ℂ) {f : Ω → ℂ} (hf : MemLp f 1 μ) :
    AEStronglyMeasurable (actionConvolution K f) μ := by
  unfold actionConvolution
  apply AEStronglyMeasurable.tsum
  intro z
  exact ((hf.comp_measurePreserving (τ (-z))).1).const_mul (K z)

/-- Pointwise convergence of square-window action sums to the literal
untruncated series on an orbit with a common norm bound. -/
lemma tendsto_finiteActionConvolution_squareWindow
    {Ω : Type*} [AddAction TwoIndex Ω]
    {K : TwoIndex → ℂ} (hK : Summable K) {f : Ω → ℂ} {M : ℝ}
    (hbound : ∀ y, ‖f y‖ ≤ M) (x : Ω) :
    Tendsto (fun N => finiteActionConvolution K (squareWindow N) f x)
      atTop (𝓝 (actionConvolution K f x)) := by
  let a : TwoIndex → ℂ := fun z => K z * f ((-z) +ᵥ x)
  have hmajor : Summable (fun z => ‖K z‖ * M) := hK.norm.mul_right M
  have ha : Summable a := by
    apply Summable.of_norm_bounded hmajor
    intro z
    dsimp only [a]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound ((-z) +ᵥ x)) (norm_nonneg _)
  have ht := ha.hasSum.comp tendsto_squareWindow_atTop
  simpa only [Function.comp_def, actionConvolution, finiteActionConvolution, a] using ht

/-- **Untruncated weak-`(1,1)` action transference.** The input constant is
raw weak type `C`; the cutoff/reassembly route gives limiting constant `2*C`.
Kernel summability supplies AE absolute convergence for every `L¹` input. -/
theorem wnorm_actionConvolution_twoIndex_le_two_mul
    {Ω : Type*} [MeasurableSpace Ω] [AddAction TwoIndex Ω]
    {μ : Measure Ω} [SFinite μ]
    (τ : ∀ n : TwoIndex, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : TwoIndex → ℂ} (hK : Summable K) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hraw : HasWeakType (kernelConvolution K) 1 1 Measure.count Measure.count C)
    {f : Ω → ℂ} (hf : MemLp f 1 μ) :
    wnorm (actionConvolution K f) 1 μ ≤ (2 * C) * eLpNorm f 1 μ := by
  rw [wnorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ∞)]
  simp [wnorm']
  intro q
  let Bseq : ℕ → ℝ≥0∞ := fun N =>
    (2 * (C + ENNReal.ofReal (weakKernelTail K (squareWindow N)))) * eLpNorm f 1 μ
  have htail : Tendsto (fun N => weakKernelTail K (squareWindow N)) atTop (𝓝 0) :=
    (tendsto_weakKernelTail K).comp tendsto_squareWindow_atTop
  have hofreal : Tendsto (fun N => ENNReal.ofReal (weakKernelTail K (squareWindow N)))
      atTop (𝓝 0) := by
    have ht := (ENNReal.continuous_ofReal.tendsto 0).comp htail
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using ht
  have hconst : Tendsto (fun N =>
      2 * (C + ENNReal.ofReal (weakKernelTail K (squareWindow N)))) atTop
      (𝓝 (2 * C)) := by
    have hsum : Tendsto (fun N => C + ENNReal.ofReal (weakKernelTail K (squareWindow N)))
        atTop (𝓝 (C + 0)) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).add hofreal
    have hmul := ENNReal.Tendsto.mul_const hsum (b := (2 : ℝ≥0∞))
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    simpa only [add_zero, mul_comm] using hmul
  have hBseq : Tendsto Bseq atTop (𝓝 ((2 * C) * eLpNorm f 1 μ)) := by
    exact ENNReal.Tendsto.mul_const hconst (Or.inr hf.eLpNorm_ne_top)
  apply mul_distribution_le_of_tendsto_nat (w := (q : ℝ≥0∞))
    (f := fun N x => finiteActionConvolution K (squareWindow N) f x)
    (g := actionConvolution K f) Bseq ((2 * C) * eLpNorm f 1 μ) (q : ℝ≥0∞)
  · intro N
    have hw := (hasWeakType_finiteActionConvolution_twoIndex_add_tail
      τ hK hC hraw (squareWindow N) f hf).2
    exact (coe_mul_distribution_le_wnorm_one _ q).trans hw
  · exact ae_tendsto_finiteActionConvolution_squareWindow τ hK hf
  · exact hBseq

/-- Full weak-`(1,1)` form of the literal untruncated action convolution. -/
theorem hasWeakType_actionConvolution_twoIndex
    {Ω : Type*} [MeasurableSpace Ω] [AddAction TwoIndex Ω]
    {μ : Measure Ω} [SFinite μ]
    (τ : ∀ n : TwoIndex, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : TwoIndex → ℂ} (hK : Summable K) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hraw : HasWeakType (kernelConvolution K) 1 1 Measure.count Measure.count C) :
    HasWeakType (actionConvolution K) 1 1 μ μ (2 * C) := by
  intro f hf
  exact ⟨aestronglyMeasurable_actionConvolution τ K hf,
    wnorm_actionConvolution_twoIndex_le_two_mul τ hK hC hraw hf⟩

open SquareIce.MassiveMultiplier.StreamGradientAssembly

/-- Composition with a counting-measure-preserving bijection preserves weak
`L¹`; only the measure-preserving hypothesis is used. -/
lemma wnorm_one_comp_measurePreserving_count {G : Type*} [Countable G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (σ : G → G) (hσ : MeasurePreserving σ Measure.count Measure.count)
    (g : G → ℂ) :
    wnorm (g ∘ σ) 1 Measure.count = wnorm g 1 Measure.count := by
  simp only [wnorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ∞), wnorm',
    ENNReal.toReal_one, inv_one, ENNReal.rpow_one]
  apply iSup_congr
  intro t
  unfold distribution
  simp only [Function.comp_apply]
  have hset : {x | (t : ℝ≥0∞) < ‖g (σ x)‖ₑ} =
      σ ⁻¹' {x | (t : ℝ≥0∞) < ‖g x‖ₑ} := rfl
  rw [hset]
  change (t : ℝ≥0∞) * Measure.count (σ ⁻¹' superlevelSet g t) =
    (t : ℝ≥0∞) * Measure.count (superlevelSet g t)
  rw [hσ.measure_preimage
    (measurableSet_superlevelSet (measurable_of_countable g)).nullMeasurableSet]

/-- Weak counterpart of `hasStrongType_scaledReflectedConvolution`: raw weak
type is preserved by every scalar multiple, reflection and translated
reflection, with constant `‖A‖ₑ*C`. -/
theorem hasWeakType_scaledReflectedConvolution
    {K : TwoIndex → ℂ} {C : ℝ≥0∞}
    (hK : HasWeakType (kernelConvolution K) 1 1 Measure.count Measure.count C)
    (A : ℂ) (a : TwoIndex) :
    HasWeakType (scaledReflectedConvolution A a K) 1 1
      Measure.count Measure.count (‖A‖ₑ * C) := by
  let σ : TwoIndex → TwoIndex := fun n => -(n - a)
  have hσinv : Function.Involutive σ := by
    intro n
    dsimp [σ]
    abel
  have hσ : MeasurePreserving σ Measure.count Measure.count :=
    measurePreserving_count_of_bijective hσinv.bijective
  intro f hf
  have hout := hK (rawReflection f) (memLp_rawReflection hf)
  have hfun : scaledReflectedConvolution A a K f =
      A • ((kernelConvolution K (rawReflection f)) ∘ σ) := by
    funext n
    rw [scaledReflectedConvolution, kernelConvolution_translated_reflect,
      kernelConvolution_reflect]
    rfl
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hfun]
  calc
    wnorm (A • ((kernelConvolution K (rawReflection f)) ∘ σ)) 1 Measure.count ≤
        ‖A‖ₑ * wnorm ((kernelConvolution K (rawReflection f)) ∘ σ) 1 Measure.count :=
      wnorm_const_smul_le' (by norm_num) A
    _ = ‖A‖ₑ * wnorm (kernelConvolution K (rawReflection f)) 1 Measure.count := by
      rw [wnorm_one_comp_measurePreserving_count σ hσ]
    _ ≤ ‖A‖ₑ * (C * eLpNorm (rawReflection f) 1 Measure.count) :=
      mul_le_mul_of_nonneg_left hout.2 (by simp)
    _ = (‖A‖ₑ * C) * eLpNorm f 1 Measure.count := by
      rw [eLpNorm_rawReflection, mul_assoc]

/-- Plain raw reflection preserves weak `(1,1)` with exactly the same
constant. -/
theorem hasWeakType_kernelConvolution_rawReflect_weak
    {K : TwoIndex → ℂ} {C : ℝ≥0∞}
    (hraw : HasWeakType (kernelConvolution K) 1 1 Measure.count Measure.count C) :
    HasWeakType (kernelConvolution (rawReflect K)) 1 1
      Measure.count Measure.count C := by
  have h := hasWeakType_scaledReflectedConvolution hraw (1 : ℂ) 0
  have heq : kernelConvolution (rawReflect K) = scaledReflectedConvolution 1 0 K := by
    funext f n
    simp only [scaledReflectedConvolution, kernelConvolution, rawReflect,
      one_mul, sub_zero]
  rw [heq]
  simpa using h

end

end SquareIce.Transference.Weak

namespace SquareIce.InfiniteVolume.PhaseAugmented.WeakOneTransference

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open SquareIce.Transference SquareIce.Transference.Untruncated
open SquareIce.Transference.Weak
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.StreamGradientAssembly
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePRows
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.UntruncatedL2

noncomputable section

/-- Pointwise raw/lattice dictionary for the genuine phase action. The
reindexing equivalence is `z ↦ -finTwoArrowEquiv z`. -/
lemma actionConvolution_rawReflect_eq_lattice
    (K : TwoIndex → ℂ) (KLat : Lattice → ℂ)
    (hrepr : ∀ z, KLat z = K ((finTwoArrowEquiv ℤ).symm z))
    (f : Ω → ℂ) :
    actionConvolution (rawReflect K) f = fun x =>
      ∑' z : Lattice, KLat z * f (augTranslate z x) := by
  funext x
  let q : TwoIndex ≃ Lattice := (finTwoArrowEquiv ℤ).trans (Equiv.neg Lattice)
  unfold actionConvolution
  rw [← q.tsum_eq (fun w : Lattice => KLat w * f (augTranslate w x))]
  apply tsum_congr
  intro z
  have hneg : (-z : TwoIndex) = ![-z 0, -z 1] := by
    funext i
    fin_cases i <;> rfl
  simp [q, rawReflect, hrepr]
  rw [hneg]
  rfl

/-- **General untruncated weak phase-row transference.** A raw weak estimate
for `K` controls an arbitrary signed/reflected/translated lattice row for all
`L¹` observables. -/
theorem wnorm_phaseRow_of_scaledReflectedRaw
    (D : StationaryModel) {KLat : Lattice → ℂ} (hKLat : Summable KLat)
    {K : TwoIndex → ℂ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hraw : HasWeakType (kernelConvolution K) 1 1 Measure.count Measure.count C)
    (A : ℂ) (a : TwoIndex)
    (hrepr : ∀ n, KLat (finTwoArrowEquiv ℤ n) = A * K (-(n - a)))
    {f : Ω → ℂ} (hf : MemLp f 1 (law D)) :
    wnorm (fun x => ∑' z : Lattice, KLat z * f (augTranslate z x)) 1 (law D) ≤
      (2 * (‖A‖ₑ * C)) * eLpNorm f 1 (law D) := by
  let KRow : TwoIndex → ℂ := fun n => KLat (finTwoArrowEquiv ℤ n)
  have hKRow : Summable KRow := summable_raw_row_finiteP hKLat
  have hscaled := SquareIce.Transference.Weak.hasWeakType_scaledReflectedConvolution
    hraw A a
  have hrow : HasWeakType (kernelConvolution KRow) 1 1
      Measure.count Measure.count (‖A‖ₑ * C) := by
    have heq : KRow = fun n => A * K (-(n - a)) := by
      funext n
      exact hrepr n
    rw [heq]
    convert hscaled using 1
    funext f n
    rw [scaledReflectedConvolution]
    exact kernelConvolution_const_mul A (fun k => K (-(k - a))) f n
  have htop : ‖A‖ₑ * C ≠ ∞ := by finiteness [hC]
  have hKRef : Summable (rawReflect KRow) := summable_rawReflect hKRow
  have hrawRef : HasWeakType (kernelConvolution (rawReflect KRow)) 1 1
      Measure.count Measure.count (‖A‖ₑ * C) :=
    hasWeakType_kernelConvolution_rawReflect_weak hrow
  have hmain := wnorm_actionConvolution_twoIndex_le_two_mul
    (K := rawReflect KRow) (C := ‖A‖ₑ * C)
    (measurePreserving_phaseTwoIndexAction D) hKRef htop hrawRef hf
  have hdict := actionConvolution_rawReflect_eq_lattice KRow KLat
    (fun z => by simp [KRow]) f
  rw [hdict] at hmain
  exact hmain

/-- Actual untruncated B2A2 diagonal phase-gradient row at weak `(1,1)`. -/
theorem wnorm_streamGradientKernelTwo_one_weak_one
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    {f : Ω → ℂ} (hf : MemLp f 1 (law D)) :
    wnorm (fun x => ∑' z : Lattice, streamGradientKernelTwo μ 1 z *
      f (augTranslate z x)) 1 (law D) ≤
      (2 * (‖-(SquareIce.Stream.faceScale : ℂ)‖ₑ *
        (2 * (ENNReal.ofReal b2A2TightHighL1Bound + b2A2LowWeakConstant)))) *
        eLpNorm f 1 (law D) :=
  wnorm_phaseRow_of_scaledReflectedRaw D
    (summable_streamGradientKernelTwo hμ 1) periodicB2A2WeakConstant_ne_top
    (hasWeakType_one_one_periodicB2A2Kernel_mass_uniform hμ)
    (-(SquareIce.Stream.faceScale : ℂ)) rawStepZeroOne
    (streamGradientKernelTwo_one_reindex_finiteP hμ) hf

/-- Actual untruncated B2A2 north phase-gradient row at weak `(1,1)`, with
its positive face sign and north translation retained. -/
theorem wnorm_streamGradientKernelTwo_three_weak_one
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    {f : Ω → ℂ} (hf : MemLp f 1 (law D)) :
    wnorm (fun x => ∑' z : Lattice, streamGradientKernelTwo μ 3 z *
      f (augTranslate z x)) 1 (law D) ≤
      (2 * (‖(SquareIce.Stream.faceScale : ℂ)‖ₑ *
        (2 * (ENNReal.ofReal b2A2TightHighL1Bound + b2A2LowWeakConstant)))) *
        eLpNorm f 1 (law D) :=
  wnorm_phaseRow_of_scaledReflectedRaw D
    (summable_streamGradientKernelTwo hμ 3) periodicB2A2WeakConstant_ne_top
    (hasWeakType_one_one_periodicB2A2Kernel_mass_uniform hμ)
    (SquareIce.Stream.faceScale : ℂ) rawNorthFiniteP
    (streamGradientKernelTwo_three_reindex_finiteP hμ) hf


/-- Operator-form general untruncated weak phase-row transference. -/
theorem hasWeakType_phaseRow_of_scaledReflectedRaw
    (D : StationaryModel) {KLat : Lattice → ℂ} (hKLat : Summable KLat)
    {K : TwoIndex → ℂ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hraw : HasWeakType (kernelConvolution K) 1 1 Measure.count Measure.count C)
    (A : ℂ) (a : TwoIndex)
    (hrepr : ∀ n, KLat (finTwoArrowEquiv ℤ n) = A * K (-(n - a))) :
    HasWeakType (fun f x => ∑' z : Lattice, KLat z * f (augTranslate z x))
      1 1 (law D) (law D) (2 * (‖A‖ₑ * C)) := by
  let KRow : TwoIndex → ℂ := fun n => KLat (finTwoArrowEquiv ℤ n)
  have hKRow : Summable KRow := summable_raw_row_finiteP hKLat
  have hscaled := SquareIce.Transference.Weak.hasWeakType_scaledReflectedConvolution
    hraw A a
  have hrow : HasWeakType (kernelConvolution KRow) 1 1
      Measure.count Measure.count (‖A‖ₑ * C) := by
    have heq : KRow = fun n => A * K (-(n - a)) := by
      funext n
      exact hrepr n
    rw [heq]
    convert hscaled using 1
    funext f n
    rw [scaledReflectedConvolution]
    exact kernelConvolution_const_mul A (fun k => K (-(k - a))) f n
  have htop : ‖A‖ₑ * C ≠ ∞ := by finiteness [hC]
  have hKRef : Summable (rawReflect KRow) := summable_rawReflect hKRow
  have hrawRef : HasWeakType (kernelConvolution (rawReflect KRow)) 1 1
      Measure.count Measure.count (‖A‖ₑ * C) :=
    hasWeakType_kernelConvolution_rawReflect_weak hrow
  have hmain := SquareIce.Transference.Weak.hasWeakType_actionConvolution_twoIndex
    (measurePreserving_phaseTwoIndexAction D) hKRef htop hrawRef
  have hdict : actionConvolution (rawReflect KRow) = fun f x =>
      ∑' z : Lattice, KLat z * f (augTranslate z x) := by
    funext f
    exact actionConvolution_rawReflect_eq_lattice KRow KLat
      (fun z => by simp [KRow]) f
  rw [hdict] at hmain
  exact hmain

/-- Genuine `HasWeakType` for the untruncated B2A2 diagonal phase-gradient
row, for arbitrary phase-`L¹` inputs. -/
theorem hasWeakType_streamGradientKernelTwo_one_weak_one
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (fun f x => ∑' z : Lattice, streamGradientKernelTwo μ 1 z *
      f (augTranslate z x)) 1 1 (law D) (law D)
      (2 * (‖-(SquareIce.Stream.faceScale : ℂ)‖ₑ *
        (2 * (ENNReal.ofReal b2A2TightHighL1Bound + b2A2LowWeakConstant)))) :=
  hasWeakType_phaseRow_of_scaledReflectedRaw D
    (summable_streamGradientKernelTwo hμ 1) periodicB2A2WeakConstant_ne_top
    (hasWeakType_one_one_periodicB2A2Kernel_mass_uniform hμ)
    (-(SquareIce.Stream.faceScale : ℂ)) rawStepZeroOne
    (streamGradientKernelTwo_one_reindex_finiteP hμ)

/-- Genuine `HasWeakType` for the untruncated B2A2 north phase-gradient row,
with the positive sign and north displacement retained. -/
theorem hasWeakType_streamGradientKernelTwo_three_weak_one
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (fun f x => ∑' z : Lattice, streamGradientKernelTwo μ 3 z *
      f (augTranslate z x)) 1 1 (law D) (law D)
      (2 * (‖(SquareIce.Stream.faceScale : ℂ)‖ₑ *
        (2 * (ENNReal.ofReal b2A2TightHighL1Bound + b2A2LowWeakConstant)))) :=
  hasWeakType_phaseRow_of_scaledReflectedRaw D
    (summable_streamGradientKernelTwo hμ 3) periodicB2A2WeakConstant_ne_top
    (hasWeakType_one_one_periodicB2A2Kernel_mass_uniform hμ)
    (SquareIce.Stream.faceScale : ℂ) rawNorthFiniteP
    (streamGradientKernelTwo_three_reindex_finiteP hμ)

end

end SquareIce.InfiniteVolume.PhaseAugmented.WeakOneTransference
