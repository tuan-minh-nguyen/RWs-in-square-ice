import Mathlib.Data.Pi.Interval
import SquareIce.Analysis.Multipliers.FirstFamilyLpBridge

/-!
# Finite-window Calderón--Coifman--Weiss transference

The raw convolution orientation is `K (n - m) * a m`. The corresponding
observable at displacement `z` is evaluated at `(-z) +ᵥ x`.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.Transference

noncomputable section

/-- Raw discrete convolution, with the same orientation as `kernelConvolution`. -/
def discreteConvolution {G : Type*} [Sub G] (K a : G → ℂ) (n : G) : ℂ :=
  ∑' m, K (n - m) * a m

/-- A finite-support observable convolution for a measure-preserving action. -/
def finiteActionConvolution {G Ω : Type*} [Neg G] [VAdd G Ω]
    (K : G → ℂ) (S : Finset G) (f : Ω → ℂ) (x : Ω) : ℂ :=
  ∑ z ∈ S, K z * f ((-z) +ᵥ x)

/-- Truncate an orbit vector to a finite set. -/
def orbitIndicator {G Ω : Type*} [VAdd G Ω] [Zero G]
    (S : Finset G) (f : Ω → ℂ) (x : Ω) (n : G) : ℂ := by
  classical
  exact if n ∈ S then f (n +ᵥ x) else 0

lemma discreteConvolution_eq_kernelConvolution
    (K a : (Fin 2 → ℤ) → ℂ) (n : Fin 2 → ℤ) :
    discreteConvolution K a n = MassiveMultiplier.kernelConvolution K a n := rfl

lemma memLp_two_count_orbitIndicator {G Ω : Type*} [Countable G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [VAdd G Ω] [Zero G]
    (S : Finset G) (f : Ω → ℂ) (x : Ω) :
    MemLp (orbitIndicator S f x) 2 Measure.count := by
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
  apply BoundedFiniteSupport.memLp (p := 2) ?_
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

lemma discreteConvolution_eq_sum {G : Type*} [AddCommGroup G]
    {K : G → ℂ} {S : Finset G} (hK : ∀ z ∉ S, K z = 0)
    (a : G → ℂ) (n : G) :
    discreteConvolution K a n = ∑ z ∈ S, K z * a (n - z) := by
  unfold discreteConvolution
  rw [← (Equiv.subLeft n).tsum_eq (fun m => K (n - m) * a m)]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  exact tsum_eq_sum fun z hz => by rw [hK z hz, zero_mul]

lemma discreteConvolution_orbitIndicator_eq {G Ω : Type*} [AddCommGroup G]
    [AddAction G Ω] {K : G → ℂ} {S F H : Finset G}
    (hK : ∀ z ∉ S, K z = 0) (f : Ω → ℂ) (x : Ω)
    (hFH : ∀ n ∈ F, ∀ z ∈ S, n - z ∈ H) {n : G} (hn : n ∈ F) :
    discreteConvolution K (orbitIndicator H f x) n =
      finiteActionConvolution K S f (n +ᵥ x) := by
  classical
  rw [discreteConvolution_eq_sum hK]
  unfold finiteActionConvolution
  apply Finset.sum_congr rfl
  intro z hz
  simp only [orbitIndicator, if_pos (hFH n hn z hz)]
  congr 2
  simp only [vadd_vadd]
  congr 1
  abel

/-- The exact finite orbit average of a square norm. -/
lemma lintegral_orbitIndicator_two {G Ω : Type*} [AddCommGroup G] [AddAction G Ω]
    [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : ∀ n : G, MeasurePreserving (n +ᵥ ·) μ μ)
    (S : Finset G) {f : Ω → ℂ} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ n in (S : Set G), ‖f (n +ᵥ x)‖ₑ ^ 2 ∂Measure.count ∂μ =
      (S.card : ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simp_rw [lintegral_finset, Measure.count_singleton, mul_one]
  rw [lintegral_finsetSum _ (fun n hn => by
    simpa only [Function.comp_apply] using (hf.comp (τ n).measurable).enorm.pow_const 2)]
  calc
    _ = ∑ _n ∈ S, ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
      apply Finset.sum_congr rfl
      intro n hn
      exact (τ n).lintegral_comp (hf.enorm.pow_const 2)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

lemma measurable_finiteActionConvolution {G Ω : Type*} [Neg G] [VAdd G Ω]
    [MeasurableSpace G] [MeasurableSpace Ω]
    (hτ : ∀ z : G, Measurable (fun x : Ω => z +ᵥ x))
    {K : G → ℂ} (S : Finset G) {f : Ω → ℂ} (hf : Measurable f) :
    Measurable (finiteActionConvolution K S f) := by
  apply Finset.measurable_sum
  intro z hz
  exact measurable_const.mul (hf.comp (hτ (-z)))

/-- Finite-window transference of a raw strong-`(2,2)` estimate, with the
same raw constant `C`. -/
theorem window_sq_transfer_bound {G Ω : Type*} [AddCommGroup G] [AddAction G Ω]
    [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (τ : ∀ n : G, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : G → ℂ} {C : ℝ≥0∞} {S F H : Finset G}
    (hraw : HasStrongType (discreteConvolution K) 2 2
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0)
    (hFH : ∀ n ∈ F, ∀ z ∈ S, n - z ∈ H)
    {f : Ω → ℂ} (hf : Measurable f) :
    (F.card : ℝ≥0∞) * eLpNorm (finiteActionConvolution K S f) 2 μ ^ 2 ≤
      C ^ 2 * (H.card : ℝ≥0∞) * eLpNorm f 2 μ ^ 2 := by
  let g := finiteActionConvolution K S f
  have hg : Measurable g := measurable_finiteActionConvolution (fun z =>
    (τ z).measurable) S hf
  have hpoint (x : Ω) :
      ∫⁻ n in (F : Set G),
          ‖discreteConvolution K (orbitIndicator H f x) n‖ₑ ^ 2 ∂Measure.count ≤
        C ^ 2 * ∫⁻ n in (H : Set G), ‖f (n +ᵥ x)‖ₑ ^ 2 ∂Measure.count := by
    have hweak := (eLpNorm_mono_measure (p := 2)
      (discreteConvolution K (orbitIndicator H f x))
      (show Measure.count.restrict (F : Set G) ≤ Measure.count from
        Measure.restrict_le_self)).trans
      (hraw _ (memLp_two_count_orbitIndicator H f x)).2
    have hsquare := pow_le_pow_left₀
      (zero_le (a := eLpNorm (discreteConvolution K (orbitIndicator H f x))
        2 (Measure.count.restrict (F : Set G)))) hweak 2
    rw [mul_pow, sq_eLpNorm_two, sq_eLpNorm_two] at hsquare
    calc
      _ ≤ C ^ 2 * ∫⁻ n, ‖orbitIndicator H f x n‖ₑ ^ 2 ∂Measure.count := hsquare
      _ = C ^ 2 * ∫⁻ n in (H : Set G), ‖f (n +ᵥ x)‖ₑ ^ 2 ∂Measure.count := by
        congr 1
        have hsupport : Function.support
            (fun n => ‖orbitIndicator H f x n‖ₑ ^ 2) ⊆ (H : Set G) := by
          intro n hn
          by_contra hnH
          have hnH' : n ∉ H := hnH
          exact hn (by simp [orbitIndicator, hnH'])
        calc
          _ = ∫⁻ n in (H : Set G), ‖orbitIndicator H f x n‖ₑ ^ 2 ∂Measure.count :=
            (setLIntegral_eq_of_support_subset hsupport).symm
          _ = _ := by
            simp_rw [lintegral_finset, Measure.count_singleton, mul_one]
            apply Finset.sum_congr rfl
            intro n hn
            rw [show orbitIndicator H f x n = f (n +ᵥ x) from by
              simp [orbitIndicator, hn]]
  have hpoint' (x : Ω) :
      ∫⁻ n in (F : Set G), ‖g (n +ᵥ x)‖ₑ ^ 2 ∂Measure.count ≤
        C ^ 2 * ∫⁻ n in (H : Set G), ‖f (n +ᵥ x)‖ₑ ^ 2 ∂Measure.count := by
    calc
      _ = ∫⁻ n in (F : Set G),
          ‖discreteConvolution K (orbitIndicator H f x) n‖ₑ ^ 2 ∂Measure.count := by
        apply setLIntegral_congr_fun F.measurableSet
        intro n hn
        dsimp only
        rw [discreteConvolution_orbitIndicator_eq hK f x hFH hn]
      _ ≤ _ := hpoint x
  have hintegrated := lintegral_mono (μ := μ) hpoint'
  have hright_meas : Measurable (fun x =>
      ∫⁻ n in (H : Set G), ‖f (n +ᵥ x)‖ₑ ^ 2 ∂Measure.count) := by
    simp_rw [lintegral_finset, Measure.count_singleton, mul_one]
    apply Finset.measurable_sum
    intro n hn
    simpa only [Function.comp_apply] using (hf.comp (τ n).measurable).enorm.pow_const 2
  rw [lintegral_const_mul _ hright_meas,
    lintegral_orbitIndicator_two τ F hg, ← sq_eLpNorm_two,
    lintegral_orbitIndicator_two τ H hf, ← sq_eLpNorm_two] at hintegrated
  calc
    _ = (F.card : ℝ≥0∞) * eLpNorm g 2 μ ^ 2 := rfl
    _ ≤ C ^ 2 * ((H.card : ℝ≥0∞) * eLpNorm f 2 μ ^ 2) := hintegrated
    _ = C ^ 2 * (H.card : ℝ≥0∞) * eLpNorm f 2 μ ^ 2 := by ring

lemma memLp_finiteActionConvolution {G Ω : Type*} [Neg G] [VAdd G Ω]
    [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    (τ : ∀ n : G, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : G → ℂ} (S : Finset G) {f : Ω → ℂ} (hf : MemLp f p μ) :
    MemLp (finiteActionConvolution K S f) p μ := by
  apply memLp_finset_sum
  intro z hz
  simpa only [Function.comp_apply] using
    (hf.comp_measurePreserving (τ (-z))).const_mul (K z)

/-- The limiting step in Coifman--Weiss transference.  If the input/output
window cardinalities are asymptotic, the exact raw strong-`(2,2)` constant is
retained. -/
theorem eLpNorm_finiteActionConvolution_sq_le_of_windows_tendsto
    {G Ω : Type*} [AddCommGroup G] [AddAction G Ω]
    [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (τ : ∀ n : G, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : G → ℂ} {C : ℝ≥0∞} (hC : C ≠ ∞) (S : Finset G)
    (F H : ℕ → Finset G) (hF : ∀ N, (F N).Nonempty)
    (hraw : HasStrongType (discreteConvolution K) 2 2
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0)
    (hFH : ∀ N, ∀ n ∈ F N, ∀ z ∈ S, n - z ∈ H N)
    (hcard : Tendsto (fun N => (H N).card / (F N).card : ℕ → ℝ)
      atTop (𝓝 1))
    {f : Ω → ℂ} (hfm : Measurable f) (hf : MemLp f 2 μ) :
    eLpNorm (finiteActionConvolution K S f) 2 μ ^ 2 ≤
      C ^ 2 * eLpNorm f 2 μ ^ 2 := by
  let g := finiteActionConvolution K S f
  have hg : MemLp g 2 μ := memLp_finiteActionConvolution τ S hf
  have htop (N : ℕ) : C ^ 2 * (H N).card * eLpNorm f 2 μ ^ 2 ≠ ∞ := by
    finiteness [hC, hf.eLpNorm_ne_top]
  have hupper (N : ℕ) :
      (eLpNorm g 2 μ ^ 2).toReal ≤
        C.toReal ^ 2 * ((H N).card / (F N).card : ℝ) *
          (eLpNorm f 2 μ ^ 2).toReal := by
    have hwin := window_sq_transfer_bound τ hraw hK (hFH N) hfm
    have hreal := ENNReal.toReal_mono (htop N) hwin
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_natCast] at hreal
    have hpos : (0 : ℝ) < (F N).card := by
      exact_mod_cast (Finset.card_pos.mpr (hF N))
    calc
      _ ≤ (C.toReal ^ 2 * (H N).card * (eLpNorm f 2 μ ^ 2).toReal) /
          (F N).card := by
        apply (le_div_iff₀ hpos).2
        simpa only [ENNReal.toReal_pow, mul_comm, mul_left_comm, mul_assoc] using hreal
      _ = _ := by field_simp <;> ring
  have ht : Tendsto (fun N =>
      C.toReal ^ 2 * ((H N).card / (F N).card : ℝ) *
        (eLpNorm f 2 μ ^ 2).toReal) atTop
      (𝓝 (C.toReal ^ 2 * (1 : ℝ) * (eLpNorm f 2 μ ^ 2).toReal)) :=
    (hcard.const_mul (C.toReal ^ 2)).mul_const (eLpNorm f 2 μ ^ 2).toReal
  have hreal : (eLpNorm g 2 μ ^ 2).toReal ≤
      (C ^ 2 * eLpNorm f 2 μ ^ 2).toReal := by
    have hle := ge_of_tendsto ht (Eventually.of_forall hupper)
    simpa only [mul_one, ENNReal.toReal_mul, ENNReal.toReal_pow] using hle
  exact (ENNReal.toReal_le_toReal
    (by finiteness [hg.eLpNorm_ne_top]) (by finiteness [hC, hf.eLpNorm_ne_top])).mp hreal

/-- A symmetric square window on `TwoIndex`. -/
def squareWindow (N : ℕ) : Finset MassiveMultiplier.TwoIndex :=
  Finset.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))

lemma squareWindow_nonempty (N : ℕ) : (squareWindow N).Nonempty := by
  refine ⟨0, Finset.mem_Icc.mpr ⟨fun i => by simp, fun i => by simp⟩⟩

lemma card_squareWindow (N : ℕ) : (squareWindow N).card = (2 * N + 1) ^ 2 := by
  unfold squareWindow
  rw [Pi.card_Icc]
  have h : ((N : ℤ) + 1 + N).toNat = 2 * N + 1 := by
    rw [show (N : ℤ) + 1 + N = ((2 * N + 1 : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  simp [Int.card_Icc, pow_two, h]

/-- Coordinatewise `natAbs` bound for a finite subset of `TwoIndex`. -/
def supportRadius (S : Finset MassiveMultiplier.TwoIndex) : ℕ :=
  S.sup fun z => max (z 0).natAbs (z 1).natAbs

lemma mem_supportRadius_le {S : Finset MassiveMultiplier.TwoIndex}
    {z : MassiveMultiplier.TwoIndex} (hz : z ∈ S) (i : Fin 2) :
    (z i).natAbs ≤ supportRadius S := by
  refine le_trans (le_trans ?_ (Finset.le_sup (f := fun z =>
    max (z 0).natAbs (z 1).natAbs) hz)) (le_rfl)
  fin_cases i <;> simp

lemma mem_squareWindow_sub_of_mem {S : Finset MassiveMultiplier.TwoIndex}
    {N : ℕ} {n z : MassiveMultiplier.TwoIndex}
    (hn : n ∈ squareWindow N) (hz : z ∈ S) :
    n - z ∈ squareWindow (N + supportRadius S) := by
  rw [squareWindow, Finset.mem_Icc] at hn ⊢
  have hz' : |z 0| ≤ (supportRadius S : ℤ) ∧
      |z 1| ≤ (supportRadius S : ℤ) := by
    constructor <;>
      rw [← Int.natCast_natAbs] <;>
      exact_mod_cast mem_supportRadius_le hz _
  rcases abs_le.mp hz'.1 with ⟨hz0l, hz0u⟩
  rcases abs_le.mp hz'.2 with ⟨hz1l, hz1u⟩
  have hn0:= hn.1 0
  have hn0' := hn.2 0
  have hn1 := hn.1 1
  have hn1' := hn.2 1
  constructor <;> intro i <;> fin_cases i <;> dsimp at *
  all_goals push_cast at *
  all_goals omega

/-- The enlarged square window contains the whole raw support window. -/
lemma squareWindow_sub_mem_enlarged {S : Finset MassiveMultiplier.TwoIndex}
    (N : ℕ) (n : MassiveMultiplier.TwoIndex) (hn : n ∈ squareWindow N)
    (z : MassiveMultiplier.TwoIndex) (hz : z ∈ S) :
    n - z ∈ squareWindow (N + supportRadius S) :=
  mem_squareWindow_sub_of_mem hn hz

/-- Explicit Følner ratios for the square windows. -/
lemma tendsto_squareWindow_card_div (R : ℕ) :
    Tendsto (fun N => (squareWindow (N + R)).card / (squareWindow N).card : ℕ → ℝ)
      atTop (𝓝 1) := by
  have hbase := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hsmall : Tendsto (fun N : ℕ => 1 / (2 * (N : ℝ) + 1)) atTop (𝓝 0) := by
    refine squeeze_zero' (f := fun N : ℕ => 1 / (2 * (N : ℝ) + 1))
      (g := fun N : ℕ => 1 / ((N : ℝ) + 1)) ?_ ?_ hbase
    · filter_upwards with N
      positivity
    · filter_upwards with N
      have hp₁ : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hp₂ : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
      apply (div_le_div_iff₀ hp₂ hp₁).2
      nlinarith
  have hq : Tendsto (fun N : ℕ => 2 * (R : ℝ) * (1 / (2 * (N : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using hsmall.const_mul (2 * (R : ℝ))
  have hlim : Tendsto (fun N : ℕ =>
      (1 + 2 * (R : ℝ) * (1 / (2 * (N : ℝ) + 1))) ^ 2) atTop (𝓝 1) := by
    simpa using (hq.const_add (1 : ℝ)).pow 2
  apply hlim.congr'
  filter_upwards with N
  simp only [card_squareWindow]
  push_cast
  have hd : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hd]
  <;> ring

/-- The same limiting transference theorem in unsquared strong-`(2,2)` form. -/
theorem eLpNorm_finiteActionConvolution_le_of_windows_tendsto
    {G Ω : Type*} [AddCommGroup G] [AddAction G Ω]
    [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (τ : ∀ n : G, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : G → ℂ} {C : ℝ≥0∞} (hC : C ≠ ∞) (S : Finset G)
    (F H : ℕ → Finset G) (hF : ∀ N, (F N).Nonempty)
    (hraw : HasStrongType (discreteConvolution K) 2 2
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0)
    (hFH : ∀ N, ∀ n ∈ F N, ∀ z ∈ S, n - z ∈ H N)
    (hcard : Tendsto (fun N => (H N).card / (F N).card : ℕ → ℝ)
      atTop (𝓝 1))
    {f : Ω → ℂ} (hfm : Measurable f) (hf : MemLp f 2 μ) :
    eLpNorm (finiteActionConvolution K S f) 2 μ ≤ C * eLpNorm f 2 μ := by
  have hg := memLp_finiteActionConvolution (K := K) τ S hf
  have hsq := eLpNorm_finiteActionConvolution_sq_le_of_windows_tendsto
    τ hC S F H hF hraw hK hFH hcard hfm hf
  have htop : C ^ 2 * eLpNorm f 2 μ ^ 2 ≠ ∞ := by
    finiteness [hC, hf.eLpNorm_ne_top]
  have hsr := ENNReal.toReal_mono htop hsq
  have hsquareReal : (eLpNorm (finiteActionConvolution K S f) 2 μ).toReal ^ 2 ≤
      ((C * eLpNorm f 2 μ).toReal) ^ 2 := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, mul_pow] using hsr
  have hreal := (pow_le_pow_iff_left₀
    (ENNReal.toReal_nonneg) (ENNReal.toReal_nonneg) (by norm_num : (2 : ℕ) ≠ 0)).mp hsquareReal
  exact (ENNReal.toReal_le_toReal hg.eLpNorm_ne_top
    (by finiteness [hC, hf.eLpNorm_ne_top])).mp hreal

/-- Concrete finite-support `L²` action transference on `TwoIndex`, with no
assumed window sequence: explicit square boxes supply the Følner limit. -/
theorem eLpNorm_finiteActionConvolution_twoIndex_le
    {Ω : Type*} [MeasurableSpace Ω] [AddAction MassiveMultiplier.TwoIndex Ω]
    {μ : Measure Ω} [SFinite μ]
    (τ : ∀ n : MassiveMultiplier.TwoIndex,
      MeasurePreserving (n +ᵥ ·) μ μ)
    {K : MassiveMultiplier.TwoIndex → ℂ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (S : Finset MassiveMultiplier.TwoIndex)
    (hraw : HasStrongType (discreteConvolution K) 2 2
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0)
    {f : Ω → ℂ} (hfm : Measurable f) (hf : MemLp f 2 μ) :
    eLpNorm (finiteActionConvolution K S f) 2 μ ≤ C * eLpNorm f 2 μ :=
  eLpNorm_finiteActionConvolution_le_of_windows_tendsto τ hC S squareWindow
    (fun N => squareWindow (N + supportRadius S)) squareWindow_nonempty hraw hK
    (fun _ n hn z hz => squareWindow_sub_mem_enlarged _ n hn z hz)
    (tendsto_squareWindow_card_div (supportRadius S)) hfm hf

/-- Full `HasStrongType` form, including genuinely AE-defined `MemLp`
observables rather than only globally measurable representatives. -/
theorem hasStrongType_finiteActionConvolution_twoIndex
    {Ω : Type*} [MeasurableSpace Ω] [AddAction MassiveMultiplier.TwoIndex Ω]
    {μ : Measure Ω} [SFinite μ]
    (τ : ∀ n : MassiveMultiplier.TwoIndex, MeasurePreserving (n +ᵥ ·) μ μ)
    {K : MassiveMultiplier.TwoIndex → ℂ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (S : Finset MassiveMultiplier.TwoIndex)
    (hraw : HasStrongType (discreteConvolution K) 2 2
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0) :
    HasStrongType (finiteActionConvolution K S) 2 2 μ μ C := by
  intro f hf
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hgm : Measurable g := hf.aestronglyMeasurable.measurable_mk
  have hg : MemLp g 2 μ := MemLp.ae_eq hfg hf
  have hbound := eLpNorm_finiteActionConvolution_twoIndex_le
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
    eLpNorm (finiteActionConvolution K S f) 2 μ =
        eLpNorm (finiteActionConvolution K S g) 2 μ := eLpNorm_congr_ae heq.symm
    _ ≤ C * eLpNorm g 2 μ := hbound
    _ = C * eLpNorm f 2 μ := by rw [eLpNorm_congr_ae hfg.symm]

end

end SquareIce.Transference
