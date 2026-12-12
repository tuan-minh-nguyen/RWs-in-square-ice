import SquareIce.Probability.Whitt.GridMesh
import SquareIce.Probability.Whitt.Scalar.Sampling
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # Monotonicity of a continuous compensator of finite variation

If both `M` and `M² - B` are martingales, then `B` is a submartingale. For
continuous paths of locally bounded variation we prove that `B` is almost
surely nondecreasing. We stop on deterministic partitions at a fixed total
variation, without any integrability assumption on the total variation.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal

namespace SquareIce.Whitt

noncomputable section

namespace Compensator

private def neg (K v x : ℝ) := if v ≤ K then max (-x) 0 else 0
private def step (K v d : ℝ) := if v ≤ K then min |d| K else 0
private def up (K v d : ℝ) := if 0 ≤ d then step K v d else 0

private lemma step_bounds {K : ℝ} (hK : 0 ≤ K) (v d : ℝ) :
    0 ≤ step K v d ∧ step K v d ≤ K ∧ step K v d ≤ |d| := by
  unfold step
  split
  · exact ⟨le_min (abs_nonneg _) hK, min_le_right _ _, min_le_left _ _⟩
  · exact ⟨le_rfl, hK, abs_nonneg _⟩

private lemma neg_bounds {K v x : ℝ} (hK : 0 ≤ K) (hx : |x| ≤ v) :
    0 ≤ neg K v x ∧ neg K v x ≤ K := by
  unfold neg
  split
  · exact ⟨le_max_right _ _, max_le ((neg_le_abs x).trans (hx.trans ‹v ≤ K›)) hK⟩
  · exact ⟨le_rfl, hK⟩

/-- The term in `z - y` accounts for a possible overshoot of the variation
bound. We will take `z` equal to the terminal value of the submartingale. -/
private lemma neg_step {K v x : ℝ} (hK : 1 ≤ K) (hx : |x| ≤ v) (y z : ℝ) :
    neg K (v + |y - x|) y ^ 2 ≤
      neg K v x ^ 2 - 2 * (neg K v x * (y - x)) -
      2 * (up K v (y - x) ^ 2 * (z - y)) +
      step K v (y - x) ^ 2 * (1 + 2 * (|z| + K)) := by
  have hK0 : 0 ≤ K := by linarith
  have hv : 0 ≤ v := (abs_nonneg _).trans hx
  have hn := neg_bounds hK0 hx
  have hbase : neg K (v + |y - x|) y ^ 2 ≤
      neg K v x ^ 2 - 2 * (neg K v x * (y - x)) +
      step K v (y - x) ^ 2 + 2 * (up K v (y - x) ^ 2 * (y + K)) := by
    by_cases hvK : v ≤ K
    · have hpos : 0 ≤ up K v (y - x) ^ 2 * (y + K) := by
        unfold up
        split
        · exact mul_nonneg (sq_nonneg _) (by linarith [abs_le.mp hx])
        · simp
      by_cases hd : |y - x| ≤ K
      · have hsq : neg K (v + |y - x|) y ^ 2 ≤ (neg K v x - (y-x)) ^ 2 := by
          by_cases h : v + |y - x| ≤ K
          · rw [neg, if_pos h]
            by_cases hy : 0 ≤ y
            · rw [max_eq_right (neg_nonpos.mpr hy), zero_pow (by decide : 2 ≠ 0)]
              exact sq_nonneg _
            · rw [max_eq_left (by linarith : 0 ≤ -y)]
              apply pow_le_pow_left₀ (by linarith)
              rw [neg, if_pos hvK]
              linarith [le_max_left (-x) (0 : ℝ)]
          · simpa [neg, h] using sq_nonneg (neg K v x - (y - x))
        rw [step, if_pos hvK, min_eq_left hd, sq_abs]
        nlinarith only [hpos, hsq]
      · have h : ¬v + |y-x| ≤ K := by linarith
        rw [neg, if_neg h, zero_pow (by decide : 2 ≠ 0)]
        by_cases hdy : 0 ≤ y - x
        · have ha := mul_le_mul_of_nonneg_right
            (hn.2.trans (show K ≤ K^2 by nlinarith)) hdy
          have hb := mul_le_mul_of_nonneg_left (show y-x ≤ y+K by linarith [abs_le.mp hx])
            (sq_nonneg K)
          rw [up, if_pos hdy, step, if_pos hvK, min_eq_right (not_le.mp hd).le]
          nlinarith only [ha, hb, sq_nonneg (neg K v x), sq_nonneg K]
        · have ha := mul_nonpos_of_nonneg_of_nonpos hn.1 (not_le.mp hdy).le
          nlinarith only [ha, hpos, sq_nonneg (neg K v x), sq_nonneg (step K v (y - x))]
    · have h : ¬v + |y-x| ≤ K := by linarith [abs_nonneg (y-x)]
      simp [neg, step, up, h, hvK]
  have hup : up K v (y-x) ^ 2 ≤ step K v (y-x) ^ 2 := by
    unfold up
    split
    · exact le_rfl
    · simpa using sq_nonneg (step K v (y-x))
  have ha := mul_le_mul_of_nonneg_left (show z + K ≤ |z| + K by linarith [le_abs_self z])
    (sq_nonneg (up K v (y-x)))
  have hb := mul_le_mul_of_nonneg_right hup (show 0 ≤ |z| + K by positivity)
  nlinarith only [ha, hb, hbase]

private def variation (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, |f (i+1) - f i|

private lemma abs_sub_le_variation (f : ℕ → ℝ) (j : ℕ) : |f j - f 0| ≤ variation f j := by
  rw [← Finset.sum_range_sub f j]
  exact Finset.abs_sum_le_sum_abs _ _

private def error (f : ℕ → ℝ) (K : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, step K (variation f i) (f (i+1) - f i) ^ 2

private lemma error_nonneg (f : ℕ → ℝ) (K : ℝ) (j : ℕ) : 0 ≤ error f K j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma error_le (f : ℕ → ℝ) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (j : ℕ)
    (hstep : ∀ i < j, step K (variation f i) (f (i+1) - f i) ≤ δ) : error f K j ≤ 2 * K * δ := by
  let R (i : ℕ) := step K (variation f i) (f (i+1) - f i)
  have hsum (n : ℕ) : ∑ i ∈ Finset.range n, R i ≤ 2 * K := by
    induction n with
    | zero => simpa using hK
    | succ n ih =>
      rw [Finset.sum_range_succ]
      by_cases hn : variation f n ≤ K
      · have h : ∑ i ∈ Finset.range n, R i ≤ variation f n :=
          Finset.sum_le_sum fun i _ => (step_bounds hK _ _).2.2
        linarith only [h, hn, show R n ≤ K from (step_bounds hK _ _).2.1]
      · simpa [R, step, hn] using ih
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hsum j) hδ)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_left (hstep i (Finset.mem_range.mp hi)) (step_bounds hK _ _).1

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {M B : ℝ≥0 → Ω → ℝ}

open Scalar.MartDiffArray

private lemma integral_mul_increment_nonneg
    (hM : Martingale M F P) (h2 : ∀ t, MemLp (M t) 2 P)
    (hB : Martingale (fun t ω => M t ω ^ 2 - B t ω) F P)
    {s u : ℝ≥0} (hsu : s ≤ u) {W : Ω → ℝ}
    (hw : StronglyMeasurable[F s] W) (hw0 : ∀ ω, 0 ≤ W ω)
    (hi : Integrable (fun ω => W ω * (B u ω - B s ω)) P) :
    0 ≤ ∫ ω, W ω * (B u ω - B s ω) ∂P := by
  have hbi := integrable_compensator h2 hB
  change 0 ≤ ∫ ω, (W * (B u - B s)) ω ∂P
  rw [← integral_condExp (F.le s)]
  refine integral_nonneg_of_ae ?_
  have hnn : (0 : Ω → ℝ) ≤ᵐ[P] P[fun ω => (M u ω - M s ω) ^ 2 | F s] :=
    condExp_nonneg (ae_of_all _ fun _ => sq_nonneg _)
  change Integrable (W * (B u - B s)) P at hi
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hw hi ((hbi u).sub (hbi s)),
    condExp_sq_increment hM h2 hB hsu, hnn] with ω he hq hpos
  rw [he, Pi.mul_apply, ← hq]
  exact mul_nonneg (hw0 ω) hpos

omit [IsProbabilityMeasure P] in
private lemma measurable_compensator (hM : Martingale M F P)
    (hB : Martingale (fun a ω => M a ω ^ 2 - B a ω) F P) (a : ℝ≥0) :
    Measurable[F a] (B a) := by
  have h := (((hM.stronglyMeasurable a).measurable.pow_const 2).sub
    (hB.stronglyMeasurable a).measurable)
  change Measurable[F a] (fun ω => M a ω ^ 2 - (M a ω ^ 2 - B a ω)) at h
  simpa only [sub_sub_cancel] using h

private lemma integral_neg_step {s u t r : ℝ≥0} (hrs : r ≤ s) (hsu : s ≤ u) (hut : u ≤ t)
    (hM : Martingale M F P) (h2 : ∀ a, MemLp (M a) 2 P)
    (hB : Martingale (fun a ω => M a ω ^ 2 - B a ω) F P)
    {K : ℝ} (hK : 1 ≤ K) {v : Ω → ℝ} (hv : Measurable[F s] v)
    (hx : ∀ ω, |B s ω - B r ω| ≤ v ω) :
    let W (ω : Ω) := neg K (v ω) (B s ω - B r ω)
    let R (ω : Ω) := step K (v ω) (B u ω - B s ω)
    let G (ω : Ω) := 1 + 2 * (|B t ω - B r ω| + K)
    let W' (ω : Ω) := neg K (v ω + |B u ω - B s ω|) (B u ω - B r ω)
    Integrable (fun ω => W' ω ^ 2) P ∧ Integrable (fun ω => R ω ^ 2 * G ω) P ∧
    (∫ ω, W' ω ^ 2 ∂P) ≤ (∫ ω, W ω ^ 2 ∂P) + ∫ ω, R ω ^ 2 * G ω ∂P := by
  intro W R G W'
  let U (ω : Ω) := up K (v ω) (B u ω - B s ω)
  have hbi := integrable_compensator h2 hB
  have hm := measurable_compensator hM hB
  have hw : Measurable[F s] W := by
    exact Measurable.ite (measurableSet_le hv measurable_const)
      ((((hm s).sub ((hm r).mono (F.mono hrs) le_rfl)).neg).max measurable_const)
      measurable_const
  have hd := (hm u).sub ((hm s).mono (F.mono hsu) le_rfl)
  have hR : Measurable[F u] R :=
    Measurable.ite (measurableSet_le (hv.mono (F.mono hsu) le_rfl) measurable_const)
      ((continuous_abs.measurable.comp hd).min measurable_const) measurable_const
  have hU : Measurable[F u] U :=
    Measurable.ite (measurableSet_le measurable_const hd) hR measurable_const
  have hw' : Measurable[F u] W' :=
    Measurable.ite (measurableSet_le ((hv.mono (F.mono hsu) le_rfl).add (continuous_abs.measurable.comp hd)) measurable_const)
      ((((hm u).sub ((hm r).mono (F.mono (hrs.trans hsu)) le_rfl)).neg).max measurable_const)
      measurable_const
  have hK0 : 0 ≤ K := by linarith
  have hwb (ω) : 0 ≤ W ω ∧ W ω ≤ K := neg_bounds hK0 (hx ω)
  have hw'b (ω) : 0 ≤ W' ω ∧ W' ω ≤ K :=
    neg_bounds hK0 (by linarith [abs_sub_le (B u ω) (B s ω) (B r ω), hx ω])
  have hrb (ω) : 0 ≤ R ω ∧ R ω ≤ K := by
    exact ⟨(step_bounds hK0 _ _).1, (step_bounds hK0 _ _).2.1⟩
  have hub (ω) : 0 ≤ U ω ∧ U ω ≤ K := by
    unfold U up
    split
    · exact hrb ω
    · exact ⟨le_rfl, hK0⟩
  have bound {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω ∧ f ω ≤ K) : ∀ᵐ ω ∂P, ‖f ω ^ 2‖ ≤ K^2 := by
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (h ω).1 (h ω).2 2
  have hW2 := Integrable.mono' (integrable_const (K^2))
    ((hw.mono (F.le s) le_rfl).pow_const 2).aestronglyMeasurable (bound hwb)
  have hW2' := Integrable.mono' (integrable_const (K^2))
    ((hw'.mono (F.le u) le_rfl).pow_const 2).aestronglyMeasurable (bound hw'b)
  have hWd : Integrable (fun ω => W ω * (B u ω - B s ω)) P :=
    ((hbi u).sub (hbi s)).bdd_mul (hw.mono (F.le s) le_rfl).aestronglyMeasurable
      (c := K) (ae_of_all _ fun ω => (Real.norm_of_nonneg (hwb ω).1).le.trans (hwb ω).2)
  have hUd : Integrable (fun ω => U ω ^ 2 * (B t ω - B u ω)) P :=
    ((hbi t).sub (hbi u)).bdd_mul ((hU.mono (F.le u) le_rfl).pow_const 2).aestronglyMeasurable
      (bound hub)
  have hG : Integrable G P :=
    (integrable_const _).add ((((hbi t).sub (hbi r)).abs.add (integrable_const _)).const_mul _)
  have hRG : Integrable (fun ω => R ω ^ 2 * G ω) P :=
    hG.bdd_mul ((hR.mono (F.le u) le_rfl).pow_const 2).aestronglyMeasurable (bound hrb)
  refine ⟨hW2', hRG, ?_⟩
  have ha := integral_mul_increment_nonneg hM h2 hB hsu hw.stronglyMeasurable
    (fun ω => (hwb ω).1) hWd
  have hb := integral_mul_increment_nonneg hM h2 hB hut (hU.pow_const 2).stronglyMeasurable
    (fun _ => sq_nonneg _) hUd
  calc
    _ ≤ ∫ ω, W ω ^ 2 - 2 * (W ω * (B u ω - B s ω)) - 2 * (U ω ^ 2 * (B t ω - B u ω)) +
        R ω ^ 2 * G ω ∂P := by
      refine integral_mono hW2' (((hW2.sub' (hWd.const_mul 2)).sub' (hUd.const_mul 2)).add hRG) ?_
      intro ω
      simpa only [sub_sub_sub_cancel_right] using
        neg_step hK (hx ω) (B u ω - B r ω) (B t ω - B r ω)
    _ ≤ _ := by
      rw [integral_add ((hW2.sub' (hWd.const_mul 2)).sub' (hUd.const_mul 2)) hRG,
        integral_sub (hW2.sub' (hWd.const_mul 2)) (hUd.const_mul 2),
        integral_sub hW2 (hWd.const_mul 2), integral_const_mul, integral_const_mul]
      linarith

private lemma integral_neg_le_error
    (hM : Martingale M F P) (h2 : ∀ a, MemLp (M a) 2 P)
    (hB : Martingale (fun a ω => M a ω ^ 2 - B a ω) F P)
    {K : ℝ} (hK : 1 ≤ K) {g : ℕ → ℝ≥0} (hg : Monotone g)
    {t : ℝ≥0} (j : ℕ) (hj : g j ≤ t) :
    let a ω i := B (g i) ω
    let G (ω : Ω) := 1 + 2 * (|B t ω - B (g 0) ω| + K)
    let L (ω : Ω) := neg K (variation (a ω) j) (a ω j - a ω 0) ^ 2
    let E (ω : Ω) := error (a ω) K j * G ω
    Integrable L P ∧ Integrable E P ∧ (∫ ω, L ω ∂P) ≤ ∫ ω, E ω ∂P := by
  let a (ω : Ω) (i : ℕ) := B (g i) ω
  let G (ω : Ω) := 1 + 2 * (|B t ω - B (g 0) ω| + K)
  have hm := measurable_compensator hM hB
  induction j with
  | zero =>
    simp [neg, variation, error]
  | succ j ih =>
    obtain ⟨hi, he, ih⟩ := ih ((hg j.le_succ).trans hj)
    have hv : Measurable[F (g j)] (fun ω => variation (a ω) j) := by
      refine Finset.measurable_fun_sum _ fun i h => continuous_abs.measurable.comp ?_
      have hle : i + 1 ≤ j := Finset.mem_range.mp h
      exact ((hm _).mono (F.mono (hg hle)) le_rfl).sub
        ((hm _).mono (F.mono (hg (Nat.le_of_succ_le hle))) le_rfl)
    obtain ⟨hi', hR, hstep⟩ := integral_neg_step (hg (Nat.zero_le j)) (hg j.le_succ) hj
      hM h2 hB hK hv (fun ω => abs_sub_le_variation (a ω) j)
    dsimp only
    simp only [variation, error, Finset.sum_range_succ, add_mul]
    refine ⟨hi', he.add hR, ?_⟩
    apply le_trans _ (integral_add he hR).symm.le
    exact hstep.trans (add_le_add_left ih _)

private lemma variation_le {f : ℝ≥0 → ℝ} {s t : ℝ≥0} (hv : BoundedVariationOn f (Icc s t))
    {g : ℕ → ℝ≥0} (hg : Monotone g) (h0 : g 0 = s) (j : ℕ) (hj : g j ≤ t) :
    variation (fun i => f (g i)) j ≤ (eVariationOn f (Icc s t)).toReal := by
  have h := eVariationOn.sum_le_of_monotoneOn_Iic (f := f) (n := j) (s := Icc s t)
    (hg.monotoneOn _) (fun i hi => ⟨h0.symm.le.trans (hg (Nat.zero_le i)), (hg hi).trans hj⟩)
  have h' := ENNReal.toReal_mono hv h
  simpa only [variation, edist_dist, Real.dist_eq, ENNReal.toReal_sum
    (fun i _ => ENNReal.ofReal_ne_top), ENNReal.toReal_ofReal (abs_nonneg _)] using h'

private lemma error_tendsto {f : ℝ≥0 → ℝ} {s t : ℝ≥0} (hc : Continuous f)
    {K : ℝ} (hK : 1 ≤ K) {g : ℕ → ℕ → ℝ≥0} (hg : ∀ k, Monotone (g k))
    (h0 : ∀ k, g k 0 = s) (hT : ∀ k, g k k ≤ t)
    (hmesh : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ i < k,
      dist (g k (i+1)) (g k i) < δ) :
    Tendsto (fun k => error (fun i => f (g k i)) K k) atTop (𝓝 0) := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (hc.continuousOn (s := Icc s t))
  have hk : 0 < K := by linarith
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hpos : 0 < ε / (4 * K) := by positivity
  obtain ⟨δ, hδ, hu'⟩ := Metric.uniformContinuousOn_iff.mp hu _ hpos
  filter_upwards [hmesh δ hδ] with k hk'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (error_nonneg _ _ _)]
  refine lt_of_le_of_lt (error_le _ hk.le hpos.le _ ?_) ?_
  · intro i hi
    have hmem (l : ℕ) (hl : l ≤ k) : g k l ∈ Icc s t :=
      ⟨(h0 k).symm.le.trans (hg k (Nat.zero_le l)), (hg k hl).trans (hT k)⟩
    have h := hu' _ (hmem (i+1) hi) _ (hmem i hi.le) (hk' i hi)
    rw [Real.dist_eq] at h
    exact (step_bounds hk.le _ _).2.2.trans h.le
  · field_simp
    linarith

private lemma neg_tendstoInMeasure
    (hM : Martingale M F P) (h2 : ∀ a, MemLp (M a) 2 P)
    (hB : Martingale (fun a ω => M a ω ^ 2 - B a ω) F P)
    (hc : ∀ ω, Continuous (fun t => B t ω))
    {s t : ℝ≥0} {K : ℝ} (hK : 1 ≤ K)
    {g : ℕ → ℕ → ℝ≥0} (hg : ∀ k, Monotone (g k)) (h0 : ∀ k, g k 0 = s)
    (hT : ∀ k, g k k ≤ t)
    (hmesh : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ i < k,
      dist (g k (i+1)) (g k i) < δ) :
    TendstoInMeasure P (fun k ω =>
      neg K (variation (fun i => B (g k i) ω) k) (B (g k k) ω - B s ω) ^ 2) atTop 0 := by
  let a k ω i := B (g k i) ω
  let L (k : ℕ) (ω : Ω) := neg K (variation (a k ω) k) (B (g k k) ω - B s ω) ^ 2
  let G (ω : Ω) := 1 + 2 * (|B t ω - B s ω| + K)
  let E k ω := error (a k ω) K k * G ω
  have hK0 : 0 ≤ K := by linarith
  have hG0 (ω : Ω) : 0 ≤ G ω := by unfold G; positivity
  have hbi := integrable_compensator h2 hB
  have hG : Integrable G P :=
    (integrable_const _).add ((((hbi t).sub (hbi s)).abs.add (integrable_const _)).const_mul _)
  have hest (k : ℕ) : Integrable (L k) P ∧ Integrable (E k) P ∧
      (∫ ω, L k ω ∂P) ≤ ∫ ω, E k ω ∂P := by
    simpa only [h0 k, L, E, G, a] using integral_neg_le_error hM h2 hB hK (hg k) k (hT k)
  have hE : Tendsto (fun k => ∫ ω, E k ω ∂P) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := P)]
    refine tendsto_integral_of_dominated_convergence (fun ω => (2*K*K) * G ω)
      (fun k => (hest k).2.1.aestronglyMeasurable) (hG.const_mul _) ?_ ?_
    · intro k
      filter_upwards with ω
      rw [Real.norm_of_nonneg (show 0 ≤ E k ω from mul_nonneg (error_nonneg _ _ _) (hG0 ω))]
      exact mul_le_mul_of_nonneg_right
        (error_le _ hK0 hK0 _ fun _ _ => (step_bounds hK0 _ _).2.1) (hG0 ω)
    · filter_upwards with ω
      simpa only [zero_mul] using
        (error_tendsto (hc ω) hK hg h0 hT hmesh).mul_const (G ω)
  change TendstoInMeasure P L atTop 0
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hlim := hE.div_const ε
  rw [zero_div] at hlim
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_) hlim
  rw [le_div_iff₀ hε, mul_comm]
  have hL0 (ω : Ω) : 0 ≤ L k ω := sq_nonneg _
  simp only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hL0 _)]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hL0) (hest k).1 _).trans (hest k).2.2

private lemma compensator_ae_le
    (hM : Martingale M F P) (h2 : ∀ t, MemLp (M t) 2 P)
    (hB : Martingale (fun t ω => M t ω ^ 2 - B t ω) F P)
    (hc : ∀ ω, Continuous (fun t => B t ω))
    (hv : ∀ ω, LocallyBoundedVariationOn (fun t => B t ω) univ)
    {s t : ℝ≥0} (hst : s ≤ t) : B s ≤ᵐ[P] B t := by
  let g k i := s + regularGrid (t-s) k i
  have hg k : Monotone (g k) := fun _ _ h => add_le_add_right (regularGrid_mono _ k h) s
  have h0 k : g k 0 = s := by simp [g]
  have hT k : g k k ≤ t := by
    unfold g
    exact (add_le_add_right (regularGrid_end_le _ k) _).trans_eq (add_tsub_cancel_of_le hst)
  have hmesh : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ i < k, dist (g k (i+1)) (g k i) < δ := by
    intro δ hδ
    filter_upwards [regularGrid_mesh (t-s) δ hδ] with k hk
    intro i hi
    simpa only [g, NNReal.dist_eq, NNReal.coe_add, add_sub_add_left_eq_sub] using hk i hi
  have haux (l : ℕ) : ∀ᵐ ω ∂P, (eVariationOn (fun a => B a ω) (Icc s t)).toReal ≤ (l : ℝ) + 1 →
      B s ω ≤ B t ω := by
    have h := neg_tendstoInMeasure hM h2 hB hc (show (1 : ℝ) ≤ (l : ℝ) + 1 by simp) hg h0 hT hmesh
    obtain ⟨φ, hφ, hlim⟩ := h.exists_seq_tendsto_ae
    filter_upwards [hlim] with ω hω
    intro hK
    have hv' : BoundedVariationOn (fun a => B a ω) (Icc s t) := by
      simpa only [univ_inter] using hv ω s t (mem_univ _) (mem_univ _)
    have htend : Tendsto (fun _ : ℕ => max (-(B t ω - B s ω)) 0 ^ 2) atTop (𝓝 0) := by
      refine hω.congr' ?_
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with i hi
      have he : g (φ i) (φ i) = t := by
        unfold g
        rw [regularGrid_end _ hi, add_tsub_cancel_of_le hst]
      rw [neg, if_pos ((variation_le hv' (hg _) (h0 _) _ (hT _)).trans hK), he]
    have hval := tendsto_nhds_unique htend tendsto_const_nhds
    have hm : max (-(B t ω - B s ω)) 0 = 0 := by nlinarith
    linarith [le_max_left (-(B t ω - B s ω)) 0]
  filter_upwards [ae_all_iff.mpr haux] with ω hω
  obtain ⟨n, hn⟩ := exists_nat_gt (eVariationOn (fun a => B a ω) (Icc s t)).toReal
  exact hω n (by linarith)

end Compensator

/-- A continuous finite-variation compensator of the square of a square-integrable
martingale is nondecreasing almost surely. -/
theorem monotone_compensator {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {M B : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F P) (h2 : ∀ t, MemLp (M t) 2 P)
    (hB : Martingale (fun t ω => M t ω ^ 2 - B t ω) F P)
    (hc : ∀ ω, Continuous (fun t => B t ω))
    (hv : ∀ ω, LocallyBoundedVariationOn (fun t => B t ω) univ) :
    ∀ᵐ ω ∂P, Monotone (fun t => B t ω) := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let _ : Countable s := hs
  have hpair (a b : s) : ∀ᵐ ω ∂P, a.val ≤ b.val → B a ω ≤ B b ω := by
    by_cases hab : a.val ≤ b.val
    · filter_upwards [Compensator.compensator_ae_le hM h2 hB hc hv hab] with ω hω
      exact fun _ => hω
    · simp [hab]
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (hpair a)] with ω hω
  intro a b hab
  rcases hab.eq_or_lt with h|h
  · exact h ▸ le_rfl
  by_contra! hbad
  have hU : IsOpen {p : ℝ≥0 × ℝ≥0 | p.1 < p.2 ∧ B p.2 ω < B p.1 ω} :=
    (isOpen_lt continuous_fst continuous_snd).inter
      (isOpen_lt ((hc ω).comp continuous_snd) ((hc ω).comp continuous_fst))
  obtain ⟨⟨c, d⟩, ⟨hc', hd'⟩, hcd, hbad'⟩ := (hd.prod hd).exists_mem_open hU ⟨(a,b), h, hbad⟩
  exact hbad'.not_ge (hω ⟨c, hc'⟩ ⟨d, hd'⟩ hcd.le)

end
end SquareIce.Whitt
