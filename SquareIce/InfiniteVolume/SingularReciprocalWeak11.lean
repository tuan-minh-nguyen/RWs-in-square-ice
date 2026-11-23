import Carleson.TwoSidedCarleson.WeakCalderonZygmund
import Carleson.ToMathlib.RealInterpolation.Main
import SquareIce.Analysis.SingularReciprocalDuality

/-!
# Weak (1,1) bound for the literal discrete reciprocal convolution

The Calderón--Zygmund and Marcinkiewicz engines are compiled from
`fpvandoorn/carleson`, commit `7ffacc834e6cbd6bd75bd78b890a275eae7a2d29`
(Apache-2.0), using the local source/build under `.scratch/`.  The instances and
kernel estimates in this file are new for the SquareIce problem.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Metric

namespace DiscreteMikhlin

noncomputable section

/-- Counting measure is the ambient measure used for the discrete CZ theorem. -/
noncomputable def intCountMeasure : Measure ℤ := Measure.count

local instance intCountMeasureSpace : MeasureSpace ℤ := ⟨intCountMeasure⟩

lemma volume_int_eq_count (s : Set ℤ) :
    (volume : Measure ℤ) s = Measure.count s := rfl

lemma volume_int_eq_count_measure : (volume : Measure ℤ) = Measure.count := rfl

lemma count_int_ball (x : ℤ) (r : ℝ) :
    (volume : Measure ℤ) (Metric.ball x r) =
      ((⌈(x : ℝ) + r⌉ - ⌊(x : ℝ) - r⌋ - 1).toNat : ℝ≥0∞) := by
  rw [volume_int_eq_count, Int.ball_eq_Ioo, Measure.count_apply measurableSet_Ioo]
  rw [Set.encard_eq_coe_toFinset_card]
  simp

/-- The standard integer metric with counting measure is doubling with constant
`sixteen`.  This elementary estimate uses the exact interval formula for a ball. -/
lemma count_int_ball_two_le_sixteen (x : ℤ) (r : ℝ) (hr : 0 < r) :
    (volume : Measure ℤ) (Metric.ball x (2 * r)) ≤
      16 * (volume : Measure ℤ) (Metric.ball x r) := by
  rw [count_int_ball, count_int_ball]
  let a : ℤ := ⌊(x : ℝ) - r⌋
  let b : ℤ := ⌈(x : ℝ) + r⌉
  let c : ℤ := ⌈(x : ℝ) + 2 * r⌉
  let d : ℤ := ⌊(x : ℝ) - 2 * r⌋
  have ha : (a : ℝ) ≤ (x : ℝ) - r := by exact Int.floor_le _
  have hb : (x : ℝ) + r ≤ (b : ℝ) := by exact Int.le_ceil _
  have hc : (c : ℝ) < (x : ℝ) + 2 * r + 1 := by exact Int.ceil_lt_add_one _
  have hd : (x : ℝ) - 2 * r - 1 < (d : ℝ) := by
    have h := Int.lt_floor_add_one ((x : ℝ) - 2 * r)
    dsimp [d]
    linarith
  have hax : a < x := by
    have h : (a : ℝ) < (x : ℝ) := lt_of_le_of_lt ha (by linarith)
    exact_mod_cast h
  have hbx : x < b := by
    have h : (x : ℝ) < (b : ℝ) := lt_of_lt_of_le (by linarith) hb
    exact_mod_cast h
  have hB : (1 : ℝ) ≤ ((b - a - 1 : ℤ) : ℝ) := by
    have h : (1 : ℤ) ≤ b - a - 1 := by omega
    exact_mod_cast h
  have hA : ((c - d - 1 : ℤ) : ℝ) < 4 * r + 1 := by
    push_cast
    linarith
  push_cast at hB
  have hAB : c - d - 1 ≤ 16 * (b - a - 1) := by
    by_cases hr1 : 1 ≤ r
    · have hBr : 2 * r - 1 ≤ ((b - a - 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      have h : ((c - d - 1 : ℤ) : ℝ) ≤ 16 * ((b - a - 1 : ℤ) : ℝ) := by
        push_cast
        nlinarith
      exact_mod_cast h
    · have hr1' : r < 1 := lt_of_not_ge hr1
      have h : ((c - d - 1 : ℤ) : ℝ) ≤ 16 * ((b - a - 1 : ℤ) : ℝ) := by
        push_cast
        nlinarith
      exact_mod_cast h
  have hBint : 0 ≤ b - a - 1 := by omega
  have hnat := Int.toNat_le_toNat hAB
  rw [Int.toNat_mul (by norm_num) hBint] at hnat
  change (c - d - 1).toNat ≤ 16 * (b - a - 1).toNat at hnat
  dsimp [a, b, c, d] at hnat
  exact_mod_cast hnat

local instance intCountFiniteOnCompacts : IsFiniteMeasureOnCompacts (volume : Measure ℤ) :=
  ⟨fun _K hK => (Measure.count_apply_lt_top).2 hK.finite_of_discrete⟩

local instance intCountLocallyFinite : IsLocallyFiniteMeasure (volume : Measure ℤ) := by
  infer_instance

local instance intCountNeZero : NeZero (volume : Measure ℤ) :=
  inferInstanceAs (NeZero (Measure.count : Measure ℤ))

local instance intCountSigmaFinite : SigmaFinite (volume : Measure ℤ) :=
  inferInstanceAs (SigmaFinite (Measure.count : Measure ℤ))

local instance intCountIsDoubling : Measure.IsDoubling (volume : Measure ℤ) 16 where
  measure_ball_two_le_same x r := by
    by_cases hr : 0 < r
    · exact count_int_ball_two_le_sixteen x r hr
    · have hr' : r ≤ 0 := le_of_not_gt hr
      have h2r : 2 * r ≤ 0 := by linarith
      rw [Metric.ball_eq_empty.mpr hr', Metric.ball_eq_empty.mpr h2r]
      simp

local instance intDoublingMeasure : DoublingMeasure ℤ (defaultA 4) where
  toCompleteSpace := inferInstance
  toLocallyCompactSpace := inferInstance
  toMeasureSpace := intCountMeasureSpace
  toBorelSpace := inferInstance
  toIsLocallyFiniteMeasure := intCountLocallyFinite
  toIsDoubling := by
    norm_num [defaultA]
    exact intCountIsDoubling
  toNeZero := intCountNeZero

/-- The literal reciprocal kernel in the orientation used by Carleson. -/
def reciprocalCZKernel (x y : ℤ) : ℂ := (reciprocalKernel (x - y) : ℂ)

lemma dist_int_eq_natAbs (x y : ℤ) : dist x y = ((x - y).natAbs : ℝ) := by
  rw [Int.dist_eq, ← Int.cast_sub]
  rcases Int.natAbs_eq (x - y) with h | h <;> rw [h] <;> simp

lemma count_int_ball_nat (x : ℤ) (n : ℕ) :
    (volume : Measure ℤ) (Metric.ball x (n : ℝ)) =
      (((2 * (n : ℤ) - 1).toNat : ℕ) : ℝ≥0∞) := by
  rw [count_int_ball]
  have hfloor : ⌊(x : ℝ) - (n : ℝ)⌋ = x - (n : ℤ) := by simp
  have hceil : ⌈(x : ℝ) + (n : ℝ)⌉ = x + (n : ℤ) := by simp
  rw [hfloor, hceil]
  congr 2
  omega

lemma realVol_int (x y : ℤ) :
    Real.vol x y = (((2 * ((x - y).natAbs : ℤ) - 1).toNat : ℕ) : ℝ) := by
  rw [Real.vol_def, vol, dist_int_eq_natAbs, count_int_ball_nat]
  exact ENNReal.toReal_natCast _

lemma norm_reciprocalCZKernel (x y : ℤ) :
    ‖reciprocalCZKernel x y‖ = if x = y then 0 else (dist x y)⁻¹ := by
  by_cases hxy : x = y
  · subst y
    simp [reciprocalCZKernel, reciprocalKernel]
  · rw [if_neg hxy, reciprocalCZKernel,
      reciprocalKernel_of_ne_zero (sub_ne_zero.mpr hxy)]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_inv]
    rw [Int.dist_eq, ← Int.cast_sub]

lemma norm_reciprocalCZKernel_le_cK_div_vol (x y : ℤ) :
    ‖reciprocalCZKernel x y‖ ≤ C_K 4 / Real.vol x y := by
  by_cases hxy : x = y
  · subst y
    simp [norm_reciprocalCZKernel, realVol_int, reciprocalCZKernel, reciprocalKernel]
  · rw [norm_reciprocalCZKernel, if_neg hxy, realVol_int, dist_int_eq_natAbs]
    let n := (x - y).natAbs
    have hn : 0 < n := Int.natAbs_pos.mpr (sub_ne_zero.mpr hxy)
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
    have hvol : (((2 * (n : ℤ) - 1).toNat : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      have hnonneg : 0 ≤ 2 * (n : ℤ) - 1 := by omega
      have h := Int.toNat_of_nonneg hnonneg
      have hreal : (((2 * (n : ℤ) - 1).toNat : ℕ) : ℝ) =
          ((2 * (n : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast h
      rw [hreal]
      push_cast
      ring
    rw [hvol]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hposvol : 0 < 2 * (n : ℝ) - 1 := by linarith
    have hC : (2 : ℝ) ≤ ((C_K 4 : ℝ≥0) : ℝ) := by norm_num [C_K]
    rw [show (x - y).natAbs = n from rfl]
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hnreal hposvol).2
    have hmul := mul_le_mul_of_nonneg_right hC hnreal.le
    nlinarith

lemma realVol_int_of_ne {x y : ℤ} (hxy : x ≠ y) :
    Real.vol x y = 2 * dist x y - 1 := by
  rw [realVol_int, dist_int_eq_natAbs]
  have hn : 0 < (x - y).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hxy)
  have hnonneg : 0 ≤ 2 * ((x - y).natAbs : ℤ) - 1 := by omega
  have ht := Int.toNat_of_nonneg hnonneg
  have htreal : (((2 * ((x - y).natAbs : ℤ) - 1).toNat : ℕ) : ℝ) =
      ((2 * ((x - y).natAbs : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast ht
  rw [htreal]
  push_cast
  rw [← dist_int_eq_natAbs, Int.dist_eq]

lemma norm_reciprocalCZKernel_sub_le {x y y' : ℤ}
    (h : 2 * dist y y' ≤ dist x y) :
    ‖reciprocalCZKernel x y - reciprocalCZKernel x y'‖ ≤
      (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) * (C_K 4 / Real.vol x y) := by
  by_cases hxy : x = y
  · subst x
    simp only [dist_self] at h
    have hyy' : dist y y' = 0 := by
      nlinarith [(dist_nonneg : (0 : ℝ) ≤ dist y y')]
    have : y = y' := dist_eq_zero.mp hyy'
    subst y'
    simp
  have hxy' : x ≠ y' := by
    intro hxy'
    subst y'
    rw [dist_comm y x] at h
    have hzero : dist x y = 0 := by
      nlinarith [(dist_nonneg : (0 : ℝ) ≤ dist x y)]
    exact hxy (dist_eq_zero.mp hzero)
  have hR : (x - y : ℝ) ≠ 0 := by
    have hxyR : (x : ℝ) ≠ (y : ℝ) := by exact_mod_cast hxy
    exact sub_ne_zero.mpr hxyR
  have hRS : (x - y : ℝ) - (y' - y : ℝ) ≠ 0 := by
    rw [show (x - y : ℝ) - (y' - y : ℝ) = (x - y' : ℝ) by ring]
    have hxyR : (x : ℝ) ≠ (y' : ℝ) := by exact_mod_cast hxy'
    exact sub_ne_zero.mpr hxyR
  have hreal : 2 * |(y' - y : ℝ)| ≤ |(x - y : ℝ)| := by
    have h' := h
    rw [dist_comm y y'] at h'
    simpa only [Int.dist_eq, ← Int.cast_sub] using h'
  have hmain : ‖reciprocalCZKernel x y - reciprocalCZKernel x y'‖ ≤
      2 * |(y' - y : ℝ)| * ((x - y : ℝ) ^ 2)⁻¹ := by
    rw [reciprocalCZKernel, reciprocalCZKernel,
      reciprocalKernel_of_ne_zero (sub_ne_zero.mpr hxy),
      reciprocalKernel_of_ne_zero (sub_ne_zero.mpr hxy'),
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    push_cast
    calc
      |((x : ℝ) - y)⁻¹ - ((x : ℝ) - y')⁻¹| =
          |(((x : ℝ) - y) - (y' - y))⁻¹ - ((x : ℝ) - y)⁻¹| := by
        rw [abs_sub_comm]
        congr 3
        ring
      _ ≤ 2 * |(y' - y : ℝ)| * ((x - y : ℝ) ^ 2)⁻¹ :=
        abs_inv_sub_inv_le hR hRS hreal
  have hA : 0 < dist x y := dist_pos.mpr hxy
  have hA1 : (1 : ℝ) ≤ dist x y := by
    rw [dist_int_eq_natAbs]
    exact_mod_cast (Int.natAbs_pos.mpr (sub_ne_zero.mpr hxy))
  have hVpos : 0 < Real.vol x y := by rw [realVol_int_of_ne hxy]; linarith
  have hq0 : 0 ≤ dist y y' / dist x y := div_nonneg (dist_nonneg : (0 : ℝ) ≤ dist y y') hA.le
  have hqhalf : dist y y' / dist x y ≤ 2⁻¹ := by
    apply (div_le_iff₀ hA).2
    linarith
  have hq1 : dist y y' / dist x y ≤ 1 := by linarith
  have hself : dist y y' / dist x y ≤
      (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) :=
    Real.self_le_rpow_of_le_one hq0 hq1 (by norm_num)
  have hC : (4 : ℝ) ≤ ((C_K 4 : ℝ≥0) : ℝ) := by norm_num [C_K]
  have hfactor : 2 / dist x y ≤ (C_K 4 : ℝ≥0) / Real.vol x y := by
    apply (div_le_div_iff₀ hA hVpos).2
    rw [realVol_int_of_ne hxy]
    have hmul := mul_le_mul_of_nonneg_right hC hA.le
    push_cast at hmul ⊢
    nlinarith
  have hstrong : ‖reciprocalCZKernel x y - reciprocalCZKernel x y'‖ ≤
      2 * (dist y y' / dist x y) / dist x y := by
    apply hmain.trans
    rw [Int.dist_eq, Int.dist_eq, ← Int.cast_sub, ← Int.cast_sub]
    rw [show y' - y = -(y - y') by abel, Int.cast_neg, abs_neg, ← sq_abs]
    field_simp [ne_of_gt hA]
    ring
    simp
  apply hstrong.trans
  calc
    2 * (dist y y' / dist x y) / dist x y =
        (dist y y' / dist x y) * (2 / dist x y) := by ring
    _ ≤ (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) * (C_K 4 / Real.vol x y) :=
      mul_le_mul hself hfactor (by positivity) (Real.rpow_nonneg hq0 _)

lemma reciprocalCZKernel_swap (x y : ℤ) :
    reciprocalCZKernel x y = -reciprocalCZKernel y x := by
  unfold reciprocalCZKernel
  rw [show x - y = -(y - x) by abel, reciprocalKernel_neg, Complex.ofReal_neg]

lemma realVol_int_symm (x y : ℤ) : Real.vol x y = Real.vol y x := by
  by_cases hxy : x = y
  · subst y; rfl
  · rw [realVol_int_of_ne hxy, realVol_int_of_ne (Ne.symm hxy), dist_comm]

lemma norm_reciprocalCZKernel_left_sub_le {x x' y : ℤ}
    (h : 2 * dist x x' ≤ dist x y) :
    ‖reciprocalCZKernel x y - reciprocalCZKernel x' y‖ ≤
      (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) * (C_K 4 / Real.vol x y) := by
  have hr : ‖reciprocalCZKernel y x - reciprocalCZKernel y x'‖ ≤
      (dist x x' / dist y x) ^ ((4 : ℝ)⁻¹) * (C_K 4 / Real.vol y x) := by
    apply norm_reciprocalCZKernel_sub_le
    simpa only [dist_comm y x] using h
  have heq : reciprocalCZKernel x y - reciprocalCZKernel x' y =
      -(reciprocalCZKernel y x - reciprocalCZKernel y x') := by
    rw [reciprocalCZKernel_swap y x, reciprocalCZKernel_swap y x']
    abel
  rw [heq, norm_neg, realVol_int_symm]
  simpa only [dist_comm y x] using hr

local instance reciprocalCZKernel_oneSided : IsOneSidedKernel 4 reciprocalCZKernel where
  measurable_K := measurable_of_countable _
  norm_K_le_vol_inv := norm_reciprocalCZKernel_le_cK_div_vol
  norm_K_sub_le := norm_reciprocalCZKernel_sub_le

lemma vol_int_symm (x y : ℤ) : vol x y = vol y x := by
  rw [← ofReal_vol, ← ofReal_vol, realVol_int_symm]

local instance reciprocalCZKernel_twoSided : IsTwoSidedKernel 4 reciprocalCZKernel where
  enorm_K_sub_le' {x x' y} h := by
    have h' : 2 * dist x x' ≤ dist y x := by
      simpa only [dist_comm x y] using h
    have hr := enorm_K_sub_le (K := reciprocalCZKernel) h'
    have heq : reciprocalCZKernel x y - reciprocalCZKernel x' y =
        -(reciprocalCZKernel y x - reciprocalCZKernel y x') := by
      rw [reciprocalCZKernel_swap y x, reciprocalCZKernel_swap y x']
      abel
    rw [heq, enorm_neg, edist_comm x y, vol_int_symm]
    exact hr

lemma mem_compl_int_ball_half {x y : ℤ} :
    y ∈ (Metric.ball x (2⁻¹ : ℝ))ᶜ ↔ y ≠ x := by
  simp only [mem_compl_iff, mem_ball, not_lt]
  constructor
  · intro h hy
    subst y
    norm_num at h
  · intro hy
    rw [dist_int_eq_natAbs y x]
    have hn : 0 < (y - x).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hy)
    have hn1 : (1 : ℝ) ≤ ((y - x).natAbs : ℝ) := by exact_mod_cast hn
    linarith

def boundedCZSupport (f : ℤ → ℂ) (hf : BoundedFiniteSupport f) : Finset ℤ :=
  (Measure.count_apply_lt_top.mp (by
    simpa only [volume_int_eq_count] using hf.measure_support_lt)).toFinset

lemma mem_boundedCZSupport {f : ℤ → ℂ} {hf : BoundedFiniteSupport f} {y : ℤ} :
    y ∈ boundedCZSupport f hf ↔ f y ≠ 0 := by
  simp [boundedCZSupport, Function.support]

lemma czOperator_half_eq_finiteReciprocalConvolution
    (f : ℤ → ℂ) (hf : BoundedFiniteSupport f) (x : ℤ) :
    czOperator reciprocalCZKernel 2⁻¹ f x =
      finiteReciprocalConvolution (boundedCZSupport f hf) f x := by
  let s := boundedCZSupport f hf
  have hsubset : (↑(s.erase x) : Set ℤ) ⊆ (Metric.ball x (2⁻¹ : ℝ))ᶜ := by
    intro y hy
    simp only [Finset.coe_erase, mem_sdiff, mem_singleton_iff] at hy
    exact mem_compl_int_ball_half.mpr hy.2
  have hint : IntegrableOn (fun y => reciprocalCZKernel x y * f y)
      (↑(s.erase x) : Set ℤ) volume :=
    (czOperator_welldefined hf (by norm_num : (0 : ℝ) < 2⁻¹) x).mono_set hsubset
  calc
    czOperator reciprocalCZKernel 2⁻¹ f x =
        ∫ y in (↑(s.erase x) : Set ℤ), reciprocalCZKernel x y * f y := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        measurableSet_ball.compl hsubset
      intro y hy
      by_cases hyx : y = x
      · subst y
        simp [reciprocalCZKernel, reciprocalKernel]
      have hyS : y ∉ s := by
        intro hy'
        apply hy.2
        exact Finset.mem_erase.mpr ⟨hyx, hy'⟩
      have hfy : f y = 0 := by
        by_contra hfy
        exact hyS (mem_boundedCZSupport.mpr hfy)
      simp [hfy]
    _ = ∑ y ∈ s.erase x, reciprocalCZKernel x y * f y := by
      rw [MeasureTheory.integral_finset _ hint]
      simp [Measure.real, volume_int_eq_count, Measure.count_singleton]
    _ = finiteReciprocalConvolution s f x := by
      rw [finiteReciprocalConvolution]
      exact (finiteReciprocalConvolution_eq_erase s f x).symm

lemma eLpNorm_two_count_eq_ofReal_norm_sq (v : lp (fun _ : ℤ => ℂ) 2) :
    eLpNorm (⇑v) 2 volume ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
  have hs : Summable (fun n : ℤ => ‖v n‖ ^ 2) := by
    simpa using (lp.memℓp v).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hnorm : ‖v‖ ^ 2 = ∑' n : ℤ, ‖v n‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) v
  rw [sq_eLpNorm_two, volume_int_eq_count_measure, MeasureTheory.lintegral_count,
    hnorm, ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg ‖v n‖) hs]
  apply tsum_congr
  intro n
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]

lemma czOperator_half_hasBoundedStrongType :
    HasBoundedStrongType (czOperator reciprocalCZKernel 2⁻¹) 2 2 volume volume (C_Ts 4) := by
  intro f hf
  refine ⟨czOperator_aestronglyMeasurable hf.aestronglyMeasurable, ?_⟩
  let s := boundedCZSupport f hf
  let v : lp (fun _ : ℤ => ℂ) 2 := finiteSupportVector s f
  have hcz : czOperator reciprocalCZKernel 2⁻¹ f = ⇑(reciprocalOperator v) := by
    funext x
    rw [czOperator_half_eq_finiteReciprocalConvolution]
    exact (reciprocalOperator_finiteSupportVector s f x).symm
  have hv : (v : ℤ → ℂ) = f := by
    funext n
    by_cases hn : n ∈ s
    · rw [finiteSupportVector_apply]
      simp [hn]
    · rw [finiteSupportVector_apply]
      simp only [hn, ↓reduceIte]
      symm
      by_contra hfn
      exact hn (mem_boundedCZSupport.mpr hfn)
  apply ENNReal.le_of_rpow_le (by norm_num : (0 : ℝ) < 2)
  simp only [ENNReal.rpow_two]
  have hout : eLpNorm (fun n : ℤ => reciprocalOperator v n) 2 volume ^ 2 =
      ENNReal.ofReal (‖reciprocalOperator v‖ ^ 2) :=
    eLpNorm_two_count_eq_ofReal_norm_sq (reciprocalOperator v)
  have hin : eLpNorm (fun n : ℤ => v n) 2 volume ^ 2 =
      ENNReal.ofReal (‖v‖ ^ 2) :=
    eLpNorm_two_count_eq_ofReal_norm_sq v
  have hnorm_cz :
      eLpNorm (czOperator reciprocalCZKernel 2⁻¹ f) 2 volume ^ 2 =
        ENNReal.ofReal (‖reciprocalOperator v‖ ^ 2) := by
    calc
      eLpNorm (czOperator reciprocalCZKernel 2⁻¹ f) 2 volume ^ 2 =
          eLpNorm (fun n : ℤ => reciprocalOperator v n) 2 volume ^ 2 :=
        congrArg (fun g : ℤ → ℂ => eLpNorm g 2 volume ^ 2) hcz
      _ = ENNReal.ofReal (‖reciprocalOperator v‖ ^ 2) := hout
  have hnorm_f : eLpNorm f 2 volume ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
    calc
      eLpNorm f 2 volume ^ 2 = eLpNorm (fun n : ℤ => v n) 2 volume ^ 2 :=
        congrArg (fun g : ℤ → ℂ => eLpNorm g 2 volume ^ 2) hv.symm
      _ = ENNReal.ofReal (‖v‖ ^ 2) := hin
  have hC4 : (4 : ℝ) ≤ ((C_Ts 4 : ℝ≥0) : ℝ) := by norm_num [C_Ts]
  have hC : Real.pi ≤ ((C_Ts 4 : ℝ≥0) : ℝ) := Real.pi_lt_four.le.trans hC4
  have hTC : ‖reciprocalOperator v‖ ≤ ((C_Ts 4 : ℝ≥0) : ℝ) * ‖v‖ :=
    (norm_reciprocalOperator_apply_le v).trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  have hreal : ‖reciprocalOperator v‖ ^ 2 ≤ ((C_Ts 4 : ℝ≥0) : ℝ) ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [norm_nonneg v, norm_nonneg (reciprocalOperator v)]
  calc
    eLpNorm (czOperator reciprocalCZKernel 2⁻¹ f) 2 volume ^ 2 =
        ENNReal.ofReal (‖reciprocalOperator v‖ ^ 2) := hnorm_cz
    _ ≤ ENNReal.ofReal (((C_Ts 4 : ℝ≥0) : ℝ) ^ 2 * ‖v‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = ((C_Ts 4 : ℝ≥0∞) ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) := by
      rw [← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_pow (NNReal.coe_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
    _ = ((C_Ts 4 : ℝ≥0∞) ^ 2) * eLpNorm f 2 volume ^ 2 := by rw [hnorm_f]
    _ = ((C_Ts 4 : ℝ≥0∞) * eLpNorm f 2 volume) ^ 2 := by rw [mul_pow]

/-- **Global weak-(1,1) bound for the literal reciprocal convolution.**
The exceptional set is measured by counting measure on `ℤ`, with no far-field
restriction or zero-mean-block hypothesis. -/
theorem czOperator_half_weak_1_1 :
    HasBoundedWeakType (czOperator reciprocalCZKernel 2⁻¹) 1 1 volume volume (C10_0_3 4) :=
  czOperator_weak_1_1 (by norm_num) (by norm_num) czOperator_half_hasBoundedStrongType

#print axioms czOperator_half_hasBoundedStrongType
#print axioms czOperator_half_weak_1_1

end

end DiscreteMikhlin
