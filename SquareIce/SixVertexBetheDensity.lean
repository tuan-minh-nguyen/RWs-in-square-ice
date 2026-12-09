import SquareIce.SixVertexBetheWeight
import Mathlib.Analysis.LConvolution

set_option autoImplicit false
set_option warningAsError true

/-!
# The positive continuum Bethe density at square ice

We construct the series solution of the integral equation from
Duminil-Copin, Kozlowski, Krachun, Manolescu and Tikhonovskaia,
arXiv:2012.11675v2, (15) and Appendix A, at `ζ = 2π/3`.
-/

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SquareIce.SixVertexBethe

noncomputable section

/-- The nonnegative driving coefficient in Lebesgue integrals. -/
def iceBetheDrive (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (iceBetheWeight x)

@[fun_prop]
theorem measurable_iceBetheDrive : Measurable iceBetheDrive :=
  continuous_iceBetheWeight.measurable.ennreal_ofReal

theorem iceBetheDrive_neg (x : ℝ) : iceBetheDrive (-x) = iceBetheDrive x := by
  simp [iceBetheDrive, iceBetheWeight_neg]

theorem lintegral_iceBetheDrive : ∫⁻ x, iceBetheDrive x = 1 / 3 := by
  simp only [iceBetheDrive]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_iceBetheWeight
    (ae_of_all _ fun x => (iceBetheWeight_pos x).le), integral_iceBetheWeight]
  norm_num [ENNReal.ofReal_div_of_pos]

theorem iceBetheDrive_le_one (x : ℝ) : iceBetheDrive x ≤ 1 := by
  rw [iceBetheDrive, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  unfold iceBetheWeight
  refine (div_le_one (by positivity)).2 ?_
  have hs : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hc := Real.one_le_cosh (2 * x)
  have hp := Real.two_le_pi
  nlinarith

/-- Integration against `ξ(x - y)` over a set of rapidities. -/
def iceBetheOperator (s : Set ℝ) (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in s, f y * iceBetheDrive (x - y)

@[fun_prop]
theorem measurable_iceBetheOperator (s : Set ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (iceBetheOperator s f) := by
  unfold iceBetheOperator
  fun_prop

theorem iceBetheOperator_mono {s t : Set ℝ} {f g : ℝ → ℝ≥0∞} (hst : s ⊆ t)
    (hfg : ∀ x, f x ≤ g x) (x : ℝ) : iceBetheOperator s f x ≤ iceBetheOperator t g x :=
  (lintegral_mono fun y => mul_le_mul_left (hfg y) _).trans (lintegral_mono_set hst)

theorem iceBetheOperator_univ (f : ℝ → ℝ≥0∞) :
    iceBetheOperator univ f = f ⋆ₗ iceBetheDrive := by
  ext x
  simp [iceBetheOperator, lconvolution_def, sub_eq_add_neg, add_comm]

private theorem lintegral_iceBetheOperator_univ {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, iceBetheOperator univ f x = (∫⁻ x, f x) * (1 / 3) := by
  simp only [iceBetheOperator, Measure.restrict_univ]
  rw [lintegral_lintegral_swap (by fun_prop)]
  calc
    _ = ∫⁻ y, f y * (1 / 3) := by
      apply lintegral_congr
      intro y
      rw [lintegral_const_mul (f := fun x : ℝ => iceBetheDrive (x - y)) (f y) (by fun_prop)]
      simp_rw [sub_eq_add_neg]
      rw [lintegral_add_right_eq_self, lintegral_iceBetheDrive]
    _ = _ := lintegral_mul_const _ hf

def iceBetheTerm (s : Set ℝ) : ℕ → ℝ → ℝ≥0∞
  | 0 => iceBetheDrive
  | n + 1 => iceBetheOperator s (iceBetheTerm s n)

@[fun_prop]
theorem measurable_iceBetheTerm (s : Set ℝ) (n : ℕ) :
    Measurable (iceBetheTerm s n) := by
  induction n with
  | zero => exact measurable_iceBetheDrive
  | succ n hn => exact measurable_iceBetheOperator s hn

/-- The positive series solution of the continuum Bethe equation. -/
def iceBetheDensity (s : Set ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∑' n, iceBetheTerm s n x

@[fun_prop]
theorem measurable_iceBetheDensity (s : Set ℝ) : Measurable (iceBetheDensity s) :=
  Measurable.tsum (measurable_iceBetheTerm s)

theorem iceBetheDensity_eq (s : Set ℝ) (x : ℝ) :
    iceBetheDensity s x = iceBetheDrive x + iceBetheOperator s (iceBetheDensity s) x := by
  calc
    iceBetheDensity s x = iceBetheTerm s 0 x + ∑' n, iceBetheTerm s (n + 1) x :=
      tsum_eq_zero_add' ENNReal.summable
    _ = iceBetheDrive x + iceBetheOperator s (iceBetheDensity s) x := by
      simp only [iceBetheTerm]
      apply congrArg (iceBetheDrive x + ·)
      simp only [iceBetheOperator, iceBetheDensity]
      simp_rw [← ENNReal.tsum_mul_right]
      exact (lintegral_tsum (f := fun n y => iceBetheTerm s n y * iceBetheDrive (x - y))
        (fun n => ((measurable_iceBetheTerm s n).mul
          (measurable_iceBetheDrive.comp (measurable_const.sub measurable_id))).aemeasurable)).symm

private theorem iceBetheTerm_mono {s t : Set ℝ} (hst : s ⊆ t) (n : ℕ) (x : ℝ) :
    iceBetheTerm s n x ≤ iceBetheTerm t n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n hn => exact iceBetheOperator_mono hst hn x

theorem iceBetheDensity_mono {s t : Set ℝ} (hst : s ⊆ t) (x : ℝ) :
    iceBetheDensity s x ≤ iceBetheDensity t x :=
  ENNReal.tsum_le_tsum fun n => iceBetheTerm_mono hst n x

theorem iceBetheDrive_le_density (s : Set ℝ) (x : ℝ) :
    iceBetheDrive x ≤ iceBetheDensity s x := by
  rw [iceBetheDensity_eq s x]
  exact le_self_add

private theorem iceBetheTerm_le (s : Set ℝ) (n : ℕ) (x : ℝ) :
    iceBetheTerm s n x ≤ (1 / 3 : ℝ≥0∞) ^ n := by
  induction n generalizing x with
  | zero => simpa [iceBetheTerm] using iceBetheDrive_le_one x
  | succ n hn =>
      change iceBetheOperator s (iceBetheTerm s n) x ≤ _
      refine (iceBetheOperator_mono (subset_univ s) hn x).trans_eq ?_
      simp only [iceBetheOperator, Measure.restrict_univ, pow_succ]
      rw [lintegral_const_mul _ (by fun_prop), lintegral_sub_left_eq_self, lintegral_iceBetheDrive]

theorem iceBetheDensity_le (s : Set ℝ) (x : ℝ) :
    iceBetheDensity s x ≤ ENNReal.ofReal (3 / 2) := by
  refine (ENNReal.tsum_le_tsum fun n => iceBetheTerm_le s n x).trans_eq ?_
  rw [ENNReal.tsum_geometric]
  have hthird : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by norm_num [ENNReal.ofReal_div_of_pos]
  rw [hthird, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num), ← ENNReal.ofReal_inv_of_pos]
  · norm_num
  · norm_num

theorem iceBetheDensity_ne_top (s : Set ℝ) (x : ℝ) : iceBetheDensity s x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iceBetheDensity_le s x)

private theorem lintegral_iceBetheTerm_univ (n : ℕ) :
    ∫⁻ x, iceBetheTerm univ n x = (1 / 3 : ℝ≥0∞) ^ (n + 1) := by
  induction n with
  | zero => simpa [iceBetheTerm] using lintegral_iceBetheDrive
  | succ n hn =>
      rw [iceBetheTerm, lintegral_iceBetheOperator_univ (measurable_iceBetheTerm univ n), hn,
        pow_succ]
      rw [pow_succ, pow_succ]

theorem lintegral_iceBetheDensity_univ : ∫⁻ x, iceBetheDensity univ x = ENNReal.ofReal (1 / 2) := by
  simp only [iceBetheDensity]
  rw [lintegral_tsum (fun n => (measurable_iceBetheTerm univ n).aemeasurable)]
  simp_rw [lintegral_iceBetheTerm_univ, pow_succ', ENNReal.tsum_mul_left]
  have hgeom : (∑' n : ℕ, (1 / 3 : ℝ≥0∞) ^ n) = ENNReal.ofReal (3 / 2) := by
    rw [ENNReal.tsum_geometric]
    have hthird : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by norm_num [ENNReal.ofReal_div_of_pos]
    rw [hthird, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num),
      ← ENNReal.ofReal_inv_of_pos]
    · norm_num
    · norm_num
  rw [hgeom]
  have hthird : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by norm_num [ENNReal.ofReal_div_of_pos]
  rw [hthird, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- We compare the series solution with a supersolution on the same set. -/
theorem iceBetheDensity_le_of_supersolution {s : Set ℝ} {g : ℝ → ℝ≥0∞}
    (hg : ∀ x, iceBetheDrive x + iceBetheOperator s g x ≤ g x) (x : ℝ) :
    iceBetheDensity s x ≤ g x := by
  rw [iceBetheDensity, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le ?_
  intro n
  induction n generalizing x with
  | zero => simp
  | succ n hn =>
      have hsum : (∑ i ∈ Finset.range (n + 1), iceBetheTerm s i x) =
          iceBetheDrive x + iceBetheOperator s (fun y => ∑ i ∈ Finset.range n,
            iceBetheTerm s i y) x := by
        rw [Finset.sum_range_succ']
        simp only [iceBetheTerm, iceBetheOperator, Finset.sum_mul]
        rw [lintegral_finsetSum (f := fun i y => iceBetheTerm s i y * iceBetheDrive (x - y))
          _ (fun i _ => (measurable_iceBetheTerm s i).mul
            (measurable_iceBetheDrive.comp (measurable_const.sub measurable_id)))]
        exact add_comm _ _
      rw [hsum]
      exact (add_le_add_right (iceBetheOperator_mono (s := s) Subset.rfl hn x) _).trans (hg x)

/-- The integral of a convolution of nonnegative measurable functions. -/
theorem lintegral_iceBetheConvolution {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, (f ⋆ₗ g) x) = (∫⁻ x, f x) * (∫⁻ x, g x) := by
  simp only [lconvolution_def]
  rw [lintegral_lintegral_swap (by fun_prop)]
  calc
    _ = ∫⁻ y, f y * (∫⁻ x, g x) := by
      apply lintegral_congr
      intro y
      rw [lintegral_const_mul (f := fun x : ℝ => g (-y + x)) (f y) (by fun_prop),
        lintegral_add_left_eq_self]
    _ = _ := lintegral_mul_const _ hf

/-- The density has finite mass on every measurable restriction. -/
theorem setLIntegral_iceBetheDensity_ne_top (s t : Set ℝ) :
    (∫⁻ x in t, iceBetheDensity s x) ≠ ∞ := by
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ x in t, iceBetheDensity univ x := lintegral_mono (iceBetheDensity_mono (subset_univ s))
    _ ≤ ∫⁻ x, iceBetheDensity univ x := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (1 / 2) := lintegral_iceBetheDensity_univ

end

end SquareIce.SixVertexBethe
