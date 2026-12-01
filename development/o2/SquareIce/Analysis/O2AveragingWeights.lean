import SquareIce.Analysis.O2DyadicSummation
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Explicit nonnegative square-symmetric averaging weights

The sampled one-dimensional profile is the square of the positive part
of r²-k². Only two finite differences are needed in the manuscript, so
a C¹ piecewise polynomial profile suffices instead of a C∞ function.
All normalization and difference estimates are quantitative, with no
periodic quotient. The radius r is a positive integer; taking r=floor ρ
for ρ≥1 retains the same orders in ρ.
-/

open scoped BigOperators Pointwise
open Classical

namespace SquareIce.Analysis.O2AveragingWeights

noncomputable section

def interval (r : ℕ) : Finset ℤ := Finset.Icc (-(r : ℤ)) (r : ℤ)

def bump (r : ℕ) (k : ℤ) : ℝ :=
  (max 0 ((r : ℝ) ^ 2 - (k : ℝ) ^ 2)) ^ 2

lemma bump_nonneg (r : ℕ) (k : ℤ) : 0 ≤ bump r k := sq_nonneg _

lemma bump_le (r : ℕ) (k : ℤ) : bump r k ≤ (r : ℝ) ^ 4 := by
  unfold bump
  have h : max 0 ((r : ℝ) ^ 2 - (k : ℝ) ^ 2) ≤ (r : ℝ) ^ 2 :=
    max_le (sq_nonneg _) (sub_le_self _ (sq_nonneg _))
  have hb := pow_le_pow_left₀ (le_max_left _ _) h 2
  nlinarith only [hb]

@[simp] lemma bump_neg (r : ℕ) (k : ℤ) : bump r (-k) = bump r k := by
  simp [bump]

lemma bump_eq_zero_of_le_neg {r : ℕ} {k : ℤ} (hk : k ≤ -(r : ℤ)) :
    bump r k = 0 := by
  have hk' : (k : ℝ) ≤ -(r : ℝ) := by exact_mod_cast hk
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have h : (r : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ -(k : ℝ) - r by linarith)
      (show 0 ≤ -(k : ℝ) + r by linarith)]
  simp [bump, max_eq_left (sub_nonpos.mpr h)]

lemma bump_eq_zero_of_ge {r : ℕ} {k : ℤ} (hk : (r : ℤ) ≤ k) :
    bump r k = 0 := by
  rw [← bump_neg]
  exact bump_eq_zero_of_le_neg (by omega)

lemma bump_eq_zero_of_not_mem {r : ℕ} {k : ℤ} (hk : k ∉ interval r) :
    bump r k = 0 := by
  simp only [interval, Finset.mem_Icc, not_and_or, not_le] at hk
  rcases hk with hk | hk
  · exact bump_eq_zero_of_le_neg hk.le
  · exact bump_eq_zero_of_ge hk.le

lemma bump_eq_polynomial {r : ℕ} {k : ℤ}
    (hl : -(r : ℤ) ≤ k) (hu : k ≤ r) :
    bump r k = ((r : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2 := by
  have hl' : -(r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hl
  have hu' : (k : ℝ) ≤ r := by exact_mod_cast hu
  have h : 0 ≤ (r : ℝ) ^ 2 - (k : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu') (by linarith : 0 ≤ (r : ℝ) + k)]
  rw [bump, max_eq_right h]

/-- Uniform first difference, including the two support boundaries. -/
theorem abs_bump_firstDifference_le (r : ℕ) (k : ℤ) :
    |bump r (k + 1) - bump r k| ≤ 4 * (r : ℝ) ^ 3 := by
  by_cases hleft : k < -(r : ℤ)
  · rw [bump_eq_zero_of_le_neg (by omega : k + 1 ≤ -(r : ℤ)),
      bump_eq_zero_of_le_neg hleft.le, sub_self, abs_zero]
    positivity
  by_cases hright : (r : ℤ) ≤ k
  · rw [bump_eq_zero_of_ge (by omega : (r : ℤ) ≤ k + 1),
      bump_eq_zero_of_ge hright, sub_self, abs_zero]
    positivity
  have hl : -(r : ℤ) ≤ k := by omega
  have hu : k + 1 ≤ (r : ℤ) := by omega
  rw [bump_eq_polynomial (by omega : -(r : ℤ) ≤ k + 1) hu,
    bump_eq_polynomial hl (by omega : k ≤ (r : ℤ))]
  push_cast
  have h₀ : -(r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hl
  have h₁ : (k : ℝ) + 1 ≤ r := by exact_mod_cast hu
  have ha : |2 * (k : ℝ) + 1| ≤ 2 * (r : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have hsq : 0 ≤ 2 * (r : ℝ) ^ 2 - (k : ℝ) ^ 2 - ((k : ℝ) + 1) ^ 2 := by
    have h₂ := mul_nonneg (show 0 ≤ (r : ℝ) - k by linarith)
      (show 0 ≤ (r : ℝ) + k by linarith)
    have h₃ := mul_nonneg (show 0 ≤ (r : ℝ) - (k + 1) by linarith)
      (show 0 ≤ (r : ℝ) + (k + 1) by linarith)
    nlinarith only [h₂,h₃]
  rw [show (((r : ℝ) ^ 2 - ((k : ℝ) + 1) ^ 2) ^ 2 -
      ((r : ℝ) ^ 2 - (k : ℝ) ^ 2) ^ 2) =
      -(2 * (k : ℝ) + 1) *
        (2 * (r : ℝ) ^ 2 - (k : ℝ) ^ 2 - ((k : ℝ) + 1) ^ 2) by ring,
    abs_mul, abs_neg, abs_of_nonneg hsq]
  calc
    _ ≤ (2 * (r : ℝ)) * (2 * (r : ℝ) ^ 2) :=
      mul_le_mul ha (by nlinarith only [sq_nonneg (k : ℝ),sq_nonneg ((k : ℝ) + 1)])
        hsq (by positivity)
    _ = _ := by ring

/-- At an endpoint the adjacent nonzero value is of order r². -/
lemma bump_boundary_le (r : ℕ) (hr : 1 ≤ r) :
    bump r ((r : ℤ) - 1) ≤ 4 * (r : ℝ) ^ 2 := by
  rw [bump_eq_polynomial (by omega : -(r : ℤ) ≤ (r : ℤ) - 1)
    (by omega : (r : ℤ) - 1 ≤ (r : ℤ))]
  push_cast
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h : 0 ≤ 2 * (r : ℝ) - 1 := by linarith
  have he : (r : ℝ) ^ 2 - ((r : ℝ) - 1) ^ 2 = 2 * (r : ℝ) - 1 := by ring
  rw [he]
  have hp := pow_le_pow_left₀ h (by linarith : 2 * (r : ℝ) - 1 ≤ 2 * r) 2
  nlinarith only [hp]

/-- The second difference has the required uniform r² bound before
normalization. In the interior we expand the quartic exactly. -/
theorem abs_bump_secondDifference_le (r : ℕ) (hr : 1 ≤ r) (k : ℤ) :
    |bump r (k + 1) - 2 * bump r k + bump r (k - 1)| ≤
      18 * (r : ℝ) ^ 2 := by
  by_cases hleft : k < -(r : ℤ)
  · rw [bump_eq_zero_of_le_neg (by omega : k + 1 ≤ -(r : ℤ)),
      bump_eq_zero_of_le_neg hleft.le,
      bump_eq_zero_of_le_neg (by omega : k - 1 ≤ -(r : ℤ))]
    simp
  by_cases hright : (r : ℤ) < k
  · rw [bump_eq_zero_of_ge (by omega : (r : ℤ) ≤ k + 1),
      bump_eq_zero_of_ge hright.le,
      bump_eq_zero_of_ge (by omega : (r : ℤ) ≤ k - 1)]
    simp
  by_cases h₀ : k = -(r : ℤ)
  · subst k
    rw [bump_eq_zero_of_le_neg (le_refl _),
      bump_eq_zero_of_le_neg (by omega : -(r : ℤ) - 1 ≤ -(r : ℤ)),
      show -(r : ℤ) + 1 = -((r : ℤ) - 1) by ring, bump_neg]
    simp only [mul_zero,sub_zero,add_zero,abs_of_nonneg (bump_nonneg _ _)]
    exact (bump_boundary_le r hr).trans (by nlinarith only [sq_nonneg (r : ℝ)])
  by_cases h₁ : k = (r : ℤ)
  · subst k
    rw [bump_eq_zero_of_ge (by omega : (r : ℤ) ≤ (r : ℤ) + 1),
      bump_eq_zero_of_ge (le_refl _)]
    simp only [mul_zero,sub_zero,zero_add,abs_of_nonneg (bump_nonneg _ _)]
    exact (bump_boundary_le r hr).trans (by nlinarith only [sq_nonneg (r : ℝ)])
  have hl : -(r : ℤ) ≤ k - 1 := by omega
  have hu : k + 1 ≤ (r : ℤ) := by omega
  rw [bump_eq_polynomial (by omega : -(r : ℤ) ≤ k + 1) hu,
    bump_eq_polynomial (by omega : -(r : ℤ) ≤ k) (by omega : k ≤ (r : ℤ)),
    bump_eq_polynomial hl (by omega : k - 1 ≤ (r : ℤ))]
  push_cast
  rw [show (((r : ℝ)^2 - ((k : ℝ)+1)^2)^2 -
    2*((r : ℝ)^2-(k : ℝ)^2)^2 + ((r : ℝ)^2-((k : ℝ)-1)^2)^2) =
      12*(k : ℝ)^2 - 4*(r : ℝ)^2 + 2 by ring, abs_le]
  have hl' : -(r : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show -(r : ℤ) ≤ k by omega)
  have hu' : (k : ℝ) ≤ r := by exact_mod_cast (show k ≤ (r : ℤ) by omega)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr2 : (1 : ℝ) ≤ (r : ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hr') (by positivity : 0 ≤ (r : ℝ) + 1)]
  have hk2 : (k : ℝ)^2 ≤ (r : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu') (by linarith : 0 ≤ (r : ℝ) + k)]
  constructor <;> nlinarith only [hr2,hk2,sq_nonneg (k : ℝ)]

def mass (r : ℕ) : ℝ := ∑ k ∈ interval r, bump r k

lemma interval_card (r : ℕ) : (interval r).card = 2 * r + 1 := by
  rw [interval, Int.card_Icc]
  omega

/-- The normalization is bounded below by the contribution of the
central half of the interval. -/
theorem mass_ge (r : ℕ) (hr : 1 ≤ r) : (r : ℝ)^5 / 4 ≤ mass r := by
  let s := interval (r / 2)
  have hs : s ⊆ interval r := by
    intro k hk
    have h := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hpoint : ∀ k ∈ s, (r : ℝ)^4 / 4 ≤ bump r k := by
    intro k hk
    have h := Finset.mem_Icc.mp hk
    have hl : -(r : ℤ) ≤ k := by omega
    have hu : k ≤ (r : ℤ) := by omega
    rw [bump_eq_polynomial hl hu]
    have hl' : -(r : ℝ)/2 ≤ (k : ℝ) := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
      exact_mod_cast (show -(r : ℤ) ≤ k*2 by omega)
    have hu' : (k : ℝ) ≤ (r : ℝ)/2 := by
      exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2 (by exact_mod_cast (show k*2 ≤ (r:ℤ) by omega))
    have hk2 : (k : ℝ)^2 ≤ (r : ℝ)^2/4 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu') (by linarith : 0 ≤ (r:ℝ)/2+k)]
    have hle : (r : ℝ)^2/2 ≤ (r : ℝ)^2-(k : ℝ)^2 := by nlinarith only [hk2,sq_nonneg (r:ℝ)]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (r : ℝ)^2/2) hle 2
    nlinarith only [hp]
  have hc : r ≤ s.card := by
    change r ≤ (interval (r / 2)).card
    rw [interval_card]
    omega
  have hc' : (r : ℝ) ≤ s.card := by exact_mod_cast hc
  calc
    _ = (r : ℝ) * ((r : ℝ)^4 / 4) := by ring
    _ ≤ (s.card : ℝ) * ((r : ℝ)^4 / 4) := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = ∑ _k ∈ s, (r : ℝ)^4 / 4 := by simp [nsmul_eq_mul]
    _ ≤ ∑ k ∈ s, bump r k := Finset.sum_le_sum hpoint
    _ ≤ mass r := Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => bump_nonneg r k)

lemma mass_pos (r : ℕ) (hr : 1 ≤ r) : 0 < mass r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  exact (by positivity : 0 < (r : ℝ)^5/4).trans_le (mass_ge r hr)

def profile (r : ℕ) (k : ℤ) : ℝ := bump r k / mass r

lemma profile_nonneg (r : ℕ) (hr : 1 ≤ r) (k : ℤ) : 0 ≤ profile r k :=
  div_nonneg (bump_nonneg _ _) (mass_pos r hr).le

lemma sum_profile (r : ℕ) (hr : 1 ≤ r) :
    ∑ k ∈ interval r, profile r k = 1 := by
  simp only [profile, div_eq_mul_inv, ← Finset.sum_mul]
  change mass r * (mass r)⁻¹ = 1
  exact mul_inv_cancel₀ (mass_pos r hr).ne'

lemma profile_le (r : ℕ) (hr : 1 ≤ r) (k : ℤ) :
    profile r k ≤ 4 / (r : ℝ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [profile, div_le_iff₀ (mass_pos r hr)]
  calc
    _ ≤ (r : ℝ)^4 := bump_le r k
    _ = (4 / (r : ℝ)) * ((r : ℝ)^5 / 4) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mass_ge r hr) (by positivity)

lemma abs_profile_firstDifference_le (r : ℕ) (hr : 1 ≤ r) (k : ℤ) :
    |profile r (k+1) - profile r k| ≤ 16 / (r : ℝ)^2 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [profile,profile,← sub_div,abs_div,abs_of_pos (mass_pos r hr),
    div_le_iff₀ (mass_pos r hr)]
  calc
    _ ≤ 4*(r : ℝ)^3 := abs_bump_firstDifference_le r k
    _ = (16/(r : ℝ)^2)*((r : ℝ)^5/4) := by
      field_simp
      norm_num <;> norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (mass_ge r hr) (by positivity)

lemma abs_profile_secondDifference_le (r : ℕ) (hr : 1 ≤ r) (k : ℤ) :
    |profile r (k+1) - 2*profile r k + profile r (k-1)| ≤ 72/(r : ℝ)^3 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have he : profile r (k+1) - 2*profile r k + profile r (k-1) =
    (bump r (k+1)-2*bump r k+bump r (k-1))/mass r := by
    simp only [profile]
    ring
  rw [he,abs_div,abs_of_pos (mass_pos r hr),div_le_iff₀ (mass_pos r hr)]
  calc
    _ ≤ 18*(r : ℝ)^2 := abs_bump_secondDifference_le r hr k
    _ = (72/(r : ℝ)^3)*((r : ℝ)^5/4) := by
      field_simp
      norm_num <;> norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (mass_ge r hr) (by positivity)

/-- Product weights on the square, with exact sum one. -/
def weights (r : ℕ) (z : ℤ × ℤ) : ℝ := profile r z.1 * profile r z.2

theorem sum_weights (r : ℕ) (hr : 1 ≤ r) :
    ∑ z ∈ (interval r ×ˢ interval r), weights r z = 1 := by
  rw [Finset.sum_product]
  simp only [weights, ← Finset.mul_sum, sum_profile r hr, mul_one]

theorem weights_nonneg (r : ℕ) (hr : 1 ≤ r) (z : ℤ × ℤ) : 0 ≤ weights r z :=
  mul_nonneg (profile_nonneg r hr _) (profile_nonneg r hr _)

theorem weights_eq_zero_of_not_mem (r : ℕ) (z : ℤ × ℤ)
    (hz : z ∉ (interval r ×ˢ interval r)) : weights r z = 0 := by
  simp only [Finset.mem_product, not_and_or] at hz
  rcases hz with hz | hz
  · simp [weights,profile,bump_eq_zero_of_not_mem hz]
  · simp [weights,profile,bump_eq_zero_of_not_mem hz]

theorem weights_symmetries (r : ℕ) (x y : ℤ) :
    weights r (-x,y) = weights r (x,y) ∧
    weights r (x,-y) = weights r (x,y) ∧
    weights r (y,x) = weights r (x,y) := by
  simp [weights,profile,mul_comm]

theorem weights_le (r : ℕ) (hr : 1 ≤ r) (z : ℤ × ℤ) :
    weights r z ≤ 16/(r : ℝ)^2 := by
  calc
    _ ≤ (4/(r:ℝ))*(4/(r:ℝ)) :=
      mul_le_mul (profile_le r hr _) (profile_le r hr _)
        (profile_nonneg r hr _) (by positivity)
    _ = _ := by ring

theorem abs_weights_firstDifference_horizontal (r : ℕ) (hr : 1 ≤ r) (x y : ℤ) :
    |weights r (x+1,y)-weights r (x,y)| ≤ 64/(r : ℝ)^3 := by
  rw [show weights r (x+1,y)-weights r (x,y) =
    (profile r (x+1)-profile r x)*profile r y by simp [weights];ring,
    abs_mul,abs_of_nonneg (profile_nonneg r hr _)]
  calc
    _ ≤ (16/(r:ℝ)^2)*(4/(r:ℝ)) := mul_le_mul
      (abs_profile_firstDifference_le r hr x) (profile_le r hr y)
      (profile_nonneg r hr _) (by positivity)
    _ = _ := by ring

theorem abs_weights_secondDifference_horizontal (r : ℕ) (hr : 1 ≤ r) (x y : ℤ) :
    |weights r (x+1,y)-2*weights r (x,y)+weights r (x-1,y)| ≤ 288/(r : ℝ)^4 := by
  rw [show weights r (x+1,y)-2*weights r (x,y)+weights r (x-1,y) =
    (profile r (x+1)-2*profile r x+profile r (x-1))*profile r y by simp [weights];ring,
    abs_mul,abs_of_nonneg (profile_nonneg r hr _)]
  calc
    _ ≤ (72/(r:ℝ)^3)*(4/(r:ℝ)) := mul_le_mul
      (abs_profile_secondDifference_le r hr x) (profile_le r hr y)
      (profile_nonneg r hr _) (by positivity)
    _ = _ := by ring

theorem abs_weights_mixedDifference (r : ℕ) (hr : 1 ≤ r) (x y : ℤ) :
    |weights r (x+1,y+1)-weights r (x+1,y)-weights r (x,y+1)+weights r (x,y)| ≤
      256/(r : ℝ)^4 := by
  rw [show weights r (x+1,y+1)-weights r (x+1,y)-weights r (x,y+1)+weights r (x,y) =
    (profile r (x+1)-profile r x)*(profile r (y+1)-profile r y) by simp [weights];ring,
    abs_mul]
  calc
    _ ≤ (16/(r:ℝ)^2)*(16/(r:ℝ)^2) := mul_le_mul
      (abs_profile_firstDifference_le r hr x) (abs_profile_firstDifference_le r hr y)
      (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Passing to an arbitrary real radius changes constants only. -/
theorem floor_radius_bounds {ρ : ℝ} (hρ : 1 ≤ ρ) :
    1 ≤ ⌊ρ⌋₊ ∧ ρ / 2 ≤ (⌊ρ⌋₊ : ℝ) ∧ (⌊ρ⌋₊ : ℝ) ≤ ρ := by
  have h₁ : 1 ≤ ⌊ρ⌋₊ := Nat.le_floor (by simpa using hρ)
  have h₂ : (1 : ℝ) ≤ ⌊ρ⌋₊ := by exact_mod_cast h₁
  refine ⟨h₁, ?_, Nat.floor_le (by linarith)⟩
  linarith [Nat.lt_floor_add_one ρ]

/-- The support and weight size for the real radii of the manuscript. -/
theorem realRadius_weights_le {ρ : ℝ} (hρ : 1 ≤ ρ) (z : ℤ × ℤ) :
    weights ⌊ρ⌋₊ z ≤ 64 / ρ^2 := by
  obtain ⟨hr,hl,_hu⟩ := floor_radius_bounds hρ
  have hp : 0 < (⌊ρ⌋₊ : ℝ) := by linarith
  calc
    _ ≤ 16/(⌊ρ⌋₊ : ℝ)^2 := weights_le _ hr _
    _ ≤ 16/(ρ/2)^2 := by
      gcongr
    _ = _ := by ring

theorem realRadius_firstDifference_le {ρ : ℝ} (hρ : 1 ≤ ρ) (x y : ℤ) :
    |weights ⌊ρ⌋₊ (x+1,y)-weights ⌊ρ⌋₊ (x,y)| ≤ 512/ρ^3 := by
  obtain ⟨hr,hl,_hu⟩ := floor_radius_bounds hρ
  have hp : 0 < (⌊ρ⌋₊ : ℝ) := by linarith
  calc
    _ ≤ 64/(⌊ρ⌋₊ : ℝ)^3 := abs_weights_firstDifference_horizontal _ hr _ _
    _ ≤ 64/(ρ/2)^3 := by gcongr
    _ = _ := by ring

theorem realRadius_secondDifference_le {ρ : ℝ} (hρ : 1 ≤ ρ) (x y : ℤ) :
    |weights ⌊ρ⌋₊ (x+1,y)-2*weights ⌊ρ⌋₊ (x,y)+weights ⌊ρ⌋₊ (x-1,y)| ≤ 4608/ρ^4 := by
  obtain ⟨hr,hl,_hu⟩ := floor_radius_bounds hρ
  have hp : 0 < (⌊ρ⌋₊ : ℝ) := by linarith
  calc
    _ ≤ 288/(⌊ρ⌋₊ : ℝ)^4 := abs_weights_secondDifference_horizontal _ hr _ _
    _ ≤ 288/(ρ/2)^4 := by gcongr
    _ = _ := by ring

theorem realRadius_mixedDifference_le {ρ : ℝ} (hρ : 1 ≤ ρ) (x y : ℤ) :
    |weights ⌊ρ⌋₊ (x+1,y+1)-weights ⌊ρ⌋₊ (x+1,y)-
      weights ⌊ρ⌋₊ (x,y+1)+weights ⌊ρ⌋₊ (x,y)| ≤ 4096/ρ^4 := by
  obtain ⟨hr,hl,_hu⟩ := floor_radius_bounds hρ
  have hp : 0 < (⌊ρ⌋₊ : ℝ) := by linarith
  calc
    _ ≤ 256/(⌊ρ⌋₊ : ℝ)^4 := abs_weights_mixedDifference _ hr _ _
    _ ≤ 256/(ρ/2)^4 := by gcongr
    _ = _ := by ring

end

end SquareIce.Analysis.O2AveragingWeights
