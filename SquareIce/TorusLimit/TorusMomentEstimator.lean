import SquareIce.TorusLimit.AbsoluteHeightWiredFKG
import SquareIce.TorusLimit.TorusHeightRepresentatives
import SquareIce.TorusLimit.TorusHeightHolley
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Finite torus second-moment estimators from absolute-height FKG

On the globally unisigned zero-winding sector, the established absolute-height
FKG inequality compares two sites. Young's inequality turns it into a lower
bound for the sum of the two genuine signed-height second moments. The upper
bounds are the deterministic planar `L¹` Lipschitz estimates.

The globally unisigned restriction is essential: this file does not assert
absolute-height FKG on the full zero-winding torus.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

/-- The signed real height of an actual configuration in the globally wired
zero-winding torus sector. -/
def wiredHeight {n : ℕ} [NeZero n]
    (ω : UnisignedZeroWindingEnvironment n) (x : Lattice) : ℝ :=
  normalizedHeight (periodicLift ω.1.1) x

/-- Its absolute value, also equal to evaluation of `unisignedAbsoluteHeight`. -/
def wiredAbsHeight {n : ℕ} [NeZero n]
    (ω : UnisignedZeroWindingEnvironment n) (x : Lattice) : ℝ :=
  |wiredHeight ω x|

/-- First absolute-height moment under the actual uniform globally wired law. -/
noncomputable def wiredFirstAbsMoment (n : ℕ) [NeZero n]
    [Nonempty (UnisignedZeroWindingEnvironment n)] (x : Lattice) : ℝ :=
  ∫ ω, wiredAbsHeight ω x ∂unisignedZeroWindingMeasure n

/-- Second moment of the genuine signed height under the same law. -/
noncomputable def wiredHeightSecondMoment (n : ℕ) [NeZero n]
    [Nonempty (UnisignedZeroWindingEnvironment n)] (x : Lattice) : ℝ :=
  ∫ ω, (wiredHeight ω x) ^ 2 ∂unisignedZeroWindingMeasure n

lemma integral_unisigned_eq_expect (n : ℕ) [NeZero n]
    [Nonempty (UnisignedZeroWindingEnvironment n)]
    (f : UnisignedZeroWindingEnvironment n → ℝ) :
    (∫ ω, f ω ∂unisignedZeroWindingMeasure n) = 𝔼 ω, f ω := by
  rw [unisignedZeroWindingMeasure, integral_uniformPmfMeasure,
    Fintype.expect_eq_sum_div_card]

@[simp] lemma unisignedAbsoluteHeight_eq_wiredAbsHeight {n : ℕ} [NeZero n]
    (ω : UnisignedZeroWindingEnvironment n) (x : Lattice) :
    ((unisignedAbsoluteHeight ω).1.1.1 x : ℝ) = wiredAbsHeight ω x := by
  rw [wiredAbsHeight, wiredHeight, ← Int.cast_abs]
  rfl

lemma wiredAbsHeight_sq_eq {n : ℕ} [NeZero n]
    (ω : UnisignedZeroWindingEnvironment n) (x : Lattice) :
    (wiredAbsHeight ω x) ^ 2 = (wiredHeight ω x) ^ 2 := by
  exact sq_abs _

/-- Absolute-height FKG in the concrete two-site first-moment form. -/
theorem wired_abs_firstMoment_mul_le (n : ℕ) [NeZero n]
    [Nonempty (UnisignedZeroWindingEnvironment n)] (x y : Lattice) :
    wiredFirstAbsMoment n x * wiredFirstAbsMoment n y ≤
      ∫ ω, wiredAbsHeight ω x * wiredAbsHeight ω y
        ∂unisignedZeroWindingMeasure n := by
  let f : NonnegativeTorusHeight n → ℝ := fun h => h.1.1.1 x
  let g : NonnegativeTorusHeight n → ℝ := fun h => h.1.1.1 y
  have hf₀ : 0 ≤ f := by
    intro h
    change (0 : ℝ) ≤ (h.1.1.1 x : ℝ)
    exact_mod_cast h.2 x
  have hg₀ : 0 ≤ g := by
    intro h
    change (0 : ℝ) ≤ (h.1.1.1 y : ℝ)
    exact_mod_cast h.2 y
  have hf : Monotone f := by
    intro a b hab
    exact Int.cast_le.mpr (hab x)
  have hg : Monotone g := by
    intro a b hab
    exact Int.cast_le.mpr (hab y)
  simpa only [wiredFirstAbsMoment, f, g,
    unisignedAbsoluteHeight_eq_wiredAbsHeight] using
    unisignedZeroWindingMeasure_abs_fkg n f g hf₀ hg₀ hf hg

/-- The FKG/Young two-site lower estimator for actual signed-height second
moments. -/
theorem wired_twoSite_secondMoment_lower (n : ℕ) [NeZero n]
    [Nonempty (UnisignedZeroWindingEnvironment n)] (x y : Lattice) :
    2 * wiredFirstAbsMoment n x * wiredFirstAbsMoment n y ≤
      wiredHeightSecondMoment n x + wiredHeightSecondMoment n y := by
  have hfkg := wired_abs_firstMoment_mul_le n x y
  have hyoung :
      (∫ ω, 2 * (wiredAbsHeight ω x * wiredAbsHeight ω y)
          ∂unisignedZeroWindingMeasure n) ≤
        ∫ ω, ((wiredHeight ω x) ^ 2 + (wiredHeight ω y) ^ 2)
          ∂unisignedZeroWindingMeasure n := by
    simp_rw [integral_unisigned_eq_expect]
    apply Finset.expect_le_expect
    intro ω _hω
    rw [← wiredAbsHeight_sq_eq ω x, ← wiredAbsHeight_sq_eq ω y]
    nlinarith [sq_nonneg (wiredAbsHeight ω x - wiredAbsHeight ω y)]
  rw [integral_const_mul, integral_add] at hyoung
  · rw [wiredHeightSecondMoment, wiredHeightSecondMoment]
    nlinarith
  all_goals
    exact Integrable.of_finite

/-- Pointwise Lipschitz upper bound for the squared absolute height. -/
lemma wiredHeight_sq_le (n : ℕ) [NeZero n]
    (ω : UnisignedZeroWindingEnvironment n) (x : Lattice) :
    (wiredHeight ω x) ^ 2 ≤ (l1Distance x 0 : ℝ) ^ 2 := by
  have hh := abs_normalizedHeight_sub_le (periodicLift ω.1.1) x 0
  rw [normalizedHeight_zero, sub_zero] at hh
  have hr : |wiredHeight ω x| ≤ (l1Distance x 0 : ℝ) := by
    rw [wiredHeight]
    exact_mod_cast hh
  have hs := pow_le_pow_left₀ (abs_nonneg (wiredHeight ω x)) hr 2
  simpa only [sq_abs] using hs

/-- Quadratic deterministic upper estimator under the uniform wired law. -/
theorem wiredHeightSecondMoment_le (n : ℕ) [NeZero n]
    [Nonempty (UnisignedZeroWindingEnvironment n)] (x : Lattice) :
    wiredHeightSecondMoment n x ≤ (l1Distance x 0 : ℝ) ^ 2 := by
  rw [wiredHeightSecondMoment, integral_unisigned_eq_expect]
  calc
    (𝔼 ω : UnisignedZeroWindingEnvironment n, (wiredHeight ω x) ^ 2) ≤
        𝔼 _ω : UnisignedZeroWindingEnvironment n, (l1Distance x 0 : ℝ) ^ 2 := by
      apply Finset.expect_le_expect
      intro ω _hω
      exact wiredHeight_sq_le n ω x
    _ = (l1Distance x 0 : ℝ) ^ 2 := Fintype.expect_const _

/-- The absolute height at either neighbour of the origin is exactly one. -/
@[simp] lemma wiredAbsHeight_one_zero {n : ℕ} [NeZero n]
    (ω : UnisignedZeroWindingEnvironment n) :
    wiredAbsHeight ω (1, 0) = 1 := by
  have hh := abs_height_one_zero (zeroWindingHeight ω.1)
  rw [wiredAbsHeight, wiredHeight]
  exact_mod_cast hh

/-- The first absolute moment at `(1,0)` is one. -/
@[simp] theorem wiredFirstAbsMoment_one_zero (n : ℕ) [NeZero n]
    [Nonempty (UnisignedZeroWindingEnvironment n)] :
    wiredFirstAbsMoment n (1, 0) = 1 := by
  rw [wiredFirstAbsMoment, integral_unisigned_eq_expect]
  simp

/-- The signed second moment at `(1,0)` is one. -/
@[simp] theorem wiredHeightSecondMoment_one_zero (n : ℕ) [NeZero n]
    [Nonempty (UnisignedZeroWindingEnvironment n)] :
    wiredHeightSecondMoment n (1, 0) = 1 := by
  rw [wiredHeightSecondMoment, integral_unisigned_eq_expect]
  have hs (ω : UnisignedZeroWindingEnvironment n) :
      (wiredHeight ω (1, 0)) ^ 2 = 1 := by
    rw [← wiredAbsHeight_sq_eq, wiredAbsHeight_one_zero]
    norm_num
  simp_rw [hs]
  exact Fintype.expect_const _

/-- Anchoring one site at a neighbour of the origin gives an explicit lower
estimator at every other site. -/
theorem wired_secondMoment_lower_from_neighbour (n : ℕ) [NeZero n]
    [Nonempty (UnisignedZeroWindingEnvironment n)] (x : Lattice) :
    2 * wiredFirstAbsMoment n x - 1 ≤ wiredHeightSecondMoment n x := by
  have hh := wired_twoSite_secondMoment_lower n (1, 0) x
  rw [wiredFirstAbsMoment_one_zero, wiredHeightSecondMoment_one_zero] at hh
  nlinarith

/-- Taking both FKG sites equal gives the one-site Jensen lower bound, here
as a direct consequence of the same two-site inequality. -/
theorem wired_firstAbsMoment_sq_le_secondMoment (n : ℕ) [NeZero n]
    [Nonempty (UnisignedZeroWindingEnvironment n)] (x : Lattice) :
    (wiredFirstAbsMoment n x) ^ 2 ≤ wiredHeightSecondMoment n x := by
  have hh := wired_twoSite_secondMoment_lower n x x
  nlinarith [sq_nonneg (wiredFirstAbsMoment n x)]

/-- Complete finite two-sided estimator at one site. The first lower term is
always nonnegative; the second is the new neighbour-anchored FKG comparison. -/
theorem wired_secondMoment_twoSided_estimator (n : ℕ) [NeZero n]
    [Nonempty (UnisignedZeroWindingEnvironment n)] (x : Lattice) :
    max ((wiredFirstAbsMoment n x) ^ 2)
        (2 * wiredFirstAbsMoment n x - 1) ≤ wiredHeightSecondMoment n x ∧
      wiredHeightSecondMoment n x ≤ (l1Distance x 0 : ℝ) ^ 2 := by
  refine ⟨max_le (wired_firstAbsMoment_sq_le_secondMoment n x)
    (wired_secondMoment_lower_from_neighbour n x), ?_⟩
  exact wiredHeightSecondMoment_le n x

/-- In particular, a first absolute moment larger than `1/2` forces a strictly
positive second moment, with the displayed explicit margin. -/
theorem wired_secondMoment_pos_of_firstAbsMoment_gt_half (n : ℕ) [NeZero n]
    [Nonempty (UnisignedZeroWindingEnvironment n)] {x : Lattice}
    (hx : 1 < 2 * wiredFirstAbsMoment n x) :
    0 < wiredHeightSecondMoment n x := by
  have hh := wired_secondMoment_lower_from_neighbour n x
  linarith

/-- Nonnegative periodic heights with prescribed exterior data. Restricting to
this cone is what makes the unshifted square an increasing observable. -/
def nonnegativeExteriorBoundaryFinset (n : ℕ) [NeZero n]
    (D : Set Lattice) (ξ : Lattice → ℤ) : Finset (NonnegativeTorusHeight n) := by
  classical
  exact Finset.univ.filter fun h => ExteriorBoundary D ξ h.1

@[simp] lemma mem_nonnegativeExteriorBoundaryFinset {n : ℕ} [NeZero n]
    {D : Set Lattice} {ξ : Lattice → ℤ} {h : NonnegativeTorusHeight n} :
    h ∈ nonnegativeExteriorBoundaryFinset n D ξ ↔ ExteriorBoundary D ξ h.1 := by
  classical
  simp [nonnegativeExteriorBoundaryFinset]

/-- Normalized second moment of the genuine nonnegative torus height with fixed
exterior data. The comparison theorem below includes nonemptiness hypotheses,
so these are genuine uniform conditional averages. -/
noncomputable def nonnegativeExteriorSecondMoment (n : ℕ) [NeZero n]
    (D : Set Lattice) (ξ : Lattice → ℤ) (x : Lattice) : ℝ :=
  (∑ h ∈ nonnegativeExteriorBoundaryFinset n D ξ, (h.1.1.1 x : ℝ) ^ 2) /
    (nonnegativeExteriorBoundaryFinset n D ξ).card

/-- Holley comparison of the actual second moment on the nonnegative periodic
height cone. On the full signed lattice `h(x)^2` is not increasing, so the
nonnegativity restriction is essential and explicit. -/
theorem nonnegativeExteriorSecondMoment_le_of_ordered (n : ℕ) [NeZero n]
    (D : Set Lattice) (ξ η : Lattice → ℤ)
    (hξ : ∃ h : NonnegativeTorusHeight n, ExteriorBoundary D ξ h.1)
    (hη : ∃ h : NonnegativeTorusHeight n, ExteriorBoundary D η h.1)
    (hξη : ∀ x, x ∉ D → ξ x ≤ η x) (x : Lattice) :
    nonnegativeExteriorSecondMoment n D ξ x ≤
      nonnegativeExteriorSecondMoment n D η x := by
  classical
  have hs : (nonnegativeExteriorBoundaryFinset n D ξ).Nonempty := by
    obtain ⟨h, hh⟩ := hξ
    exact ⟨h, mem_nonnegativeExteriorBoundaryFinset.mpr hh⟩
  have ht : (nonnegativeExteriorBoundaryFinset n D η).Nonempty := by
    obtain ⟨h, hh⟩ := hη
    exact ⟨h, mem_nonnegativeExteriorBoundaryFinset.mpr hh⟩
  unfold nonnegativeExteriorSecondMoment
  refine uniform_holley_finset _ _ hs ht ?_
    (fun h : NonnegativeTorusHeight n => (h.1.1.1 x : ℝ) ^ 2) ?_ ?_
  · intro a ha b hb
    rw [mem_nonnegativeExteriorBoundaryFinset] at ha hb
    constructor
    · rw [mem_nonnegativeExteriorBoundaryFinset]
      intro z hz
      simp only [nonnegativeTorusHeight_inf_apply]
      rw [ha z hz, hb z hz, min_eq_left (hξη z hz)]
    · rw [mem_nonnegativeExteriorBoundaryFinset]
      intro z hz
      simp only [nonnegativeTorusHeight_sup_apply]
      rw [ha z hz, hb z hz, max_eq_right (hξη z hz)]
  · intro h
    positivity
  · intro a b hab
    have ha0 : (0 : ℝ) ≤ (a.1.1.1 x : ℝ) := by
      exact_mod_cast a.2 x
    have hax : (a.1.1.1 x : ℝ) ≤ (b.1.1.1 x : ℝ) := by
      exact_mod_cast hab x
    exact pow_le_pow_left₀ ha0 hax 2

end
end SquareIce.TorusLimit
