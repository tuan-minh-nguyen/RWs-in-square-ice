import SquareIce.Probability.RaySpinkaTwoStep

set_option maxRecDepth 4000

/-!
# Exact dyadic scale loss on the genuine two-height, two-step trace

The previous two-step module computes only the exponent change between the two
children.  This module retains the actual parent in the Ray--Spinka
`oldPrime`/`new` comparison.  The parent `diamond 4` has enclosed exponent one;
the terminal singleton has exponent zero.  Thus the total decrement is one.
The intermediate child-to-grandchild decrement remains zero.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel SquareIce LoopGeometry

noncomputable section

/-- The dyadic radius-two box is contained in the actual parent domain. -/
lemma vertexBox_two_subset_diamond_four :
    vertexBox 0 (2 ^ 1) ⊆ diamond 4 := by
  intro z hz
  rw [mem_diamond_iff_radius]
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc] at hz
  norm_num at hz
  omega

/-- The radius-one box condition needed to access the selected exponent. -/
lemma vertexBox_one_subset_diamond_four :
    vertexBox 0 (2 ^ 0) ⊆ diamond 4 := by
  intro z hz
  rw [mem_diamond_iff_radius]
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc] at hz
  norm_num at hz
  omega

/-- No dyadic box of exponent at least two is contained in the parent. -/
lemma not_vertexBox_subset_diamond_four_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ¬ vertexBox 0 (2 ^ n) ⊆ diamond 4 := by
  intro hbox
  have hz : ((4, 4) : ℤ × ℤ) ∈ vertexBox 0 (2 ^ n) := by
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc]
    norm_num
    have hp : (2 : ℕ) ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    have hpZ : (4 : ℤ) ≤ (2 : ℤ) ^ n := by exact_mod_cast hp
    omega
  have hm := hbox hz
  norm_num [mem_diamond] at hm

/-- The actual parent's enclosed dyadic exponent is exactly one. -/
theorem enclosedDyadicExponent_diamond_four :
    enclosedDyadicExponent (diamond 4) 0 = 1 := by
  apply Nat.le_antisymm
  · by_contra hn
    have hge : 2 ≤ enclosedDyadicExponent (diamond 4) 0 := by omega
    exact not_vertexBox_subset_diamond_four_of_two_le hge
      (vertexBox_enclosedDyadicExponent
        (D := diamond 4) (v := 0) vertexBox_one_subset_diamond_four)
  · exact le_enclosedDyadicExponent vertexBox_two_subset_diamond_four

@[simp] lemma twoStepParent_enclosed_scale (b : Bool) :
    (twoStepParent b).certificate.enclosed = diamond 4 := rfl

/-- Loss from the actual old parent to the first essential child. -/
def twoStepFirstScaleLoss (b : Bool) : ℕ :=
  dyadicRadiusDecrement (twoStepParent b).certificate.enclosed
    (twoStepFirst b).certificate.enclosed 0

/-- Loss from the first essential child to the second essential child. -/
def twoStepSecondScaleLoss (b : Bool) : ℕ :=
  dyadicRadiusDecrement (twoStepFirst b).certificate.enclosed
    (twoStepSecond b).certificate.enclosed 0

/-- Total loss from the actual old parent through both essential transitions. -/
def twoStepTotalScaleLoss (b : Bool) : ℕ :=
  dyadicRadiusDecrement (twoStepParent b).certificate.enclosed
    (twoStepSecond b).certificate.enclosed 0

/-- The first transition loses exactly one dyadic exponent. -/
theorem twoStepFirstScaleLoss_eq_one (b : Bool) :
    twoStepFirstScaleLoss b = 1 := by
  rw [twoStepFirstScaleLoss, twoStepParent_enclosed_scale,
    (twoStep_children_spec b).1, dyadicRadiusDecrement,
    enclosedDyadicExponent_diamond_four,
    enclosedDyadicExponent_diamond_two]

/-- The next transition has zero loss; strict nesting alone does not force more. -/
theorem twoStepSecondScaleLoss_eq_zero (b : Bool) :
    twoStepSecondScaleLoss b = 0 := by
  rw [twoStepSecondScaleLoss, (twoStep_children_spec b).1,
    (twoStep_children_spec b).2.1, dyadicRadiusDecrement,
    enclosedDyadicExponent_diamond_two,
    enclosedDyadicExponent_singleton_zero]

/-- The full two-stage old-parent/new-domain comparison has positive loss one. -/
theorem twoStepTotalScaleLoss_eq_one (b : Bool) :
    twoStepTotalScaleLoss b = 1 := by
  rw [twoStepTotalScaleLoss, twoStepParent_enclosed_scale,
    (twoStep_children_spec b).2.1, dyadicRadiusDecrement,
    enclosedDyadicExponent_diamond_four,
    enclosedDyadicExponent_singleton_zero]

/-- Exact telescoping of the two successive decrements. -/
theorem twoStepScaleLoss_telescopes (b : Bool) :
    twoStepFirstScaleLoss b + twoStepSecondScaleLoss b =
      twoStepTotalScaleLoss b := by
  rw [twoStepFirstScaleLoss_eq_one, twoStepSecondScaleLoss_eq_zero,
    twoStepTotalScaleLoss_eq_one]

/-- Every sample in the actual two-height law has strictly positive total loss. -/
theorem twoStep_totalScaleLoss_pos (b : Bool) :
    0 < twoStepTotalScaleLoss b := by
  rw [twoStepTotalScaleLoss_eq_one]
  exact Nat.zero_lt_one

/-- The positive-total-loss event has normalized real probability one. -/
theorem twoStepUniformLaw_probability_positive_totalScaleLoss :
    Coupling.probability twoStepUniformLaw
      {b | 0 < twoStepTotalScaleLoss b} = 1 := by
  have hevent : {b | 0 < twoStepTotalScaleLoss b} = Set.univ := by
    ext b
    simp [twoStep_totalScaleLoss_pos]
  rw [hevent, Coupling.probability_univ]

/-- The same positive-loss event has `ENNReal` outer-measure one, directly
on the true normalized PMF rather than only after a real-valued conversion. -/
theorem twoStepUniformLaw_toOuterMeasure_positive_totalScaleLoss :
    twoStepUniformLaw.toOuterMeasure {b | 0 < twoStepTotalScaleLoss b} = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro b _hb
  exact twoStep_totalScaleLoss_pos b

/-- The existing two-height law is invariant under its actual height-reflection
involution on the two orientations. -/
theorem twoStepUniformLaw_map_reflection :
    twoStepUniformLaw.map Equiv.boolNot = twoStepUniformLaw := by
  exact uniformOfFintype_map_equiv Equiv.boolNot

/-- The actual total scale statistic is invariant under that reflection. -/
theorem twoStepTotalScaleLoss_reflected (b : Bool) :
    twoStepTotalScaleLoss (Equiv.boolNot b) = twoStepTotalScaleLoss b := by
  rw [twoStepTotalScaleLoss_eq_one, twoStepTotalScaleLoss_eq_one]

/-- The expected total decrement under the genuine two-height law is exactly one. -/
theorem twoStepUniformLaw_expect_totalScaleLoss :
    Coupling.expect twoStepUniformLaw
      (fun b => (twoStepTotalScaleLoss b : ℝ)) = 1 := by
  simp [Coupling.expect, twoStepTotalScaleLoss_eq_one, twoStepUniformLaw,
    PMF.uniformOfFintype_apply]

end

end SquareIce.RaySpinka
