import SquareIce.TorusLimit.NativeWindingConditioningDefect

set_option autoImplicit false

/-!
# Exact finite-scale obstruction to direct common-plane identification

The balanced and both-zero-winding positive-even torus laws are related by
conditioning on the additional horizontal period-zero event.  This module
computes the optimal uniform defect between their real probabilities on all
measurable events.  It is exactly `1 - balancedHorizontalPeriodProbability k`.
Consequently the two laws are equal at a fixed scale exactly when the
conditioning event already has full mass.  The explicit maximal-winding sectors
show that this never happens at a positive-even scale.

This is a finite-volume conditioning obstruction to identifying the two input
laws directly.  The separating event changes with volume, so the result does
not assert that two full-plane weak limits must be different, prove or refute
cylinder mixing, or construct `E1.BalancedPlaneLimit`.  A common intended
plane limit still requires a genuine asymptotic same-law theorem.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction

open InfiniteVolume EnvironmentCompact TorusLimit

noncomputable section

/-- On its own conditioning event, the actual both-zero-winding law has mass
one.  This uses the literal positive-even event, not an auxiliary cylinder. -/
theorem zeroWindingProbability_real_horizontalPeriod (k : ℕ) :
    (zeroWindingProbability k : Measure Environment).real
      (horizontalPeriodZero (2 * (k + 1))) = 1 := by
  rw [zeroWindingProbability_real_apply]
  unfold balancedHorizontalPeriodIntersectionProbability
  rw [Set.inter_self]
  exact div_self (balancedHorizontalPeriodProbability_ne_zero k)

/-- The optimal uniform real-probability defect between the two actual torus
laws is exactly the complementary horizontal-winding mass.  The forward
implication is attained by the conditioning event itself. -/
theorem uniform_zeroWinding_balanced_defect_iff (k : ℕ) (c : ℝ) :
    (∀ C : Set Environment, MeasurableSet C →
      |(zeroWindingProbability k : Measure Environment).real C -
        (balancedProbability k : Measure Environment).real C| ≤ c) ↔
      1 - balancedHorizontalPeriodProbability k ≤ c := by
  constructor
  · intro h
    have hw := h (horizontalPeriodZero (2 * (k + 1)))
      (measurableSet_horizontalPeriodZero (2 * (k + 1)))
    rw [zeroWindingProbability_real_horizontalPeriod_sub_balanced] at hw
    have hp : balancedHorizontalPeriodProbability k ≤ 1 := measureReal_le_one
    rw [abs_of_nonneg (sub_nonneg.mpr hp)] at hw
    exact hw
  · intro hc C hC
    exact (abs_zeroWindingProbability_real_sub_balanced_le k C hC).trans hc

/-- At one fixed positive-even scale, the conditioned and unconditioned laws
coincide exactly when their conditioning event has full mass. -/
theorem zeroWindingProbability_eq_balancedProbability_iff (k : ℕ) :
    zeroWindingProbability k = balancedProbability k ↔
      balancedHorizontalPeriodProbability k = 1 := by
  constructor
  · intro h
    have hle : 1 - balancedHorizontalPeriodProbability k ≤ 0 :=
      (uniform_zeroWinding_balanced_defect_iff k 0).1 (by
        intro C _hC
        rw [h]
        simp)
    have hnonneg : 0 ≤ 1 - balancedHorizontalPeriodProbability k :=
      sub_nonneg.mpr measureReal_le_one
    linarith
  · intro hp
    apply ProbabilityMeasure.toMeasure_injective
    ext C hC
    apply (measureReal_eq_measureReal_iff).mp
    have hbound := abs_zeroWindingProbability_real_sub_balanced_le k C hC
    rw [hp] at hbound
    norm_num at hbound
    exact sub_eq_zero.mp hbound

/-- Direct finite-volume identification is impossible at every prescribed
positive-even scale: the two maximal-winding sectors force `p k < 1`. -/
theorem zeroWindingProbability_ne_balancedProbability (k : ℕ) :
    zeroWindingProbability k ≠ balancedProbability k := by
  intro h
  have hp := (zeroWindingProbability_eq_balancedProbability_iff k).1 h
  exact (ne_of_lt (balancedHorizontalPeriodProbability_lt_one k)) hp

/-- Separating-event form of the same scale-explicit obstruction: its mass is
one under the conditioned law but strictly below one under the balanced law. -/
theorem horizontalPeriod_real_mass_gap (k : ℕ) :
    (zeroWindingProbability k : Measure Environment).real
        (horizontalPeriodZero (2 * (k + 1))) = 1 ∧
      (balancedProbability k : Measure Environment).real
        (horizontalPeriodZero (2 * (k + 1))) < 1 := by
  exact ⟨zeroWindingProbability_real_horizontalPeriod k,
    balancedHorizontalPeriodProbability_lt_one k⟩

end

end SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction

#check @SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction.zeroWindingProbability_real_horizontalPeriod
#check @SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction.uniform_zeroWinding_balanced_defect_iff
#check @SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction.zeroWindingProbability_eq_balancedProbability_iff
#check @SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction.zeroWindingProbability_ne_balancedProbability
#check @SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction.horizontalPeriod_real_mass_gap
#print axioms SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction.zeroWindingProbability_real_horizontalPeriod
#print axioms SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction.uniform_zeroWinding_balanced_defect_iff
#print axioms SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction.zeroWindingProbability_eq_balancedProbability_iff
#print axioms SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction.zeroWindingProbability_ne_balancedProbability
#print axioms SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction.horizontalPeriod_real_mass_gap
