import SquareIce.TorusLimit.WiredAlternatingArm
import SquareIce.TorusLimit.WiredRadiusWeakMoment

/-!
# Finite-wired capped-radius moments controlled by cut arms

The existing dyadic capped-radius estimate applies to the actual full-plane
pushforward of every positively wired zero-winding torus law.  Below scale
`64`, a tail probability is bounded by one.  At every later dyadic scale, the
literal cut-arm first-defect event dominates the radius tail.  Consequently
every capped moment has an explicit finite sum bound in terms of the actual
cut-arm probabilities, with no volume-cardinality or infinite-component
convention change.

The quadratic DKKLM arm-decay estimate is not assumed.  Supplying it uniformly
is the remaining input needed to turn the exact arm sum into a scale-uniform
moment bound.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

set_option maxHeartbeats 800000

local instance radiusArmPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Change variables from the proved full-plane wired pushforward to the
literal finite wired configuration space. -/
lemma integral_wired_cappedComponentRadius_pow_eq_map
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (hseed : OddFace seed) (N p : ℕ) :
    (∫ ω, (cappedComponentRadius seed ((2 : ℝ) ^ N)
        (periodicLift ω.1.1)) ^ p ∂positiveBoundaryZeroWindingMeasure n B) =
    ∫ η, (cappedComponentRadius seed ((2 : ℝ) ^ N) η) ^ p
      ∂positiveBoundaryFiniteVolumeMeasure n B := by
  symm
  apply integral_map (measurable_positiveBoundaryLift n B).aemeasurable
  exact ((measurable_cappedComponentRadius seed hseed
    ((2 : ℝ) ^ N)).pow_const p).aestronglyMeasurable

/-- **Finite-wired dyadic capped moments from large-scale tails.**  Only
levels `64 ≤ 2^k` require the supplied estimate.  Smaller levels contribute
their literal probability bound one.  The cap is in `ℝ≥0∞` before `toReal`, so
an infinite component contributes exactly the cap. -/
theorem integral_wired_cappedComponentRadius_pow_le_sum
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (hseed : OddFace seed) (N p : ℕ) (T : ℕ → ℝ)
    (hT : ∀ k, 64 ≤ (2 : ℝ) ^ k →
      (positiveBoundaryFiniteVolumeMeasure n B).real
        (componentRadiusTail seed ((2 : ℝ) ^ k)) ≤ T k) :
    (∫ ω, (cappedComponentRadius seed ((2 : ℝ) ^ N)
        (periodicLift ω.1.1)) ^ p ∂positiveBoundaryZeroWindingMeasure n B) ≤
    1 + ∑ k ∈ Finset.range N, (2 : ℝ) ^ ((k + 1) * p) *
      if 64 ≤ (2 : ℝ) ^ k then T k else 1 := by
  rw [integral_wired_cappedComponentRadius_pow_eq_map n B seed hseed]
  apply CappedRadius.integral_capped_pow_le_sum seed hseed N p
    (fun k => if 64 ≤ (2 : ℝ) ^ k then T k else 1)
  intro k
  by_cases hk : 64 ≤ (2 : ℝ) ^ k
  · simpa only [hk, if_true] using hT k hk
  · simpa only [hk, if_false] using
      (measureReal_le_one : (positiveBoundaryFiniteVolumeMeasure n B).real
        (componentRadiusTail seed ((2 : ℝ) ^ k)) ≤ 1)

/-- At a large source radius, the full-plane wired radius probability is at
most the actual first cut-arm defect probability on the finite wired law. -/
lemma finiteVolume_radiusTail_le_wiredArmTail
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) {L : ℝ} (hL : 64 ≤ L) :
    (positiveBoundaryFiniteVolumeMeasure n B).real
        (componentRadiusTail seed L) ≤
    ∫ ω, (if AbsoluteCutArmTail seed (L / 8) 4 1
        (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
      ∂positiveBoundaryZeroWindingMeasure n B := by
  calc
    (positiveBoundaryFiniteVolumeMeasure n B).real
        (componentRadiusTail seed L) =
      (∑ ξ : PositiveBoundaryProfile n B,
        positiveBoundaryEventWeight (AbsoluteComponentRadiusGt seed L) ξ) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ :=
      positiveBoundaryFiniteVolumeMeasure_real_componentRadiusTop_gt n B seed L
    _ ≤ (∑ ξ : PositiveBoundaryProfile n B,
        positiveBoundaryEventWeight (AbsoluteCutArmTail seed (L / 8) 4 1) ξ) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ :=
      positiveBoundaryWeight_radiusTail_le_cutArmTail n B seed hL
    _ = ∫ ω, (if AbsoluteCutArmTail seed (L / 8) 4 1
        (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
      ∂positiveBoundaryZeroWindingMeasure n B :=
      (integral_positiveBoundaryZeroWinding_event n B
        (AbsoluteCutArmTail seed (L / 8) 4 1)).symm

/-- **Explicit finite-wired capped-radius/cut-arm moment estimate.**  Every
natural moment at every dyadic cap is bounded by the explicit sum of actual
cut-arm probabilities.  No bound on those probabilities is hidden in the
statement. -/
theorem integral_wired_cappedComponentRadius_pow_le_armSum
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (hseed : OddFace seed) (N p : ℕ) :
    (∫ ω, (cappedComponentRadius seed ((2 : ℝ) ^ N)
        (periodicLift ω.1.1)) ^ p ∂positiveBoundaryZeroWindingMeasure n B) ≤
    1 + ∑ k ∈ Finset.range N, (2 : ℝ) ^ ((k + 1) * p) *
      if 64 ≤ (2 : ℝ) ^ k then
        (∫ ω, (if AbsoluteCutArmTail seed (((2 : ℝ) ^ k) / 8) 4 1
          (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
        ∂positiveBoundaryZeroWindingMeasure n B)
      else 1 := by
  apply integral_wired_cappedComponentRadius_pow_le_sum n B seed hseed N p
    (fun k => ∫ ω, (if AbsoluteCutArmTail seed (((2 : ℝ) ^ k) / 8) 4 1
      (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
      ∂positiveBoundaryZeroWindingMeasure n B)
  intro k hk
  exact finiteVolume_radiusTail_le_wiredArmTail n B seed hk

end
end SquareIce.TorusLimit
