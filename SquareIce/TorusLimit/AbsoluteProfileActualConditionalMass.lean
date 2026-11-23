import SquareIce.TorusLimit.AbsoluteProfileOuterLawThroughSumWeight

/-!
# Conditional two-fibre mass in the actual positively wired sector

This file repairs only the final ratio transfer in the rejected
`actual_conditionalMass_cases`. The numerator and denominator are both
converted between `weight * indicator` and `indicator-weight` form. The
ratio-transfer identity is then used in the direction
`environment ratio = profile ratio`.

This is a finite two-fibre statement, not a global outer-law comparison.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

local instance actualConditionalMassPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1600000

/-- **The conditional mass in the actual positively wired Gibbs sector.** In
the uniform law on the positively wired zero-winding square-ice sector, the
conditional probability that a profile of the class "agrees with `ξ` off `v`"
is the lower profile `ξ` (equivalently `|h_v| = 0`) is exactly the DCHLRR
one-site mass, in both the no-contact and the boundary-contact case. -/
theorem actual_conditionalMass_cases {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v)
    (hnbr : ∀ u : Vertex n, (torusGraph n).Adj u v → torusHeightAt ξ.1 u = 1)
    (hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v)
    (hBξ : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B) :
    let hBη := positiveBoundaryCondition_insertion_of_not_mem hins B hBξ hvB
    let num : PositiveBoundaryZeroWindingEnvironment n B → ℝ := fun ω =>
      if (∀ u : Vertex n, u ≠ v →
            torusHeightAt (positiveBoundaryAbsoluteHeight ω).1 u = torusHeightAt ξ.1 u) ∧
          positiveBoundaryAbsoluteHeight ω = ξ then 1 else 0
    let den : PositiveBoundaryZeroWindingEnvironment n B → ℝ := fun ω =>
      if (∀ u : Vertex n, u ≠ v →
            torusHeightAt (positiveBoundaryAbsoluteHeight ω).1 u = torusHeightAt ξ.1 u) then
        1 else 0
    (¬ ComponentTouches η B (insertedComponent hins) →
      (∑ ω, num ω) / (∑ ω, den ω) =
        (2 : ℝ) ^ Fintype.card (AdjacentFreeComponent ξ B v) /
          (2 + (2 : ℝ) ^ Fintype.card (AdjacentFreeComponent ξ B v))) ∧
    (ComponentTouches η B (insertedComponent hins) →
      (∑ ω, num ω) / (∑ ω, den ω) =
        (2 : ℝ) ^ Fintype.card (AdjacentFreeComponent ξ B v) /
          (1 + (2 : ℝ) ^ Fintype.card (AdjacentFreeComponent ξ B v))) := by
  dsimp only
  have hBη : ∀ u ∈ B, 0 < torusHeightAt η.1 u :=
    positiveBoundaryCondition_insertion_of_not_mem hins B hBξ hvB
  have hsumDen := sum_weight_class hins hnbr hu0 B hBξ hBη
  have hposDen : (0 : ℝ) < ∑ ζ : PositiveBoundaryProfile n B,
      (if (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u) then
        positiveBoundaryWeight ζ else 0) := by
    rw [hsumDen]
    have h1 := positiveBoundaryWeight_pos (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B)
    have h2 := positiveBoundaryWeight_pos (⟨η, hBη⟩ : PositiveBoundaryProfile n B)
    linarith
  have hnum' : (∑ ζ : PositiveBoundaryProfile n B, positiveBoundaryWeight ζ *
      (if (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u) ∧
        ζ.1 = ξ then (1 : ℝ) else 0)) = ∑ ζ : PositiveBoundaryProfile n B,
      (if (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u) ∧
        ζ.1 = ξ then positiveBoundaryWeight ζ else 0) := by
    apply Finset.sum_congr rfl
    intro ζ _
    exact mul_indicator _ _
  have hden' : (∑ ζ : PositiveBoundaryProfile n B, positiveBoundaryWeight ζ *
      (if (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u) then
        (1 : ℝ) else 0)) = ∑ ζ : PositiveBoundaryProfile n B,
      (if (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u) then
        positiveBoundaryWeight ζ else 0) := by
    apply Finset.sum_congr rfl
    intro ζ _
    exact mul_indicator _ _
  have hG : (∑ ζ : PositiveBoundaryProfile n B, positiveBoundaryWeight ζ *
      (if (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u) then
        (1 : ℝ) else 0)) ≠ 0 := by
    rw [hden']
    exact ne_of_gt hposDen
  refine ⟨fun hfree => ?_, fun htouch => ?_⟩
  · have hprof := (conditional_profileMass_cases hins hnbr hu0 B hBξ hvB).1 hfree
    have henv := profileRatio_eq_environmentRatio (n := n) B
      (fun ξ' : NonnegativeTorusHeight n => if (∀ u : Vertex n, u ≠ v →
            torusHeightAt ξ'.1 u = torusHeightAt ξ.1 u) ∧ ξ' = ξ then 1 else 0)
      (fun ξ' : NonnegativeTorusHeight n => if (∀ u : Vertex n, u ≠ v →
            torusHeightAt ξ'.1 u = torusHeightAt ξ.1 u) then 1 else 0) hG
    rw [hnum', hden'] at henv
    exact henv.symm.trans hprof
  · have hprof := (conditional_profileMass_cases hins hnbr hu0 B hBξ hvB).2 htouch
    have henv := profileRatio_eq_environmentRatio (n := n) B
      (fun ξ' : NonnegativeTorusHeight n => if (∀ u : Vertex n, u ≠ v →
            torusHeightAt ξ'.1 u = torusHeightAt ξ.1 u) ∧ ξ' = ξ then 1 else 0)
      (fun ξ' : NonnegativeTorusHeight n => if (∀ u : Vertex n, u ≠ v →
            torusHeightAt ξ'.1 u = torusHeightAt ξ.1 u) then 1 else 0) hG
    rw [hnum', hden'] at henv
    exact henv.symm.trans hprof

end
end SquareIce.TorusLimit
