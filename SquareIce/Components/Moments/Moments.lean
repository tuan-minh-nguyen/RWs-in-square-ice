import SquareIce.Components.Radius.Tails
import SquareIce.Components.Moments.TailMoments

/-!
# Uniform moments of the same-scale component count

This is the conditional bridge between the crossing-tail interface and the
proved measurable-integer-count moment theorem.  No crossing, arm, trapping,
box-counting or measurability assertion is discharged here.
-/

open scoped ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentCountData

variable {Ω V X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Package one fixed `(x,t)` count and its proved tail as the generic input to
`TailMoments`. -/
noncomputable def toNatExponentialTail (D : ComponentCountData Ω V X μ)
    [IsProbabilityMeasure μ]
    (x : X) (t : ℝ) (ht : 1 ≤ t) (hmeas : Measurable (fun ω => D.N ω x t)) :
    NatExponentialTail Ω μ where
  N := fun ω => D.N ω x t
  measurable_N := hmeas
  C := uniformTailPrefactor D
  c := countRate D
  C_pos := uniformTailPrefactor_pos D
  c_pos := countRate_pos D
  tail := D.measure_count_ge_le_exp x ht

/-- `eq:same.scale.moment.bound`, uniformly in every `x` and every real
`t ≥ 1`. The bound is finite for each natural `p`; all large- and small-scale
probabilistic/geometric inputs are fields of `D`, while measurability is kept
as the explicit hypothesis `hmeas`. -/
theorem exists_uniform_moment_bound (D : ComponentCountData Ω V X μ)
    [IsProbabilityMeasure μ]
    (hmeas : ∀ (x : X) (t : ℝ), Measurable (fun ω => D.N ω x t)) (p : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : X) (t : ℝ), 1 ≤ t →
      ∫ ω, (D.N ω x t : ℝ) ^ p ∂μ ≤ Cp := by
  classical
  cases isEmpty_or_nonempty X with
  | inl hX =>
      refine ⟨1, by norm_num, ?_⟩
      intro x
      exact False.elim (hX.false x)
  | inr hX =>
      let x0 : X := Classical.choice hX
      let E0 := D.toNatExponentialTail x0 1 (by norm_num) (hmeas x0 1)
      refine ⟨NatExponentialTail.momentBound E0 p,
        NatExponentialTail.momentBound_pos E0 p, ?_⟩
      intro x t ht
      let E := D.toNatExponentialTail x t ht (hmeas x t)
      have h := NatExponentialTail.integral_moment_le E p
      have heq : NatExponentialTail.momentBound E p =
          NatExponentialTail.momentBound E0 p := rfl
      rw [← heq]
      exact h

end SquareIce.ComponentCountData
