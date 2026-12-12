import SquareIce.Probability.Whitt.GridConvergence

/-! # Continuous brackets with a linear limit on the unit interval -/

open MeasureTheory Filter Set Topology
open scoped NNReal

namespace SquareIce.Whitt.Planar

/-- The predictable variance of the limiting process is `v * t`. We apply
these conditions to the two projections and to their sum. -/
structure Bracket {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (F : ℕ → Filtration ℝ≥0 mΩ)
    (M B : ℕ → ℝ≥0 → Ω → ℝ) (v : ℝ) : Prop where
  compensated : ∀ n, Martingale (fun s ω => M n s ω ^ 2 - B n s ω) (F n) P
  continuous : ∀ n, ∀ᵐ ω ∂P, Continuous (fun u => B n u ω)
  mono : ∀ n, ∀ᵐ ω ∂P, Monotone (fun u => B n u ω)
  zero : ∀ n, B n 0 =ᵐ[P] 0
  limit : ∀ t : ℝ≥0, t ≤ 1 → TendstoInMeasure P (fun n => B n t) atTop (fun _ => v * (t : ℝ))

end SquareIce.Whitt.Planar
