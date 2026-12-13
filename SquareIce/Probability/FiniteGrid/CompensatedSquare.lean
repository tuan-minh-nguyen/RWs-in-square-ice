/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.FiniteGrid.CompensatedProduct

set_option maxHeartbeats 1000000

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableCandidate

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableConvergence
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Conditional increment squares equal conditional increments of squares for a
square-integrable real martingale. -/
lemma condExp_increment_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX : Martingale X N P) (hX2 : ∀ n, MemLp (X n) 2 P) (n : ℕ) :
    P[fun z => (X (n + 1) z - X n z) ^ 2 | N n] =ᵐ[P]
      P[fun z => (X (n + 1) z) ^ 2 - (X n z) ^ 2 | N n] := by
  simpa only [pow_two] using condExp_increment_mul hX hX hX2 hX2 n

/-- The native conditional increment-square sum is the Doob predictable part. -/
lemma gridVariation_eq_predictablePart {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX : Martingale X N P) (hX2 : ∀ n, MemLp (X n) 2 P) (n : ℕ) :
    predictablePart (fun n z => (X n z) ^ 2) N P n =ᵐ[P]
      gridPredictableQuadraticVariation P N X n := by
  filter_upwards [gridCovariation_eq_predictablePart hX hX hX2 hX2 n] with z hz
  simpa only [gridPredictableQuadraticVariation, gridPredictableCovariation, pow_two] using hz

/-- The square minus its native predictable quadratic variation is a discrete
martingale. -/
lemma martingale_sq_sub_gridPredictableQuadraticVariation
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX : Martingale X N P) (hX2 : ∀ n, MemLp (X n) 2 P) :
    Martingale (fun n z => (X n z) ^ 2 - gridPredictableQuadraticVariation P N X n z) N P := by
  simpa only [gridPredictableQuadraticVariation, gridPredictableCovariation, pow_two] using
    martingale_mul_sub_gridPredictableCovariation hX hX hX2 hX2

end

end SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableCandidate
