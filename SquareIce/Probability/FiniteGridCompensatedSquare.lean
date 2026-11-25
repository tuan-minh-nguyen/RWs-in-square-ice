/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.FiniteGridPredictableCandidate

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

private lemma stronglyAdapted_gridPredictableQuadraticVariation_compensated
    {P : Measure Ω} {N : Filtration ℕ m0} {X : ℕ → Ω → ℝ} :
    StronglyAdapted N (gridPredictableQuadraticVariation P N X) := by
  intro n
  have heq : gridPredictableQuadraticVariation P N X n =
      ∑ k ∈ Finset.range n, P[fun w => (X (k + 1) w - X k w) ^ 2 | N k] := by
    funext z
    simp [gridPredictableQuadraticVariation]
  rw [heq]
  apply Finset.stronglyMeasurable_sum
  intro k hk
  exact stronglyMeasurable_condExp.mono (N.mono (Finset.mem_range_le hk))

/-- Conditional increment squares equal conditional increments of squares for a
square-integrable real martingale. -/
lemma condExp_increment_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX : Martingale X N P) (hX2 : ∀ n, MemLp (X n) 2 P) (n : ℕ) :
    P[fun z => (X (n + 1) z - X n z) ^ 2 | N n] =ᵐ[P]
      P[fun z => (X (n + 1) z) ^ 2 - (X n z) ^ 2 | N n] := by
  have hnext : Integrable (fun z => (X (n + 1) z) ^ 2) P := (hX2 (n + 1)).integrable_sq
  have hnow : Integrable (fun z => (X n z) ^ 2) P := (hX2 n).integrable_sq
  have hincMem : MemLp (fun z => X (n + 1) z - X n z) 2 P := (hX2 (n + 1)).sub (hX2 n)
  have hinc : Integrable (fun z => X (n + 1) z - X n z) P := hincMem.integrable one_le_two
  have hprod : Integrable (fun z => X n z * (X (n + 1) z - X n z)) P :=
    (hX2 n).integrable_mul hincMem
  have hinc0 : P[fun z => X (n + 1) z - X n z | N n] =ᵐ[P] 0 := by
    have hsub := condExp_sub ((hX2 (n + 1)).integrable one_le_two)
      ((hX2 n).integrable one_le_two) (N n)
    have hm := hX.condExp_ae_eq (Nat.le_succ n)
    have hself : P[X n | N n] = X n :=
      condExp_of_stronglyMeasurable (N.le n) (hX.stronglyAdapted n)
        ((hX2 n).integrable one_le_two)
    filter_upwards [hsub, hm, Filter.EventuallyEq.of_eq hself] with z hz hmz hselfz
    change P[fun z => X (n + 1) z - X n z | N n] z = 0
    change P[fun z => X (n + 1) z - X n z | N n] z =
      P[X (n + 1) | N n] z - P[X n | N n] z at hz
    rw [hz, hmz, hselfz, sub_self]
  have hpull := condExp_bilin_of_stronglyMeasurable_left
    (μ := P) (m := N n) (ContinuousLinearMap.mul ℝ ℝ)
    (hX.stronglyAdapted n) hprod hinc
  have hprod0 : P[fun z => X n z * (X (n + 1) z - X n z) | N n] =ᵐ[P] 0 := by
    filter_upwards [hpull, hinc0] with z hz hzero
    change P[fun z => X n z * (X (n + 1) z - X n z) | N n] z =
      X n z * P[fun z => X (n + 1) z - X n z | N n] z at hz
    rw [hz]
    change X n z * P[fun z => X (n + 1) z - X n z | N n] z = 0
    rw [show P[fun z => X (n + 1) z - X n z | N n] z = 0 by
      simpa only [Pi.zero_apply] using hzero, mul_zero]
  have hdecomp : (fun z => (X (n + 1) z - X n z) ^ 2) = fun z =>
      ((X (n + 1) z) ^ 2 - (X n z) ^ 2) -
        2 * (X n z * (X (n + 1) z - X n z)) := by
    funext z
    ring
  have hchange := Filter.EventuallyEq.of_eq (l := ae P)
    (congrArg (fun f : Ω → ℝ => P[f | N n]) hdecomp)
  have hsum := condExp_sub (hnext.sub hnow) (hprod.const_mul 2) (N n)
  have hmul := condExp_smul (μ := P) (m := N n) (c := (2 : ℝ))
    (f := fun z => X n z * (X (n + 1) z - X n z))
  filter_upwards [hchange, hsum, hprod0, hmul] with z hchangez hsumz hzero hmulz
  simp only [Pi.zero_apply] at hzero
  rw [hchangez]
  change P[fun z => (X (n + 1) z ^ 2 - X n z ^ 2) -
      2 * (X n z * (X (n + 1) z - X n z)) | N n] z =
    P[fun z => X (n + 1) z ^ 2 - X n z ^ 2 | N n] z -
      P[fun z => 2 * (X n z * (X (n + 1) z - X n z)) | N n] z at hsumz
  change P[fun z => 2 * (X n z * (X (n + 1) z - X n z)) | N n] z =
    2 * P[fun z => X n z * (X (n + 1) z - X n z) | N n] z at hmulz
  rw [hsumz, hmulz, hzero]
  ring

/-- The native conditional increment-square sum is the Doob predictable part. -/
lemma gridVariation_eq_predictablePart {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX : Martingale X N P) (hX2 : ∀ n, MemLp (X n) 2 P) (n : ℕ) :
    predictablePart (fun n z => (X n z) ^ 2) N P n =ᵐ[P]
      gridPredictableQuadraticVariation P N X n := by
  induction n with
  | zero =>
      filter_upwards [] with z
      simp [predictablePart, gridPredictableQuadraticVariation]
  | succ n ih =>
      rw [predictablePart_add_one]
      have hsucc : gridPredictableQuadraticVariation P N X (n + 1) =
          gridPredictableQuadraticVariation P N X n +
            P[fun z => (X (n + 1) z - X n z) ^ 2 | N n] := by
        funext z
        simp [gridPredictableQuadraticVariation, Finset.sum_range_succ, Pi.add_apply]
      rw [hsucc]
      exact ih.add (condExp_increment_sq hX hX2 n).symm

/-- The square minus its native predictable quadratic variation is a discrete
martingale. -/
lemma martingale_sq_sub_gridPredictableQuadraticVariation
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX : Martingale X N P) (hX2 : ∀ n, MemLp (X n) 2 P) :
    Martingale (fun n z => (X n z) ^ 2 - gridPredictableQuadraticVariation P N X n z) N P := by
  have hsqAdapted : StronglyAdapted N (fun n z => (X n z) ^ 2) := by
    intro n
    simpa only [pow_two, ← Pi.mul_apply] using
      (hX.stronglyAdapted n).mul (hX.stronglyAdapted n)
  have hsqInt : ∀ n, Integrable (fun z => (X n z) ^ 2) P := fun n => (hX2 n).integrable_sq
  have hM : Martingale (martingalePart (fun n z => (X n z) ^ 2) N P) N P :=
    martingale_martingalePart hsqAdapted hsqInt
  have htarget : StronglyAdapted N (fun n z =>
      (X n z) ^ 2 - gridPredictableQuadraticVariation P N X n z) :=
    hsqAdapted.sub stronglyAdapted_gridPredictableQuadraticVariation_compensated
  apply hM.congr htarget
  intro n
  filter_upwards [gridVariation_eq_predictablePart hX hX2 n] with z hz
  simp only [martingalePart, Pi.sub_apply]
  rw [hz]

end

end SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableCandidate
