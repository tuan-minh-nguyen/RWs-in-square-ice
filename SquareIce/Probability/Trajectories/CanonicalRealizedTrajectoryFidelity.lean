/-
Canonical exponential-clock instantiation of fixed-time fidelity.

The concrete clock and its fixed-time Poisson law are the accepted Direction 3
construction in `SquareIce.Probability.Poisson.RateTwoFixedTime`: its sample space is
`ℕ → ℝ` with `Measure.infinitePi (fun _ => expMeasure 2)`.  This module proves
the small real-time/measurability adapter and then applies the independent
`RealizedTrajectoryFidelity` comparison.  It remains a fixed-time result, not
independent increments, a good-fibre cadlag theorem, a martingale, or `qip`.
-/
import SquareIce.Probability.Poisson.RateTwoFixedTime
import SquareIce.Probability.Trajectories.RealizedTrajectoryFidelity

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk.RealizedTrajectory.Canonical

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel
open SquareIce.FixedTimePoisson

/-- Arrival sums in the canonical exponential-gap realization are globally
measurable, not merely almost-everywhere measurable. -/
lemma measurable_arrivalTime (n : ℕ) : Measurable (arrivalTime canonicalGap n) := by
  unfold arrivalTime
  apply Finset.measurable_sum
  intro i hi
  exact measurable_canonicalGap i

/-- Global measurability of the explicit `Set.ncard` arrival count. -/
lemma measurable_count (t : ℝ≥0) : Measurable (count canonicalGap t) := by
  unfold count
  apply measurable_ncard.comp
  apply MeasurableEquiv.setOfPred.measurable.comp
  apply measurable_pi_lambda
  intro n
  exact measurableSet_setOfPred.mp
    (measurableSet_le (measurable_arrivalTime (n + 1)) measurable_const)

/-- The canonical arrival count viewed on real time.  Only the nonnegative
real-time values are compared with square-ice laws below. -/
noncomputable def realCount (ω : ℕ → ℝ) (t : ℝ) : ℕ :=
  count canonicalGap (Real.toNNReal t) ω

lemma measurable_realCount (t : ℝ) : Measurable (fun ω => realCount ω t) := by
  exact measurable_count (Real.toNNReal t)

/-- The accepted concrete fixed-time Poisson theorem, with its `ℝ≥0`
parameter converted to the root's real `clockRate t ht = 2t`. -/
lemma hasLaw_realCount (t : ℝ) (ht : 0 ≤ t) :
    HasLaw (fun ω => realCount ω t) (Po(clockRate t ht)) canonicalGapMeasure := by
  have h := hasLaw_canonicalCount (Real.toNNReal t)
  have hrate : (2 : ℝ≥0) * Real.toNNReal t = clockRate t ht := by
    apply Subtype.ext
    change 2 * (Real.toNNReal t : ℝ) = 2 * t
    rw [Real.coe_toNNReal t ht]
  rw [← hrate]
  exact h

/-- Concrete fixed-time square-ice fidelity on the actual infinite product of
rate-two exponential gaps. -/
theorem quenchedDisplacementLaw_eq (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) :
    quenchedDisplacementLaw canonicalGapMeasure realCount ω start t =
      timeDisplacementLaw ω start t ht := by
  exact quenchedDisplacementLaw_eq_timeDisplacementLaw canonicalGapMeasure realCount
    ω start t ht (measurable_realCount t) (hasLaw_realCount t ht)

/-- Concrete quenched second-moment fidelity on the same realized canonical
clock; this does not assert a path-law or independent-increment statement. -/
theorem integral_sqNorm_quenched (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ z, sqNorm z ∂quenchedDisplacementLaw canonicalGapMeasure realCount ω start t) =
      fullPlaneQuenchedSecondMoment ω start t := by
  exact integral_sqNorm_quenchedDisplacementLaw canonicalGapMeasure realCount
    ω start t ht (measurable_realCount t) (hasLaw_realCount t ht)

/-- Concrete annealed second-moment fidelity on the canonical exponential
clock, with the environment sampled by `D.π` before conditional skeleton
sampling. -/
theorem integral_sqNorm_annealed (D : StationaryModel) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ z, sqNorm z ∂annealedDisplacementLaw canonicalGapMeasure realCount D start t) =
      fullPlaneAnnealedSecondMoment D start t := by
  exact integral_sqNorm_annealedDisplacementLaw canonicalGapMeasure realCount
    D start t ht (measurable_realCount t) (hasLaw_realCount t ht)

end
end SquareIce.FullPlaneWalk.RealizedTrajectory.Canonical
