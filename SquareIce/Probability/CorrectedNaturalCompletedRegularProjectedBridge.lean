/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.CorrectedNaturalCompletedRegularCovariation
import SquareIce.Probability.CorrectedNaturalCompletedProjectedBracket

/-!
# Regular projected-to-literal bracket bridge on the completed law

A fixed-time AE equality of two varying real random variables makes every
positive-distance bad event null.  In particular it proves the varying-pair
`TendstoDistInMeasure` premise used by metric Slutsky transport; no limit or
integrability argument is needed.

Applied to the completed regular covariation package, this discharges exactly
the literal/projected defect premise of the projected bracket bridge.  The
three projected scalar limits remain premises.  Under the original one-axis
all-time prefix reconstruction, the fixed-time projection identifications are
also supplied by the regular covariation package.  No all-time path equality,
projected limit, `R` construction, `qbrsum` or QIP conclusion is asserted.
-/

open Filter Function MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace MeasureTheory

/-- Pointwise-AE equality at every index gives convergence in measure of two
varying functions, with the same varying index filter.  Indeed, for every
positive threshold and every index, the bad-distance event is AE-empty. -/
theorem tendstoDistInMeasure_of_forall_ae_eq
    {ι E Ω : Type*} [PseudoMetricSpace E]
    {_ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ι → Ω → E} {l : Filter ι}
    (hXY : ∀ i, X i =ᵐ[μ] Y i) :
    TendstoDistInMeasure μ X Y l := by
  intro ε hε
  have hbad (i : ι) :
      {z | ε ≤ dist (X i z) (Y i z)} =ᵐ[μ] (∅ : Set Ω) := by
    filter_upwards [hXY i] with z hz
    change (ε ≤ dist (X i z) (Y i z)) = False
    apply eq_false
    rw [hz, dist_self]
    exact not_le_of_gt hε
  have hzero : (fun i => μ.real {z | ε ≤ dist (X i z) (Y i z)}) =
      fun _ : ι => 0 := by
    funext i
    exact (measureReal_congr (hbad i)).trans measureReal_empty
  rw [hzero]
  exact tendsto_const_nhds

end MeasureTheory

namespace SquareIce.FullPlaneWalk.CorrectedNaturalCompletedRegularProjectedBridge

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationRegularity
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalRealCovariation
open SquareIce.FullPlaneWalk.CorrectedNaturalNullCompletedCovariation
open SquareIce.FullPlaneWalk.CorrectedNaturalCompletedRegularCovariation
open SquareIce.FullPlaneWalk.CorrectedNaturalCompletedProjectedBracket
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

set_option autoImplicit false

/-- Fixed-time projected/literal occupation identifications imply the exact
varying-pair defect needed by the completed projected bracket theorem.  The
conclusion holds at every deterministic time, without using a time limit. -/
theorem tendstoDistInMeasure_normalizedRealCovariation_projected_completed_of_projection
    (a : ℕ → ℝ) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hproj : ∀ (i j : Axis) (t : ℝ≥0),
      jointNaturalHermitianOccupationProjection i j F ω start t =ᵐ[
        completedIndependentQuenchedLaw ω start]
        fixedTimeHermitianOccupation i j F ω start t)
    (i j : Axis) (t : ℝ≥0) :
    TendstoDistInMeasure (completedIndependentQuenchedLaw ω start)
      (fun n z => normalizedRealCovariation (a n) i j F ω start t z)
      (fun n z => normalizedProjectedRealCovariation (a n) i j F ω start t z)
      atTop := by
  apply MeasureTheory.tendstoDistInMeasure_of_forall_ae_eq
  intro n
  exact normalizedRealCovariation_ae_eq_normalizedProjectedRealCovariation_completed
    (a n) i j F ω start hproj t

/-- Original one-axis all-time prefix reconstruction supplies the completed
varying-pair literal/projected defect at every ordered pair and fixed time. -/
theorem tendstoDistInMeasure_normalizedRealCovariation_projected_completed_of_reconstruction
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction r F ω start s)
    (a : ℕ → ℝ) (i j : Axis) (t : ℝ≥0) :
    TendstoDistInMeasure (completedIndependentQuenchedLaw ω start)
      (fun n z => normalizedRealCovariation (a n) i j F ω start t z)
      (fun n z => normalizedProjectedRealCovariation (a n) i j F ω start t z)
      atTop := by
  apply tendstoDistInMeasure_normalizedRealCovariation_projected_completed_of_projection
  intro k l s
  exact jointNaturalHermitianOccupationProjection_eq_fixedTime_completed_of_reconstruction
    R k l s

/-- With fixed-time projection identifications, the three projected scalar
limits imply the original literal corrected bracket convergence predicate.
The former probabilistic defect premise is proved; all three limits remain. -/
theorem correctedBracketConvergence_of_completed_projected_axis_and_diagonalSum_of_projection
    (a : ℕ → ℝ) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (h0 : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂completedIndependentQuenchedLaw ω start,
      Tendsto (fun n => normalizedProjectedRealCovariation (a n) 0 0 F ω start t z)
        atTop (𝓝 (t : ℝ)))
    (h1 : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂completedIndependentQuenchedLaw ω start,
      Tendsto (fun n => normalizedProjectedRealCovariation (a n) 1 1 F ω start t z)
        atTop (𝓝 (t : ℝ)))
    (hplus : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂completedIndependentQuenchedLaw ω start,
      Tendsto (fun n => normalizedProjectedRealDiagonalSumCovariation (a n) F ω start t z)
        atTop (𝓝 (2 * (t : ℝ))))
    (hproj : ∀ (i j : Axis) (t : ℝ≥0),
      jointNaturalHermitianOccupationProjection i j F ω start t =ᵐ[
        completedIndependentQuenchedLaw ω start]
        fixedTimeHermitianOccupation i j F ω start t) :
    CorrectedBracketConvergence
      (fun n i j t z => normalizedRealCovariation (a n) i j F ω start t z)
      (independentQuenchedLaw ω start) := by
  apply correctedBracketConvergence_of_completed_projected_axis_and_diagonalSum_of_defect
    a F ω start h0 h1 hplus
  intro i j t _ht
  exact tendstoDistInMeasure_normalizedRealCovariation_projected_completed_of_projection
    a F ω start hproj i j t

/-- Under the original one-axis all-time reconstruction, only the three
projected scalar limits are needed for the existing conditional bracket
bridge.  This neither constructs reconstruction nor proves those limits. -/
theorem correctedBracketConvergence_of_completed_projected_axis_and_diagonalSum_of_reconstruction
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction r F ω start s)
    (a : ℕ → ℝ)
    (h0 : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂completedIndependentQuenchedLaw ω start,
      Tendsto (fun n => normalizedProjectedRealCovariation (a n) 0 0 F ω start t z)
        atTop (𝓝 (t : ℝ)))
    (h1 : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂completedIndependentQuenchedLaw ω start,
      Tendsto (fun n => normalizedProjectedRealCovariation (a n) 1 1 F ω start t z)
        atTop (𝓝 (t : ℝ)))
    (hplus : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂completedIndependentQuenchedLaw ω start,
      Tendsto (fun n => normalizedProjectedRealDiagonalSumCovariation (a n) F ω start t z)
        atTop (𝓝 (2 * (t : ℝ)))) :
    CorrectedBracketConvergence
      (fun n i j t z => normalizedRealCovariation (a n) i j F ω start t z)
      (independentQuenchedLaw ω start) := by
  apply correctedBracketConvergence_of_completed_projected_axis_and_diagonalSum_of_projection
    a F ω start h0 h1 hplus
  intro i j t
  exact jointNaturalHermitianOccupationProjection_eq_fixedTime_completed_of_reconstruction
    R i j t

end

end SquareIce.FullPlaneWalk.CorrectedNaturalCompletedRegularProjectedBridge
