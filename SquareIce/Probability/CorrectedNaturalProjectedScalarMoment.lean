/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/

import SquareIce.Probability.CorrectedNaturalCompletedRegularProjectedBridge
import SquareIce.Probability.PhysicalCorrectedTerminalRealMoment

open Filter Function MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalProjectedScalarMoment

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel InfiniteVolume.StationaryCellTrial
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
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
open SquareIce.FullPlaneWalk.CorrectedNaturalTiledRealCovariation
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
open SquareIce.FullPlaneWalk.PhysicalNormalizedDiagonalBracket
open SquareIce.FullPlaneWalk.PhysicalCorrectedTerminalRealMoment

set_option autoImplicit false

/-- The completed mean of the projected diagonal real covariation is the
literal normalized real terminal second moment.  The proof takes the mean of
the completed compensated-product martingale; it does not assert a pathwise
bracket limit or require prefix reconstruction. -/
theorem integral_normalizedProjectedRealCovariation_self_completed
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (t : ℝ≥0)
    (hreal : ∀ (s : ℝ≥0) (z : QuenchedSpace) (k : Axis),
      (realizedCorrectedVectorProcess F ω start s z k).im = 0) :
    (∫ z, normalizedProjectedRealCovariation a i i F ω start t z
      ∂completedIndependentQuenchedLaw ω start) =
      normalizedCorrectedRealSecondMoment a i F ω start t := by
  let Pc := completedIndependentQuenchedLaw ω start
  let N := completedJointCorrectedNaturalFiltration F ω start
  let M : ℝ≥0 → QuenchedSpace → ℝ := fun s z =>
    (a⁻¹ * (realizedCorrectedVectorProcess F ω start s z i).re) *
      (a⁻¹ * (realizedCorrectedVectorProcess F ω start s z i).re) -
    normalizedProjectedRealCovariation a i i F ω start s z
  have hM : Martingale M N Pc :=
    martingale_normalizedProjectedRealCovariation_completed F ω start a i i hreal
  have hM0 : M 0 = fun _ => 0 := by
    funext z
    simp [M, realizedCorrectedVectorProcess, continuousCorrectedProcess_zero]
  have hmean := hM.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ t) (MeasurableSet.univ)
  have hMt : (∫ z, M t z ∂Pc) = 0 := by
    have hmean' : (∫ z, M t z ∂Pc) = ∫ z, M (⊥ : ℝ≥0) z ∂Pc := by
      simpa only [Measure.restrict_univ] using hmean.symm
    rw [hmean']
    have hMbot : M (⊥ : ℝ≥0) = fun _ => 0 := by
      simpa only [bot_eq_zero] using hM0
    rw [hMbot]
    exact integral_zero _ _
  have hC : Integrable (normalizedProjectedRealCovariation a i i F ω start t) Pc :=
    integrable_normalizedProjectedRealCovariation_completed a i i F ω start t
  have hprod : Integrable (fun z =>
      (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z i).re) *
        (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z i).re)) Pc := by
    have hadd := (hM.integrable t).add hC
    apply hadd.congr
    filter_upwards with z
    change M t z + normalizedProjectedRealCovariation a i i F ω start t z = _
    dsimp only [M]
    ring
  have hsplit : (∫ z, M t z ∂Pc) =
      (∫ z, (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z i).re) *
        (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z i).re) ∂Pc) -
        ∫ z, normalizedProjectedRealCovariation a i i F ω start t z ∂Pc := by
    exact integral_sub hprod hC
  have heq : (∫ z, normalizedProjectedRealCovariation a i i F ω start t z ∂Pc) =
      ∫ z, (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z i).re) *
        (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z i).re) ∂Pc := by
    rw [hsplit] at hMt
    linarith
  rw [heq]
  have hprod0 : Integrable (fun z =>
      (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z i).re) *
        (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z i).re))
      (independentQuenchedLaw ω start) := by
    have hre := (memLp_realizedContinuousCorrectedProcess_two i F ω start t).re.const_mul a⁻¹
    exact hre.integrable_mul hre
  dsimp only [Pc]
  unfold completedIndependentQuenchedLaw
  rw [integral_completedMeasure _ _ hprod0]
  have hpoint (z : QuenchedSpace) :
      (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z i).re) *
        (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z i).re) =
      (a ^ 2)⁻¹ * ((realizedCorrectedVectorProcess F ω start t z i).re ^ 2) := by
    rw [← inv_pow]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul]
  rfl

/-- For a genuinely real-valued bounded observable, the same mean is the
complex normalized corrected second moment. -/
theorem integral_normalizedProjectedRealCovariation_self_completed_of_realValued
    (a : ℝ) (i : Axis) {F : BoundedObservable} (hF : RealValuedObservable F)
    (ω : Environment) (start : Lattice) (t : ℝ≥0) :
    (∫ z, normalizedProjectedRealCovariation a i i F ω start t z
      ∂completedIndependentQuenchedLaw ω start) =
      normalizedCorrectedSecondMoment a i F ω start t := by
  have hreal : ∀ (s : ℝ≥0) (z : QuenchedSpace) (k : Axis),
      (realizedCorrectedVectorProcess F ω start s z k).im = 0 := by
    intro s z k
    exact im_continuousCorrectedProcess_of_realValued hF (realizedJumpClock z.1)
      k ω start z.2 (s : ℝ)
  rw [integral_normalizedProjectedRealCovariation_self_completed
    a i F ω start t hreal]
  exact normalizedCorrectedRealSecondMoment_eq_complex_of_realValued hF a i ω start t

/-- The projected scalar bracket mean retains the exact physical occupation,
current and unfinished-residue decomposition.  Nothing is set to zero in this
identity; those estimates are used only in the subsequent convergence theorem. -/
theorem integral_normalizedProjectedRealCovariation_self_completed_eq_physical_budget
    (a : ℝ) (i : Axis) {F : BoundedObservable} (hF : RealValuedObservable F)
    (ω : Environment) (start : Lattice) {t : ℝ≥0} (ht : 0 < t) :
    (∫ z, normalizedProjectedRealCovariation a i i F ω start t z
      ∂completedIndependentQuenchedLaw ω start) =
      normalizedPhysicalBudget a i F ω start t + normalizedUnfinishedResidue a i F ω start t := by
  rw [integral_normalizedProjectedRealCovariation_self_completed_of_realValued
    a i hF ω start t]
  exact normalizedCorrectedSecondMoment_eq_budget_add_residue a i F ω start ht

/-- An interval-sum occupation limit gives the corresponding normalized mean
limit for the projected scalar bracket.  The inverse-square degeneration and
positive-time hypotheses are the ones used to kill the physical current and
unfinished terms.  This is a mean limit, not the almost-sure `h0` premise. -/
theorem tendsto_integral_normalizedProjectedRealCovariation_self_completed_of_occupation
    {ι : Type*} {l : Filter ι} (a : ι → ℝ) (s : ι → ℝ≥0) (L : ℝ)
    (ha : Tendsto (fun n => (a n ^ 2)⁻¹) l (𝓝 0))
    (hs : ∀ᶠ n in l, 0 < s n) {F : BoundedObservable}
    (hF : RealValuedObservable F) (i : Axis) (ω : Environment) (start : Lattice)
    (hocc : Tendsto (fun n => normalizedFixedTimePhysicalOccupation
      (a n) i F ω start (s n)) l (𝓝 L)) :
    Tendsto (fun n => ∫ z, normalizedProjectedRealCovariation
      (a n) i i F ω start (s n) z ∂completedIndependentQuenchedLaw ω start)
      l (𝓝 L) := by
  have hreal : ∀ (u : ℝ≥0) (z : QuenchedSpace) (k : Axis),
      (realizedCorrectedVectorProcess F ω start u z k).im = 0 := by
    intro u z k
    exact im_continuousCorrectedProcess_of_realValued hF (realizedJumpClock z.1)
      k ω start z.2 (u : ℝ)
  have hlim := tendsto_normalizedCorrectedRealSecondMoment_of_occupation
    a s L ha hs hF i ω start hocc
  apply hlim.congr'
  filter_upwards with n
  exact (integral_normalizedProjectedRealCovariation_self_completed
    (a n) i F ω start (s n) hreal).symm

/-- Fixed-cutoff tiled-cell specialization.  The observable is the literal
offset-marginal tiled trial, whose corrected coordinates are known to be real.
No changing-cell or almost-sure projected limit is asserted. -/
theorem tendsto_integral_tiledTrialNormalizedProjectedRealCovariation_self_completed_of_occupation
    {ι : Type*} {l : Filter ι} (a : ι → ℝ) (s : ι → ℝ≥0) (L : ℝ)
    (ha : Tendsto (fun n => (a n ^ 2)⁻¹) l (𝓝 0))
    (hs : ∀ᶠ n in l, 0 < s n)
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P : FiniteCell.Datum2)
    (i : Axis) (ω : Environment) (start : Lattice)
    (hocc : Tendsto (fun n => normalizedFixedTimePhysicalOccupation
      (a n) i (tiledTrialObservable D G U ν hν P) ω start (s n)) l (𝓝 L)) :
    Tendsto (fun n => ∫ z, normalizedProjectedRealCovariation
      (a n) i i (tiledTrialObservable D G U ν hν P) ω start (s n) z
      ∂completedIndependentQuenchedLaw ω start) l (𝓝 L) := by
  exact tendsto_integral_normalizedProjectedRealCovariation_self_completed_of_occupation
    a s L ha hs (realValuedObservable_tiledTrialObservable D G U ν hν P)
    i ω start hocc

end
end SquareIce.FullPlaneWalk.CorrectedNaturalProjectedScalarMoment
