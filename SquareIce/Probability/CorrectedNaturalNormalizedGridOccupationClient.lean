/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalNormalizedGridOccupation

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# A non-dyadic normalized occupation/grid client

At scale two and grid origin/step `1/5, 1/3`, the inverse-square factor is
`1/4` and the first grid step ends at `8/15`.  The complete conditional
occupation and current/unfinished correction remains in the displayed value.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupationClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupation

/-- First non-dyadic normalized grid evaluation: the scale is exactly `1/4`,
and no term of the conditional occupation/current/residue block is discarded. -/
theorem normalizedContinuousWindowGridCovariation_one_two_fifth_oneThird_client
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration i F ω start s] A) :
    normalizedContinuousWindowGridCovariation 2 i i F ω start (1 / 5) (1 / 3) 1 =ᵐ[
      independentQuenchedLaw ω start] fun z =>
      normalizedContinuousWindowGridCovariation 2 i i F ω start (1 / 5) (1 / 3) 0 z +
        (1 / 4 : ℝ) • (((
          (independentQuenchedLaw ω start)[
            fixedTimePhysicalBracketOccupation i F ω start (8 / 15) |
            jointCorrectedNaturalFiltration F ω start (1 / 5)] z -
          fixedTimePhysicalBracketOccupation i F ω start (1 / 5) z +
          (independentQuenchedLaw ω start)[
            physicalCurrentResidueCorrection i F ω start (8 / 15) |
            jointCorrectedNaturalFiltration F ω start (1 / 5)] z -
          (independentQuenchedLaw ω start)[
            physicalCurrentResidueCorrection i F ω start (1 / 5) |
            jointCorrectedNaturalFiltration F ω start (1 / 5)] z) : ℝ) : ℂ) := by
  have h := normalizedContinuousWindowGridCovariation_add_one_eq_physicalOccupation_currentResidue
    2 R hnull (1 / 5) (1 / 3) 0
  norm_num [correctedGridTime] at h ⊢
  exact h

end

end SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupationClient
