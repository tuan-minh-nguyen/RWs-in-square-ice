import SquareIce.Analysis.CumulativeUniformQhcomp
import SquareIce.Analysis.CumulativePhaseCorrectedMassClient
import SquareIce.TorusLimit.BalancedPlaneE1

/-!
# Nonconstant numerical client of the retained-atom comparison

At level one, radius two and period four, the large-period inequality is an
exact equality of natural numbers.  A nonzero cumulative observable therefore
has a strictly positive period-four zero atom.  The displayed comparison keeps
that atom as `‖V‖² / 4`; it does not replace it by zero.
-/

open scoped BigOperators ENNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Classical
open ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.Analysis.CumulativeUniformQhcompClient

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativePhaseCorrectedMass
open SquareIce.Analysis.CumulativePhaseCorrectedMassClient
open SquareIce.Analysis.CumulativeLargePeriodZeroAtom
open SquareIce.Analysis.CumulativeUniformQhcomp
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.TorusLimit E1

noncomputable section

/-- Level one, period four and the literal radius-two manuscript energy.  The
same nonconstant observable witnesses both the positive atom and its error. -/
theorem balancedPlane_levelOne_periodFour_uniform_error
    (P : BalancedPlaneLimit)
    (A : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model A)
    (S : E3PhysicalComponentSignInput P.model) (hβ : 10 < A.beta)
    (P4 : AugmentedCutoffSpectral.TranslationPeriod P.model 4)
    (hV : cumulativeObservable P.model
      (actualOddFiniteField P.model A hradius) 1 ≠ 0) :
    let hfinite := actualOddFiniteField P.model A hradius
    let V := cumulativeObservable P.model hfinite 1
    0 < cumulativeZeroAtom P.model hfinite 4 1 ∧
    |spectralEnergy (n := 4) P.model V -
      manuscriptHeightEnergy (P.model.π : Measure Environment) 2| ≤
        1 + 2 * crossingArmPhaseTailBound A.beta 1 + ‖V‖ ^ 2 / 4 := by
  let hfinite := actualOddFiniteField P.model A hradius
  let V := cumulativeObservable P.model hfinite 1
  have hp : ComponentFacePath 0 ((⌊(2 : ℝ)⌋, 0) : Lattice) := by
    norm_num
    exact twoEastPath
  have hsep : (2 : ℝ) ^ (1 : ℕ) ≤
      lInfinityDist ((⌊(2 : ℝ)⌋, 0) : Lattice) 0 := by
    norm_num [lInfinityDist]
  have hmain := cumulativeSpectralEnergy_manuscriptHeightEnergy_abs_le_uniform
    P.model A hradius S hβ P4 1 2 hp hsep (by norm_num)
  have hzero := cumulativeZeroAtom_of_two_mul_cutoff_le_period
    S hfinite P4 1 (by norm_num)
  have hnormpos : 0 < ‖V‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hV)
  have hpos : 0 < cumulativeZeroAtom P.model hfinite 4 1 := by
    change (4 : ℝ) ^ 2 * cumulativeZeroAtom P.model hfinite 4 1 = ‖V‖ ^ 2 at hzero
    nlinarith
  norm_num at hmain ⊢
  refine ⟨hpos, ?_⟩
  convert hmain using 1
  ring

end

end SquareIce.Analysis.CumulativeUniformQhcompClient
