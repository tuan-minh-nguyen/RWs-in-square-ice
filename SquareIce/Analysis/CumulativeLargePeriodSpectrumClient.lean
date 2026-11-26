import SquareIce.Analysis.CumulativeLargePeriodZeroAtom
import SquareIce.Analysis.CumulativeSpectralGradient
import SquareIce.TorusLimit.BalancedPlaneE1

/-!
# Concrete compatible-model large-period and masked-gradient client

Level one and period four meet the exact large-period hypothesis `2 * 2^1 = 4`.
The same physical observable is used in the zero-atom formula, gradient bound,
and corrected spectral sandwich.  Nonzeroness is retained as an explicit
nondegeneracy premise; no fixed-period atom is claimed to vanish.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open Classical

namespace SquareIce.Analysis.CumulativeLargePeriodSpectrumClient

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativeLargePeriodZeroAtom
open SquareIce.Analysis.CumulativeSpectralGradient
open SquareIce.TorusLimit E1

noncomputable section

/-- The first genuinely nonzero cutoff, on one supplied balanced-plane/E5/E3
compatible physical model with an exact four-period for its augmented action. -/
theorem balancedPlane_levelOne_periodFour_zeroAtom_gradient_and_sandwich
    (P : BalancedPlaneLimit)
    (A : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model A)
    (S : E3PhysicalComponentSignInput P.model)
    (P4 : AugmentedCutoffSpectral.TranslationPeriod P.model 4)
    (hV : cumulativeObservable P.model
      (actualOddFiniteField P.model A hradius) 1 ≠ 0) :
    let hfinite := actualOddFiniteField P.model A hradius
    let V := cumulativeObservable P.model hfinite 1
    16 * cumulativeZeroAtom P.model hfinite 4 1 = ‖V‖ ^ 2 ∧
    0 < cumulativeZeroAtom P.model hfinite 4 1 ∧
    spectralGradientMass (n := 4) P.model V ≤ 2 ∧
    0 ≤ 4 * (‖V‖ ^ 2 - cumulativeZeroAtom P.model hfinite 4 1) -
      spectralEnergy (n := 4) P.model V ∧
    4 * (‖V‖ ^ 2 - cumulativeZeroAtom P.model hfinite 4 1) -
      spectralEnergy (n := 4) P.model V ≤ 1 := by
  let hfinite := actualOddFiniteField P.model A hradius
  let V := cumulativeObservable P.model hfinite 1
  have hzero := cumulativeZeroAtom_of_two_mul_cutoff_le_period
    S hfinite P4 1 (by norm_num)
  have hnormzero : (4 : ℝ) ^ 2 * cumulativeZeroAtom P.model hfinite 4 1 = ‖V‖ ^ 2 :=
    hzero
  have hnormpos : 0 < ‖V‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hV)
  have hpos : 0 < cumulativeZeroAtom P.model hfinite 4 1 := by
    norm_num at hnormzero
    nlinarith
  have hg := cumulative_spectralGradientMass_le_two P4 hfinite 1
  have hs := cumulative_corrected_spectral_sandwich P4 hfinite 1
  norm_num at hnormzero
  exact ⟨hnormzero, hpos, hg, hs.1, hs.2⟩

end

end SquareIce.Analysis.CumulativeLargePeriodSpectrumClient
