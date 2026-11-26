import SquareIce.Analysis.CumulativePhysicalCovarianceRange
import SquareIce.TorusLimit.BalancedPlaneE1

/-!
# Concrete compatible-model covariance-range client

All fields below live on one supplied E1 model with its native radius-derived
finite-component interface. Physical E3 and a period-two translation law remain
explicit inputs, as does nonzeroness for the positive-atom conclusion.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open Classical

namespace SquareIce.Analysis.CumulativePhysicalCovarianceRangeClient

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativePhysicalCovarianceRange
open SquareIce.TorusLimit E1

noncomputable section

/-- Adjacent-face covariance vanishes for the first cutoff, while at period two
its zero atom is exactly one quarter of the mass and is positive for a nonzero
observable. The period-two coefficient and the adjacent unit displacement are
explicit, so this is not a vacuous restatement of the general theorem. -/
theorem balancedPlane_levelZero_adjacent_covariance_and_zeroAtom
    (P : BalancedPlaneLimit)
    (A : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model A)
    (S : E3PhysicalComponentSignInput P.model)
    (P2 : AugmentedCutoffSpectral.TranslationPeriod P.model 2)
    (hV : cumulativeObservable P.model
      (actualOddFiniteField P.model A hradius) 0 ≠ 0) :
    (⟪PhaseAugmented.translateLp P.model 2 (0 : Lattice)
        (cumulativeObservable P.model (actualOddFiniteField P.model A hradius) 0),
      PhaseAugmented.translateLp P.model 2 ((1, 0) : Lattice)
        (cumulativeObservable P.model (actualOddFiniteField P.model A hradius) 0)⟫_ℂ = 0) ∧
    4 * cumulativeZeroAtom P.model (actualOddFiniteField P.model A hradius) 2 0 =
      ‖cumulativeObservable P.model (actualOddFiniteField P.model A hradius) 0‖ ^ 2 ∧
    0 < cumulativeZeroAtom P.model
      (actualOddFiniteField P.model A hradius) 2 0 := by
  let hfinite := actualOddFiniteField P.model A hradius
  have hcov := inner_translate_cumulative_eq_zero_of_lInfinityDist
    S hfinite 0 (z := (0 : Lattice)) (w := ((1, 0) : Lattice)) (by
      norm_num [lInfinityDist])
  have hformula := cumulativeZeroAtom_levelZero S hfinite 2 P2
  have hpos := cumulativeZeroAtom_levelZero_pos_of_ne_zero S hfinite 2 P2 hV
  norm_num at hformula
  exact ⟨hcov, hformula, hpos⟩

end

end SquareIce.Analysis.CumulativePhysicalCovarianceRangeClient
