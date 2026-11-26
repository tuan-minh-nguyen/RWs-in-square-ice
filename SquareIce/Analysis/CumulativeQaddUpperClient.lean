import SquareIce.Analysis.CumulativeQaddUpper

/-!
# Numerical client of the native dyadic-interval transverse bound

The interval is `(2,8]`, hence its exact native summands are levels two and
three.  Its base-two logarithmic radius ratio is exactly two.  The displayed
upper estimate `8K` is therefore not a vacuous equal-cutoff or zero-integral
calculation.  The physical model, E3 law, component finiteness, compatible
period and original second-moment budget remain explicit inputs.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open Classical

namespace SquareIce.Analysis.CumulativeQaddUpperClient

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.CumulativeQaddUpper

noncomputable section

/-- The two actual summands retained by the signed interval `(2,8]`. -/
theorem cumulativeBand_one_three_eq_two_add_three
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) :
    cumulativeBandObservable D hfinite 1 3 =
      dyadicObservable D hfinite 2 + dyadicObservable D hfinite 3 := by
  have hs : Finset.Ico (1 + 1) (3 + 1) = ({2, 3} : Finset ℕ) := by decide
  rw [cumulativeBandObservable_eq_sum D hfinite (by omega : 1 ≤ 3), hs]
  simp

/-- The numerical logarithm is exactly two, with no approximation. -/
theorem logb_eight_div_two : Real.logb 2 ((2 : ℝ) ^ 3 / (2 : ℝ) ^ 1) = 2 := by
  rw [logb_two_pow_div_two_pow]
  norm_num

/-- Numerical `qadd` estimate on `(2,8]`, retaining the actual two-band field. -/
theorem cumulativeBand_one_three_upper
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period) {K : ℝ}
    (hbound : ∀ (n : ℕ) (x : Lattice),
      (∫ ω, AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω ^ 2 ∂D.π) ≤ K) :
    0 ≤ spectralEnergy (n := period) D (cumulativeBandObservable D hfinite 1 3) ∧
      spectralEnergy (n := period) D (cumulativeBandObservable D hfinite 1 3) ≤
        8 * K := by
  have h := cumulativeBand_qadd_log_of_originalSecondMoment_bound
    S hfinite P (by omega : 1 ≤ 3) hbound
  rw [logb_eight_div_two] at h
  convert h using 1
  ring_nf

/-- The physical-statistical form at the same nonconstant pair of levels. -/
theorem exists_cumulativeBand_one_three_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {period : ℕ} [NeZero period]
      (_P : AugmentedCutoffSpectral.TranslationPeriod D period),
      0 ≤ spectralEnergy (n := period) D
          (cumulativeBandObservable D (actualOddFiniteField D E hradius) 1 3) ∧
        spectralEnergy (n := period) D
          (cumulativeBandObservable D (actualOddFiniteField D E hradius) 1 3) ≤
            3 * C := by
  obtain ⟨C, hC, hbound⟩ := exists_cumulativeBand_qadd_log_bound
    D E hradius hcross S
  refine ⟨C, hC, ?_⟩
  intro period _ _P
  have h := hbound _P (by omega : 1 ≤ 3)
  rw [logb_eight_div_two] at h
  convert h using 1
  ring_nf

end
end SquareIce.Analysis.CumulativeQaddUpperClient
