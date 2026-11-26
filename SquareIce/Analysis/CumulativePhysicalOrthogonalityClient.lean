import SquareIce.Analysis.CumulativePhysicalOrthogonality

/-!
# Client for cumulative physical-component orthogonality

This client crosses the pre-existing level-one spectral additivity equivalence
and retains an arbitrary finite cumulative zero atom. It introduces no model
instances or assumptions beyond native E3, component finiteness, and a supplied
periodic translation resolution.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open Classical

namespace SquareIce.Analysis.CumulativePhysicalOrthogonalityClient

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.PeriodicPhysicalSpectral
open SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativePhysicalOrthogonality

noncomputable section

/-- The old level-one spectral equivalence is now closed using the new modal
orthogonality, not using the new standalone spectral-sum theorem. -/
theorem levelOne_cumulativeSpectralWeight_gate_of_e3
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period] (P : AugmentedCutoffSpectral.TranslationPeriod D period)
    (q : Freq period) :
    cumulativeSpectralWeight D hfinite q 1 =
        spectralWeight D q (dyadicObservable D hfinite 0) +
          spectralWeight D q (dyadicObservable D hfinite 1) := by
  apply (levelOne_cumulativeSpectralWeight_additivity_iff D hfinite q).2
  change re ⟪modeOperator D q (dyadicObservable D hfinite 0),
    modeOperator D q (dyadicObservable D hfinite 1)⟫_ℂ = 0
  rw [inner_mode_dyadic_eq_zero_of_ne S hfinite P q (by decide : (0 : ℕ) ≠ 1)]
  rfl

/-- The zero-frequency atom, retained in the spectral formulas, is additive at
every cumulative level under exactly the same E3 and finiteness inputs. -/
theorem cumulativeZeroAtom_eq_sum_of_e3
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (period N : ℕ) [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period) :
    cumulativeZeroAtom D hfinite period N =
      ∑ n ∈ Finset.range (N + 1), zeroAtom D period (dyadicObservable D hfinite n) := by
  simpa only [cumulativeZeroAtom, zeroAtom, cumulativeSpectralWeight] using
    cumulativeSpectralWeight_eq_sum S hfinite P (0 : Freq period) N

end

end SquareIce.Analysis.CumulativePhysicalOrthogonalityClient
