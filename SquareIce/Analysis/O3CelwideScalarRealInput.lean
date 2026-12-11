import SquareIce.Analysis.O3CelwideScalarTrialClient
import SquareIce.Analysis.O3CelwideRealObservables
import SquareIce.Analysis.O2CelwideVariance

/-!
# Real input identification for the scalar-wide comparison resolvents

The native component fields are real random variables embedded in complex
`Lp`. This module proves that the same real representative survives the
actual augmented translations, finite regularization, and the real massive
Green kernel. Thus `spatialReal` is not an arbitrary real projection of an
otherwise complex corrector: after complexification it is the original
resolvent, almost everywhere.

Only the real-input identification is proved here. No cutoff second
difference, stationary-energy comparison, or `celref` estimate is asserted.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Filter

namespace SquareIce.Analysis.O3CelwideScalarRealInput

open SquareIce SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.TorusLimit
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2StationaryComparison
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.Analysis.O3CelwideScalarTrial
open SquareIce.Analysis.O3CelwideScalarTrialClient
open SquareIce.Analysis.O2ActualComparisonAssembly
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2CelwideVariance
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.O2ExplicitAveraging
open SquareIce.Analysis.O2NativeCelwideRegularizationBudget
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.MassiveHeat

noncomputable section

/-- A native normalized dyadic band is the complexification of its actual
real normalized phase value at the origin. -/
theorem aeReal_dyadicObservable (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) : AeReal D (dyadicObservable D hfinite n) := by
  have hrep := translateLp_fieldObservable D (dyadicNormalizedPhaseField D hfinite n) 0
  have hreal : (dyadicObservable D hfinite n : Ω → ℂ) =ᵐ[law D]
      fun a => ((dyadicNormalizedPhaseField D hfinite n).toFun a.2 a.1 0 : ℂ) := by
    simpa only [dyadicObservable, translateLp_zero] using hrep
  filter_upwards [hreal] with a ha
  rw [ha]
  simp

/-- Finite averaging with real weights preserves the real native
representative. Nonnegativity and normalization are moment hypotheses, not
requirements for this algebraic identification. -/
theorem aeReal_averageObservable {D : StationaryModel} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Lp ℂ p (law D)} (hu : AeReal D u)
    (s : Finset Lattice) (η : Lattice → ℝ) :
    AeReal D (∑ a ∈ s, (η a : ℂ) • translateLp D p (-a) u) := by
  apply aeReal_sum
  intro a _ha
  exact (hu.translate (-a)).smul_real (η a)

/-- The actual L2 finite weighted average is real. -/
theorem aeReal_averageObservable_two (D : StationaryModel)
    (s : Finset Lattice) (η : Lattice → ℝ) (u : phaseH D)
    (hu : AeReal D u) : AeReal D (averageObservable D s η u) := by
  exact aeReal_averageObservable hu s η

/-- A regularized native band is real with the same band and averaging data. -/
theorem aeReal_regularizedBand (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ) (n : ℕ) :
    AeReal D (regularizedBand D hfinite s η n) := by
  exact aeReal_averageObservable_two D (s n) (η n) _
    (aeReal_dyadicObservable D hfinite n)

/-- A finite regularized cutoff is real, without any reindexing. -/
theorem aeReal_regularizedCutoff (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ) :
    AeReal D (regularizedCutoff D hfinite I s η) := by
  unfold regularizedCutoff
  apply aeReal_sum
  intro n _hn
  exact aeReal_regularizedBand D hfinite s η n

/-- The same native cutoff representative is real at every finite exponent. -/
theorem aeReal_regularizedCutoffLp (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    AeReal D (regularizedCutoffLp D hfinite I s η p) := by
  filter_upwards [coeFn_regularizedCutoffLp D hfinite I s η p,
    aeReal_regularizedCutoff D hfinite I s η] with ω h₁ h₂
  rw [h₁]
  exact h₂

/-- The corrected manuscript core is real: manuscript `psi_j` is the native
band `j+1`, while its averaging support and weights remain those of `rho_j`. -/
theorem aeReal_manuscriptCore (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m : ℕ) : AeReal D (manuscriptCore D hfinite a n m) := by
  unfold manuscriptCore
  apply aeReal_sum
  intro j _hj
  exact aeReal_averageObservable_two D (explicitSupport a j) (explicitWeights a j) _
    (aeReal_dyadicObservable D hfinite (j + 1))

end

end SquareIce.Analysis.O3CelwideScalarRealInput
