import SquareIce.Analysis.CumulativePhaseCorrectedMass

/-!
# Nonconstant client of the phase-corrected cumulative comparison

The radius is the non-dyadic-cutoff real value `2`, evaluated at the literal
`floor 2 • e₁ = (2,0)`.  A two-edge face path and the level-zero separation are
constructed explicitly.  The physical model, E3 sign law, radius interface,
crossing-arm parameter and finite translation period remain genuine premises.
-/

open scoped BigOperators ENNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.Analysis.CumulativePhaseCorrectedMassClient

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNormalizedQhtail
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.CumulativePhaseCorrectedMass
open SquareIce.FullPlaneWalk.QuenchedJ1
open InfiniteVolume.PhaseAugmented

noncomputable section

/-- The literal two-edge path from the origin to `floor 2 • e₁`. -/
def twoEastPath : ComponentFacePath (0 : Lattice) ((2 : ℤ), 0) :=
  .tail (.tail (.refl 0)
    (by norm_num [Adjacent] : Adjacent (0 : Lattice) (1, 0)))
    (by norm_num [Adjacent] : Adjacent ((1 : ℤ), 0) (2, 0))

/-- Actual crossing-arm comparison at `r = 2`, native level zero. -/
theorem crossingArm_comparison_at_two
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (S : E3PhysicalComponentSignInput D) (hβ : 10 < E.beta)
    {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period)
    {K : ℝ}
    (hgradient : spectralGradientMass (n := period) D
      (cumulativeObservable D (actualOddFiniteField D E hradius) 0) ≤ 2 * K) :
    |spectralEnergy (n := period) D
        (cumulativeObservable D (actualOddFiniteField D E hradius) 0) -
      manuscriptHeightEnergy (D.π : Measure Environment) 2| ≤
        K + 2 * phaseTailEnergy D (actualOddFiniteField D E hradius)
          0 ((2 : ℤ), 0) +
        4 * cumulativeZeroAtom D (actualOddFiniteField D E hradius) period 0 := by
  have hp : ComponentFacePath 0 ((⌊(2 : ℝ)⌋, 0) : Lattice) := by
    norm_num
    exact twoEastPath
  have hsep : (2 : ℝ) ^ (0 : ℕ) ≤
      lInfinityDist ((⌊(2 : ℝ)⌋, 0) : Lattice) 0 := by
    norm_num [lInfinityDist]
  have h := cumulativeSpectralEnergy_manuscriptHeightEnergy_abs_le_of_crossingArmTails
    D E hradius S hβ P 0 2 hp hsep hgradient
  norm_num at h ⊢
  exact h

end
end SquareIce.Analysis.CumulativePhaseCorrectedMassClient
