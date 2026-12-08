import SquareIce.Analysis.RealRadiusQheightActual

open scoped ENNReal
open MeasureTheory
open SquareIce SquareIce.Components SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.Analysis.RealRadiusCutoffSpectral SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.RealPlanarTransverseScale SquareIce.Analysis.RealRadiusQheightActual

/-- We compare the actual planar cutoff at radius `15/2` with the manuscript
height moment at the face `(7,0)`. -/
theorem exists_squareIce_planar_height_comparison (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : O1AECount.AEInterface D E) (S : CoherentE3Input D)
    {β : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν : Measure Torus, IsFiniteMeasure ν ∧ ν {0} = 0 ∧
      HasCovariance D (planarCumulativeObservable D (15 / 2)) ν ∧
      |planarCumulativeEnergy D (15 / 2) - manuscriptHeightEnergy D.π (15 / 2)| ≤ C := by
  obtain ⟨C, hC, h⟩ :=
    exists_qheight_planarRadius_of_ae_crossing D E hradius hcross S hβ hfirst
  exact ⟨C, hC, h (15 / 2) (by norm_num)⟩

#print axioms SquareIce.Analysis.RealRadiusQheightActual.exists_qheight_planarRadius_of_ae_crossing
#print axioms exists_squareIce_planar_height_comparison
