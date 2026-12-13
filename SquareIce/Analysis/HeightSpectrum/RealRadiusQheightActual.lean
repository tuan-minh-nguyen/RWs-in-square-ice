import SquareIce.Analysis.HeightSpectrum.RealPlanarTransverseScale
import SquareIce.Analysis.HeightSpectrum.CoherentCumulativeParseval

set_option autoImplicit false

/-! # Real planar radius and height under the square-ice circuit estimates -/

open scoped ENNReal
open MeasureTheory

namespace SquareIce.Analysis.RealRadiusQheightActual

open SquareIce.Components SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.FullPlaneWalk.QuenchedJ1
open RealRadiusQheight RealRadiusCutoffSpectral RealPlanarTransverseScale O2FiniteSpectralDensity
open CoherentCumulativeParseval

private def eastFacePath : ∀ n : ℕ, ComponentFacePath 0 ((n : ℤ), 0)
  | 0 => .refl 0
  | n + 1 => .tail (eastFacePath n) (Or.inl (by simp [Nat.cast_succ]))

/-- With the actual circuit estimates and coherent component signs, we compare
the spectrum at each real planar radius with the manuscript height moment. -/
theorem exists_qheight_planarRadius_of_ae_crossing (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : O1AECount.AEInterface D E) (S : CoherentE3Input D)
    {β : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 4 ≤ r →
      ∃ ν : Measure Torus, IsFiniteMeasure ν ∧ ν {0} = 0 ∧
        HasCovariance D (planarCumulativeObservable D r) ν ∧
        |planarCumulativeEnergy D r - manuscriptHeightEnergy D.π r| ≤ C := by
  obtain ⟨K, hK, hband⟩ :=
    O2CoherentBandMoments.coherent_exists_uniform_originalEvenMoment_allLevels_bound_ae
      D E hradius hcross S 1
  obtain ⟨A, hA, hbase⟩ :=
    coherent_exists_uniform_nonperiodic_qhcomp_east_nat D E hradius hcross S hβ hfirst
  obtain ⟨C, hC, hcutoff⟩ := exists_qheight_planarRadius_of_dyadic
    D S (actualOddFiniteField D E hradius) hK
    (fun n x => by simpa only [mul_one] using (hband n x).2) hA
    (fun n hn => by
      obtain ⟨ν, hν, hcov, _, hvar⟩ := hbase n hn (eastFacePath n)
      exact ⟨ν, hν, hcov, hvar⟩)
  refine ⟨C, hC, ?_⟩
  intro r hr
  obtain ⟨ν, hν, hzero, hcov, hvar⟩ := hcutoff r hr
  let _ : IsFiniteMeasure ν := hν
  change HasCovariance D (planarCumulativeObservable D r) ν at hcov
  refine ⟨ν, hν, hzero, hcov, ?_⟩
  rw [planarCumulativeEnergy, transverseEnergy_eq_integral D _ ν hcov]
  exact hvar

end SquareIce.Analysis.RealRadiusQheightActual
