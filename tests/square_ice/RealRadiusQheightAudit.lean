import SquareIce.Analysis.RealRadiusQheight

open MeasureTheory
open SquareIce SquareIce.InfiniteVolume SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.Analysis.CumulativeNonperiodicSpectral SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2SpectralTraceLimit SquareIce.Analysis.RealRadiusCutoffSpectral
open SquareIce.Analysis.RealRadiusQheight

/-- The extension to real planar cutoffs applies at radius `9/2`, with
the height second moment evaluated at the integer part of that radius. -/
theorem planar_comparison_at_nine_halves (D : StationaryModel)
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {K : ℝ} (hK : 0 < K) (hband : ∀ n x,
      (∫ ω, (ComponentNormalized.AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2 ∂D.π) ≤ K)
    {A : ℝ} (hA : 0 ≤ A)
    (hbase : ∀ n : ℕ, 4 ≤ n → ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      HasCovariance D (cumulativeObservable D hfinite (Nat.log 2 n)) ν ∧
      |(∫ t, transverseSymbol t ∂ν) - manuscriptHeightEnergy D.π (n : ℝ)| ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν : Measure Torus, IsFiniteMeasure ν ∧ ν {0} = 0 ∧
      |(∫ t, transverseSymbol t ∂ν) - manuscriptHeightEnergy D.π (9 / 2)| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_qheight_planarRadius_of_dyadic D S hfinite hK hband hA hbase
  obtain ⟨ν, hν, hzero, _hcov, hbound⟩ := h (9 / 2) (by norm_num)
  exact ⟨C, hC, ν, hν, hzero, hbound⟩

#print axioms SquareIce.Analysis.RealRadiusQheight.exists_qheight_planarRadius_of_dyadic
#print axioms planar_comparison_at_nine_halves
