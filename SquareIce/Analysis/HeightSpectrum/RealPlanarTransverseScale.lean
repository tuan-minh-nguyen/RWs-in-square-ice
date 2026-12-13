import SquareIce.Analysis.HeightSpectrum.RealRadiusQheight

/-! # Logarithmic growth of the planar cutoff energy -/

open MeasureTheory Filter Topology

namespace SquareIce.Analysis.RealPlanarTransverseScale

open SquareIce.InfiniteVolume SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
open SquareIce.FullPlaneWalk.QuenchedJ1
open RealRadiusCutoffSpectral RealPlanarRadiusSpectral
open O2FiniteSpectralDensity O2SpectralTraceLimit RealRadiusQheight

noncomputable section

/-- The whole planar cutoff at radius `r`, as an observable of the stationary
law with its checkerboard phase. -/
def planarCumulativeObservable (D : StationaryModel) (r : ℝ) :=
  planarObservable D (Set.Iic r) ⌈r⌉₊ (by
    rw [preimage_add_two_Iic]
    exact Set.Iic_subset_Iic.mpr (by linarith [Nat.le_ceil r]))

/-- The transverse energy used to normalize the walk at the planar radius. -/
def planarCumulativeEnergy (D : StationaryModel) (r : ℝ) : ℝ :=
  transverseEnergy D (planarCumulativeObservable D r)

/-- We evaluate the same cutoff energy on the limiting law used for the
original-height variance estimate. -/
theorem planarCumulativeEnergy_eventual_log_of_dyadic (D : StationaryModel)
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {K : ℝ} (hK : 0 < K)
    (hband : ∀ n x,
      (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2 ∂D.π) ≤ K)
    {A : ℝ} (hA : 0 ≤ A)
    (hbase : ∀ n : ℕ, 4 ≤ n → ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      HasCovariance D (CumulativeNonperiodicSpectral.cumulativeObservable D hfinite (Nat.log 2 n)) ν ∧
      |(∫ t, transverseSymbol t ∂ν) - manuscriptHeightEnergy D.π (n : ℝ)| ≤ A)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (SquareIce.TorusLimit.zeroWindingProbability ∘ φ) atTop
      (𝓝 (⟨D.π, D.probability⟩ : ProbabilityMeasure Environment)))
    (hinput : SquareIce.TorusLimit.PositiveLogTorusDCHLRRInput) :
    ∃ c C R : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, R ≤ r →
      c * Real.log r ≤ planarCumulativeEnergy D r ∧
        planarCumulativeEnergy D r ≤ C * Real.log r := by
  obtain ⟨B, hB, hspectral⟩ :=
    exists_qheight_planarRadius_of_dyadic D S hfinite hK hband hA hbase
  refine transverseEnergy_eventual_log_of_dchlrr_zeroWinding_of_qhcomp
    (planarCumulativeEnergy D) hφ hlim hinput (R := 4) hB ?_
  intro r hr
  obtain ⟨ν, hν, _, hcov, hbound⟩ := hspectral r hr
  let _ : IsFiniteMeasure ν := hν
  change HasCovariance D (planarCumulativeObservable D r) ν at hcov
  rw [planarCumulativeEnergy, transverseEnergy_eq_integral D _ ν hcov]
  exact hbound

end
end SquareIce.Analysis.RealPlanarTransverseScale
