import SquareIce.Analysis.HeightSpectrum.RealRadiusQheight
import SquareIce.Analysis.HeightSpectrum.CoherentCumulativeParseval
import SquareIce.Components.Crossings.PhysicalCrossingInterface
import SquareIce.Components.Annuli.UnpinnedContinuousNesting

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

set_option warningAsError true

/-! # Planar cutoff normalization from the unpinned source -/

open MeasureTheory Filter Topology

namespace SquareIce.Analysis.RealPlanarSourceNormalization

open SquareIce.InfiniteVolume SquareIce.Components SquareIce.TorusLimit
open SquareIce.UnpinnedDKKLM
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.FullPlaneWalk.QuenchedJ1
open RealPlanarTransverseScale RealRadiusQheightActual

variable {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
variable {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}

/-- We obtain the real-radius height comparison from the unpinned source
and coherent signs on its stationary arrow law. -/
theorem exists_qheight_planarCumulativeEnergy_of_source
    (A : SourceInput D μ arrows height) (S : CoherentE3Input D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 4 ≤ r →
      |planarCumulativeEnergy D r - manuscriptHeightEnergy D.π r| ≤ C := by
  let E := toCrossingArmTails A
  have hradius := actualRadiusCircuitInterface_of_source A
  have hcross : O1AECount.AEInterface D E :=
    O1PhysicalNesting.CommonPlane.UnpinnedSource.aeInterface A
      (actualOddFiniteField D E hradius)
  obtain ⟨C, hC, h⟩ := exists_qheight_planarRadius_of_ae_crossing D E hradius hcross S
    A.beta_pos (fun a _ _ hr hrR => measure_twoOrientationNestedCircuit_compl_le_of_source A a hr hrR)
  refine ⟨C, hC, ?_⟩
  intro r hr
  obtain ⟨_, _, _, _, hbound⟩ := h r hr
  exact hbound

/-- We apply the height variance estimate on the same law as the planar
cutoff and obtain its logarithmic growth. -/
theorem planarCumulativeEnergy_eventual_log_of_source
    (A : SourceInput D μ arrows height) (S : CoherentE3Input D)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop
      (𝓝 (⟨D.π, D.probability⟩ : ProbabilityMeasure Environment)))
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ c C R : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, R ≤ r →
      c * Real.log r ≤ planarCumulativeEnergy D r ∧
        planarCumulativeEnergy D r ≤ C * Real.log r := by
  obtain ⟨B, hB, h⟩ := exists_qheight_planarCumulativeEnergy_of_source A S
  exact transverseEnergy_eventual_log_of_dchlrr_zeroWinding_of_qhcomp
    (planarCumulativeEnergy D) hφ hlim hinput hB h

/-- We obtain the bounds on the squared spatial scale at the manuscript
normalization from the source on the same arrow law. -/
theorem planarSpatialScale_eventual_sq_bounds_of_source
    (A : SourceInput D μ arrows height) (S : CoherentE3Input D)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop
      (𝓝 (⟨D.π, D.probability⟩ : ProbabilityMeasure Environment)))
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ c C T₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, T₀ ≤ t →
      c * (t * Real.sqrt (Real.log t)) ≤
          (paperSpatialScale (transverseEnergyAmplitude (planarCumulativeEnergy D))
            (Real.toNNReal t)) ^ 2 ∧
        (paperSpatialScale (transverseEnergyAmplitude (planarCumulativeEnergy D))
          (Real.toNNReal t)) ^ 2 ≤ C * (t * Real.sqrt (Real.log t)) := by
  obtain ⟨c, C, R, hc, hC, henergy⟩ :=
    planarCumulativeEnergy_eventual_log_of_source A S hφ hlim hinput
  exact eventual_transverseSpatialScale_sq_bounds_of_log (planarCumulativeEnergy D)
    hc hC henergy

end SquareIce.Analysis.RealPlanarSourceNormalization
