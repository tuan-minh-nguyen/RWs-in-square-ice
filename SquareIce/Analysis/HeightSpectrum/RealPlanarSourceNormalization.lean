import SquareIce.Analysis.HeightSpectrum.RealRadiusQheightActual
import SquareIce.Components.Crossings.PhysicalCrossingInterface
import SquareIce.Components.Annuli.UnpinnedContinuousNesting

set_option autoImplicit false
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
