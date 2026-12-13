import SquareIce.Components.Radius.PlanarRadiusBandMoments
import SquareIce.Components.Crossings.PhysicalCrossingInterface
import SquareIce.Components.Annuli.UnpinnedContinuousNesting

/-! # Planar cutoff moments on the continuous square-ice source -/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set

namespace SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff

open InfiniteVolume Components TorusLimit CompatibleO1.CoherentConsumer

noncomputable section

/-- The factorial bounds on the planar cutoffs of the continuous source. -/
theorem exists_planarBand_and_cutoff_factorial_bounds_of_source
    {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
    {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height) (hS : CoherentE3Input D) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (p : ℕ), 1 ≤ p →
      (∀ (r R : ℝ), 1 ≤ r → r ≤ R → ∀ (M : ℕ), R - 2 ≤ (M : ℝ) + 1 → ∀ x : Lattice,
        (∫ ω, |cylinder (Ioc r R) (RealRadiusCutoff.candidates M x) x ω| ^ (2 * p) ∂D.π) ≤
          A * (B * (BandMoments.bandJ r R : ℝ)) ^ p * ((2 * p).factorial : ℝ)) ∧
      (∀ (R : ℝ), 1 ≤ R → ∀ (M : ℕ), R - 2 ≤ (M : ℝ) + 1 → ∀ x : Lattice,
        (∫ ω, |cylinder (Iic R) (RealRadiusCutoff.candidates M x) x ω| ^ (2 * p) ∂D.π) ≤
          A * (B * (1 + Real.log (2 + R))) ^ p * ((2 * p).factorial : ℝ)) := by
  let E := UnpinnedDKKLM.toCrossingArmTails S
  let hf := actualOddFiniteField D E (UnpinnedDKKLM.actualRadiusCircuitInterface_of_source S)
  exact exists_planarBand_and_cutoff_factorial_bounds D E
    (O1PhysicalNesting.CommonPlane.UnpinnedSource.aeInterface S hf) hS hf

/-- We use the continuous source on the same stationary law to obtain
the planar-radius bounds, with the corresponding finite components and
coherent signs. -/
theorem exists_planarBand_and_cutoff_moment_bounds_of_source
    {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
    {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height) (hS : CoherentE3Input D)
    (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (r R : ℝ), 1 ≤ r → r ≤ R → ∀ x : Lattice,
        (∫ ω, |cylinder (Ioc r R) (RealRadiusCutoff.candidates ⌈R⌉₊ x) x ω| ^ (2 * p) ∂D.π) ≤
          C * (BandMoments.bandJ r R : ℝ) ^ p) ∧
      (∀ R : ℝ, 1 ≤ R → ∀ x : Lattice,
        (∫ ω, |cylinder (Iic R) (RealRadiusCutoff.candidates ⌈R⌉₊ x) x ω| ^ (2 * p) ∂D.π) ≤
          C * (1 + Real.log (2 + R)) ^ p) := by
  let E := UnpinnedDKKLM.toCrossingArmTails S
  let hf := actualOddFiniteField D E (UnpinnedDKKLM.actualRadiusCircuitInterface_of_source S)
  exact exists_planarBand_and_cutoff_moment_bounds D E
    (O1PhysicalNesting.CommonPlane.UnpinnedSource.aeInterface S hf) hS hf p hp

end
end SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
