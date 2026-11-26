import SquareIce.Analysis.CumulativeQhtailCorrectedMass
import SquareIce.Analysis.CumulativeNormalizedQhtailClient

/-!
# Client of the qhtail second-moment decomposition

The generic example consumes the new manuscript-normalized identity without
hiding its E3 or summable-shell premises.  The numerical declaration evaluates
an actual one-edge normalized shell increment on the charged four-torus orbit
sample and obtains exactly one.  That orbit is only a non-vacuity check, not
an E3/full-plane instance or a corrected-mass identification.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.Analysis.CumulativeQhtailCorrectedMassClient

open SquareIce SquareIce.InfiniteVolume
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTailClient
open SquareIce.Analysis.CumulativeNormalizedQhtail
open SquareIce.Analysis.CumulativeNormalizedQhtailClient
open SquareIce.Analysis.CumulativeQhtailCorrectedMass
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.FiniteOrbitExample

noncomputable section

example {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (r : ℝ) (p : ComponentFacePath 0 ((⌊r⌋, 0) : Lattice))
    (hsecond : Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j ((⌊r⌋, 0) : Lattice) ω ^ 2 ∂D.π)) :
    manuscriptHeightEnergy (D.π : Measure Environment) r =
      2 * ∑' j, ∫ ω,
        dyadicIncrement D hfinite j ((⌊r⌋, 0) : Lattice) ω ^ 2 ∂D.π :=
  qhtail_manuscriptHeightEnergy_eq_two_tsum S hfinite r p hsecond

/-- The nonzero native shell increment used by the qhtail client has squared
path energy exactly one on the explicit charged sample. -/
theorem originSeed_pathShellEnergy_sample :
    normalizedBandPathSum actualBand (sampleEnv (0, 1)) originSeedPath ^ 2 = 1 := by
  rw [normalizedBandPathSum_originSeed_sample]
  exact normalizedIncrement_sample_sq (by decide +kernel)

end
end SquareIce.Analysis.CumulativeQhtailCorrectedMassClient
