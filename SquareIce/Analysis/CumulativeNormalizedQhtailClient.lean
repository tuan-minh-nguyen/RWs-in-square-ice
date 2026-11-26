import SquareIce.Analysis.CumulativeNormalizedQhtail
import SquareIce.Components.ComponentNormalizedProtectiveTailClient

/-!
# Nonzero square-ice client of the qhtail path/value dictionary

The existing sixteen-environment four-torus orbit supplies an explicit sample
whose one-seed normalized increment from the origin is one in absolute value.
The new generic band/path telescope computes that same increment from the
one-edge native path.  This is a deterministic non-vacuity check only: the
orbit is not offered as an E3 or protective-tail instance.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.Analysis.CumulativeNormalizedQhtailClient

open SquareIce SquareIce.InfiniteVolume
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTailClient
open SquareIce.Analysis.CumulativeNormalizedQhtail
open SquareIce.FiniteOrbitExample
open SquareIce.Environment SquareIce.Environment.Torus

noncomputable section

/-- The literal one-edge path from the even origin to the marked odd seed. -/
def originSeedPath : ComponentFacePath 0 seed :=
  .tail (.refl _) (by simpa [seed, eastFace] using adjacent_symm (adjacent_eastFace (0 : Lattice)))

/-- The band path sum is the already computed literal origin-to-seed shell
increment on every environment, including the charged orbit sample. -/
theorem normalizedBandPathSum_originSeed_sample :
    normalizedBandPathSum actualBand (sampleEnv (0, 1)) originSeedPath =
      normalizedIncrement actualBand seed (sampleEnv (0, 1)) := by
  rw [normalizedBandPathSum_eq_normalizedIncrementBetween]
  rfl

/-- In particular the new path/value computation is genuinely nonzero on the
explicit square-ice sample. -/
theorem normalizedBandPathSum_originSeed_sample_ne_zero :
    normalizedBandPathSum actualBand (sampleEnv (0, 1)) originSeedPath ≠ 0 := by
  rw [normalizedBandPathSum_originSeed_sample]
  exact normalizedIncrement_explicitSample_ne_zero

end
end SquareIce.Analysis.CumulativeNormalizedQhtailClient
