import SquareIce.Components.ActualSameScaleCrossingBridge

/-!
# Literal native clients of the same-scale crossing bridge

The first named theorem specializes the physical-component count dictionary to
`actualOddFiniteField` and `actualSaturatedBandData`, so every odd face is a
mark on the real `Environment`.  The remaining examples replay the exact
public statements, including the ordered-path interface with the literal
nonzero-capable `actualOrderedCrossingZ`.  No ordered-path existence theorem or
statistical tail is supplied by this client.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open SquareIce Environment

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge OrderedRectangleCrossings

noncomputable section

/-- On the actual odd-seed saturated band, the source count is precisely the
number of physical components hit by active odd marks. -/
theorem actualSaturatedBandData_sourceSameScaleCount_eq_card_component_image
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (scale : ℝ) (x : Lattice) (ω : Environment) :
    sourceSameScaleCount (normalizedHeight ω) x scale =
      (((actualSaturatedBandData D E hradius scale).components x ω).image
        (fun i => complementComponent (normalizedHeight ω)
          ((actualSaturatedBandData D E hradius scale).seed i))).card := by
  exact sourceSameScaleCount_eq_card_component_image
    (actualSaturatedBandData D E hradius scale)
    (AEActualBandData.seedComplete_of_isSeedSaturated _
      (AEActualBandData.saturated_isSeedSaturated D scale
        (actualOddFiniteField D E hradius))) x ω

example
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (i : ι) (x : Lattice) (ω : Environment) :
    B.IsActiveAt i x ω ↔
      RootedActive (normalizedHeight ω) (B.seed i) x B.scale (2 * B.scale) := by
  exact isActiveAt_iff_rootedActive B i x ω

example
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (hcomplete : B.SeedComplete) (x : Lattice) (ω : Environment) :
    sourceSameScaleCount (normalizedHeight ω) x B.scale =
      ((B.components x ω).image (fun i =>
        complementComponent (normalizedHeight ω) (B.seed i))).card := by
  exact sourceSameScaleCount_eq_card_component_image B hcomplete x ω

example
    (ω : Environment) (x : Lattice) (t : ℝ) {d : Fin 4} {sign : ℤ}
    (hsign : sign = 1 ∨ sign = -1)
    (hpaths : HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d sign
      (sourceSameScaleCount (normalizedHeight ω) x t)) :
    sourceSameScaleCount (normalizedHeight ω) x t ≤
      2 + actualOrderedCrossingZ ω x t d := by
  exact sourceSameScaleCount_le_two_add_actualOrderedCrossingZ_of_hasOrderedCrossings
    ω x t hsign hpaths

example
    (ω : Environment) (x : Lattice) (t : ℝ)
    (hpaths : ∃ (d : Fin 4) (sign : ℤ), (sign = 1 ∨ sign = -1) ∧
      HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d sign
        (sourceSameScaleCount (normalizedHeight ω) x t)) :
    sourceSameScaleCount (normalizedHeight ω) x t ≤
      2 + ∑ d, actualOrderedCrossingZ ω x t d := by
  exact sourceSameScaleCount_le_two_add_sum_actualOrderedCrossingZ ω x t hpaths

example
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hZ : ∀ (ω : Environment) (x : Lattice) (t : ℝ) (d : Fin 4),
      E.Z ω x t d = actualOrderedCrossingZ ω x t d)
    (hpaths : ∀ (ω : Environment) (x : Lattice) (t : ℝ), 32 ≤ t →
      ∃ (d : Fin 4) (sign : ℤ), (sign = 1 ∨ sign = -1) ∧
        HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d sign
          (sourceSameScaleCount (normalizedHeight ω) x t)) :
    ActualSameScaleCrossingInterface D E := by
  exact actualSameScaleCrossingInterface_of_ordered_paths D E hZ hpaths

end
end SquareIce.TorusLimit
