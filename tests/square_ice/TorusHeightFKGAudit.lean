import SquareIce.TorusLimit.TorusHeightFKG

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.TorusLimit
open SquareIce.InfiniteVolume

#print axioms SquareIce.TorusLimit.abs_max_min_sub_eq_one
#print axioms SquareIce.TorusLimit.normalizedHeightSublattice
#print axioms SquareIce.TorusLimit.torusHeightSublattice
#print axioms SquareIce.TorusLimit.normalizedHeight_periodic_of_zeroWinding
#print axioms SquareIce.TorusLimit.periodicHeight_horizontal_int
#print axioms SquareIce.TorusLimit.periodicHeight_vertical_int
#print axioms SquareIce.TorusLimit.torusHeight_apply_of_vertexMod_eq
#print axioms SquareIce.TorusLimit.torusHeightEnvironment_arrow_of_vertexMod_eq
#print axioms SquareIce.TorusLimit.vertexMod_planeRepresentative
#print axioms SquareIce.TorusLimit.ice_torusHeightConfiguration
#print axioms SquareIce.TorusLimit.torusHeightEnvironment_eq_periodicLift
#print axioms SquareIce.TorusLimit.zeroWinding_torusHeightIceEnvironment
#print axioms SquareIce.TorusLimit.periodicLift_injective
#print axioms SquareIce.TorusLimit.zeroWindingHeightEquiv
#print axioms SquareIce.TorusLimit.torusHeight_uniform_fkg
#print axioms SquareIce.TorusLimit.zeroWinding_uniform_fkg_sum
#print axioms SquareIce.TorusLimit.zeroWindingMeasure_fkg

/-- The positive-even sector used by `ZeroWindingWeakLimit` instantiates the
probability corollary without any further nonemptiness hypothesis. -/
example (k : ℕ) (f g : TorusHeight (2 * (k + 1)) → ℝ)
    (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g) (hf : Monotone f) (hg : Monotone g) :
    (∫ ω, f (zeroWindingHeight ω) ∂zeroWindingMeasure (2 * (k + 1))) *
        (∫ ω, g (zeroWindingHeight ω) ∂zeroWindingMeasure (2 * (k + 1))) ≤
      ∫ ω, f (zeroWindingHeight ω) * g (zeroWindingHeight ω)
        ∂zeroWindingMeasure (2 * (k + 1)) := by
  exact zeroWindingMeasure_fkg (2 * (k + 1)) f g hf₀ hg₀ hf hg
