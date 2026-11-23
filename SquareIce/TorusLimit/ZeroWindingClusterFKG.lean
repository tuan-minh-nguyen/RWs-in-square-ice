import SquareIce.TorusLimit.ZeroWindingWeakLimit
import SquareIce.TorusLimit.TorusHeightFKG

/-!
# Positive association at zero-winding weak cluster laws

This is an independent square-ice implementation of the standard mechanism that
passes a finite correlation inequality through weak convergence of bounded
continuous observables.  Monotonicity is with respect to the pointwise order on
the actual normalized-height field.  The finite input is the existing exact
uniform FKG theorem on the periodic-height lattice.

No random-cluster coupling, uniqueness, infinite-volume Gibbs property, or
height-variance estimate is assumed.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Monotonicity in the pointwise order of the actual normalized-height field. -/
def NormalizedHeightMonotone (f : Environment → ℝ) : Prop :=
  ∀ ⦃ω η : Environment⦄, normalizedHeight ω ≤ normalizedHeight η → f ω ≤ f η

/-- The periodic environment associated to the height of a zero-winding sample
is the original periodic lift. -/
lemma torusHeightEnvironment_zeroWindingHeight {n : ℕ} [NeZero n]
    (ω : ZeroWindingEnvironment n) :
    torusHeightEnvironment (zeroWindingHeight ω) = periodicLift ω.1 := by
  rw [← torusHeightEnvironment_eq_periodicLift]
  have h := congrArg Subtype.val (environmentOfHeight_zeroWindingHeight (n := n) ω)
  change torusHeightIceEnvironment n (zeroWindingHeight ω) = ω.1 at h
  rw [h]

/-- A bounded continuous observable integrates on a zero-winding torus law by
evaluating it on the environment of the corresponding periodic height. -/
lemma integral_zeroWindingProbability_eq_torusHeight (k : ℕ)
    (f : Environment →ᵇ ℝ) :
    (∫ ω, f ω ∂(zeroWindingProbability k : Measure Environment)) =
      ∫ ω, f (torusHeightEnvironment (zeroWindingHeight ω))
        ∂zeroWindingMeasure (2 * (k + 1)) := by
  change (∫ ω, f ω ∂Measure.map
      (fun ω : ZeroWindingEnvironment (2 * (k + 1)) => periodicLift ω.1)
      (zeroWindingMeasure (2 * (k + 1)))) = _
  rw [integral_map (measurable_zeroWindingLift _).aemeasurable
    f.continuous.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with ω
  rw [torusHeightEnvironment_zeroWindingHeight]

/-- Finite-volume positive association for observables that are nonnegative and
monotone in the actual normalized-height order. -/
theorem zeroWindingProbability_fkg_of_normalizedHeightMonotone (k : ℕ)
    (f g : Environment →ᵇ ℝ)
    (hf₀ : ∀ ω, 0 ≤ f ω) (hg₀ : ∀ ω, 0 ≤ g ω)
    (hf : NormalizedHeightMonotone f) (hg : NormalizedHeightMonotone g) :
    (∫ ω, f ω ∂(zeroWindingProbability k : Measure Environment)) *
        (∫ ω, g ω ∂(zeroWindingProbability k : Measure Environment)) ≤
      ∫ ω, f ω * g ω ∂(zeroWindingProbability k : Measure Environment) := by
  let n := 2 * (k + 1)
  let F : TorusHeight n → ℝ := fun h => f (torusHeightEnvironment h)
  let G : TorusHeight n → ℝ := fun h => g (torusHeightEnvironment h)
  have hF₀ : 0 ≤ F := fun _ => hf₀ _
  have hG₀ : 0 ≤ G := fun _ => hg₀ _
  have hF : Monotone F := by
    intro η ζ hηζ
    apply hf
    intro x
    change normalizedHeight (torusHeightEnvironment η) x ≤
      normalizedHeight (torusHeightEnvironment ζ) x
    rw [normalizedHeight_torusHeightEnvironment,
      normalizedHeight_torusHeightEnvironment]
    exact hηζ x
  have hG : Monotone G := by
    intro η ζ hηζ
    apply hg
    intro x
    change normalizedHeight (torusHeightEnvironment η) x ≤
      normalizedHeight (torusHeightEnvironment ζ) x
    rw [normalizedHeight_torusHeightEnvironment,
      normalizedHeight_torusHeightEnvironment]
    exact hηζ x
  have hfinite := zeroWindingMeasure_fkg n F G hF₀ hG₀ hF hG
  rw [integral_zeroWindingProbability_eq_torusHeight,
    integral_zeroWindingProbability_eq_torusHeight,
    show (∫ ω, f ω * g ω ∂(zeroWindingProbability k : Measure Environment)) =
      ∫ ω, (f * g) ω ∂(zeroWindingProbability k : Measure Environment) by rfl,
    integral_zeroWindingProbability_eq_torusHeight]
  exact hfinite

/-- Positive association passes from the finite zero-winding periodic-height
lattices to every weak cluster of their full-plane periodic lifts. -/
theorem zeroWinding_cluster_fkg_of_normalizedHeightMonotone
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (f g : Environment →ᵇ ℝ)
    (hf₀ : ∀ ω, 0 ≤ f ω) (hg₀ : ∀ ω, 0 ≤ g ω)
    (hf : NormalizedHeightMonotone f) (hg : NormalizedHeightMonotone g) :
    (∫ ω, f ω ∂(π : Measure Environment)) *
        (∫ ω, g ω ∂(π : Measure Environment)) ≤
      ∫ ω, f ω * g ω ∂(π : Measure Environment) := by
  have hflt := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) f
  have hglt := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) g
  have hfglt := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) (f * g)
  have hprod := hflt.mul hglt
  apply le_of_tendsto_of_tendsto' hprod
  · simpa only [BoundedContinuousFunction.coe_mul, Pi.mul_apply] using hfglt
  · intro k
    exact zeroWindingProbability_fkg_of_normalizedHeightMonotone (φ k)
      f g hf₀ hg₀ hf hg

end
end SquareIce.TorusLimit
