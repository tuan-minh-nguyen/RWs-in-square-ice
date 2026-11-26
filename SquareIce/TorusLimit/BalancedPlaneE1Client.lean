import SquareIce.TorusLimit.BalancedPlaneE1

/-!
# Conditional client for the common diagonal-E1 model

These are model-level uses of the same `BalancedPlaneLimit.model`, not an
inhabiting construction and not finite/flat evidence for E1.  The first test
function is non-symmetric, so the numerical value checks the complete fair
marginal rather than only a cancellation identity.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.E1.Client

open InfiniteVolume EnvironmentCompact
open SquareIce.CelisoReflection
open BalancedPlaneLimit

noncomputable section

variable (E : BalancedPlaneLimit)

/-- A non-symmetric real test of the fair arrow marginal. -/
theorem nonSymmetricArrow_observable :
    (∫ ω, (if arrow 0 ω (3, -2) = 1 then (7 : ℝ) else -3) ∂E.model.π) = 2 := by
  let F : ℤ → ℝ := fun z => if z = 1 then 7 else -3
  have h := E.integral_arrow_test 0 (3, -2) F
  norm_num [F] at h
  exact h

/-- A genuinely composite lattice-isometry word, following every translation,
preserves the same model law rather than a dihedral replacement. -/
theorem compositeIsometry_preserves_model (z : Lattice) :
    MeasurePreserving
      (generatedIsometry [.reflect, .transpose, .reflect] ∘ translate z)
      E.model.π E.model.π :=
  E.measurePreserving_translate_generatedIsometry z
    [.reflect, .transpose, .reflect]

/-- The normalized-height client reconstructs the original full-plane arrows. -/
theorem height_arrow_roundtrip (ω : Environment) :
    (normalizedHeightEquiv E).symm (normalizedHeightEquiv E ω) = ω :=
  E.normalizedHeight_reconstruction ω

/-- The base arrow values lift to the common phase-augmented AE event. -/
theorem phaseFibre_arrow_pm (x : Lattice) :
    ∀ᵐ a ∂E.phaseLaw, arrow 0 a.1 x = 1 ∨ arrow 0 a.1 x = -1 := by
  exact E.ae_phase_of_ae
    (P := fun ω => arrow 0 ω x = 1 ∨ arrow 0 ω x = -1)
    (ae_of_all _ (fun ω => arrow_pm 0 ω x))

/-- The exact adjacent-height second-moment sequence is evaluated at the same
full-plane law, retaining the native height normalization. -/
theorem adjacentHeight_moment_converges :
    Tendsto (fun k => balancedHeightSecondMoment k 0 (1, 0)) atTop
      (𝓝 (heightSecondMoment E.model.π 0 (1, 0))) :=
  E.tendsto_balancedHeightSecondMoment 0 (1, 0)

end

end SquareIce.TorusLimit.E1.Client
