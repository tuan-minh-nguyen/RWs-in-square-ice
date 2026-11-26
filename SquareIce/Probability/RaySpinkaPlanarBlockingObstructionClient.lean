import SquareIce.Probability.RaySpinkaPlanarBlockingObstruction

/-!
# Executable client for the level-zero planar obstruction

The client exposes the complete source certificate, compares the refuted
level-(1,0) pair with the source's level-(2,1) pair on the same configuration,
and computes the checkerboard configuration's point mass under the actual
uniform Hom law.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.PlanarDuality.BlockingObstruction.Client

open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.SymmetricQuad
open SquareIce.RaySpinka.PlanarDuality
open SquareIce.RaySpinka.PlanarDuality.BlockingObstruction

noncomputable section

/-- The imported obstruction includes the genuine simple diagonal circuit,
finite nonempty actual Hom space, separated boundary, and failed `hdual`. -/
theorem levelZero_obstruction_client :
    diamondCircuitPolygon.IsSimple ∧
      Finite (Hom checkerModel) ∧ Nonempty (Hom checkerModel) ∧
      BoundarySeparated checkerQuad checkerHom.1 0 ∧
      horizontalGe (M := checkerModel) checkerQuad 1 ≠
        (verticalLe (M := checkerModel) checkerQuad 0)ᶜ :=
  source_quad_levelZero_obstruction

/-- In terms of the integrated interface, no valid `hdual` argument exists for
this genuine source quad at the level-zero pair. -/
theorem no_hdual_for_checkerQuad :
    ¬ (horizontalGe (M := checkerModel) checkerQuad 1 =
      (verticalLe (M := checkerModel) checkerQuad 0)ᶜ) :=
  checker_hdual_ne

/-- Exact refutation by membership in the two complementary events. -/
theorem checker_separates_the_two_levelZero_events :
    checkerHom ∉ horizontalGe (M := checkerModel) checkerQuad 1 ∧
      checkerHom ∈ (verticalLe (M := checkerModel) checkerQuad 0)ᶜ := by
  exact ⟨checker_not_horizontalGe_one, by
    simp only [Set.mem_compl_iff]
    exact checker_not_verticalLe_zero⟩

/-- At DCHLRR Figure 2's actual levels, this configuration has no horizontal
`h ≥ 2` crossing but has the explicit ordinary `h ≤ 1` vertical crossing. -/
theorem sourceLevels_in_the_same_configuration :
    checkerHom ∉ horizontalGe (M := checkerModel) checkerQuad 2 ∧
      checkerHom ∈ verticalLe (M := checkerModel) checkerQuad 1 :=
  ⟨checker_not_horizontalGe_two, checker_verticalLe_one⟩

/-- The central path demonstrates the genuine ordinary relation and both exact
arc endpoints needed by the corrected dual event. -/
theorem sourceLevels_central_crossing :
    CrossingIn checkerQuad.D checkerQuad.bc checkerQuad.da CheckerOrdinary
      checkerHom.1 {t : ℤ | t ≤ 1} :=
  checker_verticalLe_one

/-- The countermodel is in the normalized finite source uniform law, not in an
auxiliary model or an unscaled measure. -/
theorem checker_uniformMeasure_singleton :
    FiniteHomModel.uniformMeasure checkerModel {checkerHom} =
      (Fintype.card (Hom checkerModel) : ℝ≥0∞)⁻¹ :=
  FiniteHomModel.uniformMeasure_apply_singleton checkerModel checkerHom

/-- The singleton law also has the explicit real reciprocal mass. -/
theorem checker_uniformMeasure_real_singleton :
    (FiniteHomModel.uniformMeasure checkerModel).real {checkerHom} =
      (Fintype.card (Hom checkerModel) : ℝ)⁻¹ := by
  rw [Measure.real, checker_uniformMeasure_singleton]
  simp [ENNReal.toReal_inv]

end
end SquareIce.RaySpinka.PlanarDuality.BlockingObstruction.Client
