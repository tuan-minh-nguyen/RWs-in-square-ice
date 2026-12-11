import SquareIce.InfiniteVolume.PlanarRadiusMassiveStreamLimit

/-!
# Identification of the full augmented massive response

We identify the augmented corrector at mass `2 * lambda` with the lift of the
stationary resolvent corrector on the arrow space.
-/

open Filter MeasureTheory RCLike
open scoped Topology InnerProduct InnerProductSpace

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.ComponentBandBridge SquareIce.Components

noncomputable section

variable (D : StationaryModel)

private theorem phaseFaceMassiveOperator_evenLift (m : ℝ) (v : D.H) :
    phaseFaceMassiveOperator D m (evenLift D 2 v) =
      evenLift D 2 (((m : ℂ) • ContinuousLinearMap.id ℂ D.H +
        (D.faceMap)†.comp D.faceMap) v) := by
  rw [phaseFaceMassiveOperator_eq, D.faceMap_adjoint_comp_eq_neg_two_explicitSymmetric]
  have h (z : Lattice) : (translateLp D 2 z).toContinuousLinearMap (evenLift D 2 v) =
      evenLift D 2 (D.translateL z v) := phaseTranslate_evenLift D z v
  simp only [phaseMassiveOperator, phaseDirichlet, StationaryModel.explicitSymmetric,
    Fin.sum_univ_two, add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    h, map_add, map_sub, map_smul]
  module

private theorem phaseFaceMap_norm_sq_evenLift (v : D.H) :
    ‖phaseFaceMap D (evenLift D 2 v)‖ ^ 2 = ‖D.faceMap v‖ ^ 2 := by
  have h := phaseFaceMassiveOperator_evenLift D 0 v
  simp only [phaseFaceMassiveOperator, Complex.ofReal_zero, zero_smul, zero_add] at h
  have h' := congrArg (fun w => re ⟪w, evenLift D 2 v⟫_ℂ) h
  simpa only [ContinuousLinearMap.comp_apply, (phaseFaceMap D).adjoint_inner_left,
    (D.faceMap).adjoint_inner_left, (evenLift D 2).inner_map_map, inner_self_eq_norm_sq] using h'

theorem phaseFullMassiveStreamCorrector_eq_evenLift
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {lambda : ℝ} (hlambda : 0 < lambda) (ξ : Axis → ℝ) :
    phaseMassiveStreamCorrector D (phaseFullStream D)
      (phaseFullStream_skewAdjoint_of_finite_components D hfinite) (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda)
      (evenLift D 2 (D.fullForcing ξ)) = evenLift D 2 (D.fullCorrector hlambda ξ) := by
  have heq : (phaseFaceMassiveOperator D (2 * lambda) + phaseFullStream D)
      (evenLift D 2 (D.fullCorrector hlambda ξ)) = -evenLift D 2 (D.fullForcing ξ) := by
    rw [add_apply, phaseFaceMassiveOperator_evenLift, phaseFullStream_evenLift, ← map_add,
      ← add_apply, ← StationaryModel.massiveStreamOperator, D.massiveStreamOperator_fullCorrector hlambda ξ,
      map_neg]
  let hB := phaseFullStream_skewAdjoint_of_finite_components D hfinite
  have hm : 0 < 2 * lambda := mul_pos (by norm_num : (0 : ℝ) < 2) hlambda
  obtain ⟨u, _, hu⟩ := phaseMassiveStreamCorrector_spec D (phaseFullStream D) hB hm
    (evenLift D 2 (D.fullForcing ξ))
  exact (hu _ (phaseMassiveStreamCorrector_equation D _ hB hm _)).trans (hu _ heq).symm

/-- Proposition 4.1 on the same phase space as the cutoff responses. -/
theorem phaseFullMassiveStreamResponse_eq
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {lambda : ℝ} (hlambda : 0 < lambda) (ξ : Axis → ℝ) :
    phaseMassiveStreamResponse D (phaseFullStream D)
      (phaseFullStream_skewAdjoint_of_finite_components D hfinite) (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda)
      (evenLift D 2 (D.fullForcing ξ)) = D.fullMassiveResponse hlambda ξ := by
  unfold phaseMassiveStreamResponse StationaryModel.fullMassiveResponse
  dsimp only
  rw [phaseFullMassiveStreamCorrector_eq_evenLift D hfinite hlambda ξ,
    norm_evenLift, phaseFaceMap_norm_sq_evenLift]

theorem phaseFullMassiveStreamResponse_eq_two_re_inner
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {lambda : ℝ} (hlambda : 0 < lambda) (ξ : Axis → ℝ) :
    phaseMassiveStreamResponse D (phaseFullStream D)
      (phaseFullStream_skewAdjoint_of_finite_components D hfinite) (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda)
      (evenLift D 2 (D.fullForcing ξ)) = 2 * re ⟪D.driftXi ξ, D.fullCorrector hlambda ξ⟫_ℂ :=
  (phaseFullMassiveStreamResponse_eq D hfinite hlambda ξ).trans
    (D.fullMassiveResponse_eq_two_re_inner hlambda ξ)

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
