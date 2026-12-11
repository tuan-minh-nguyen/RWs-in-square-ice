import SquareIce.InfiniteVolume.PhaseFaceGradient

/-! # Energy identity for the massive face operator -/

open MeasureTheory InnerProductSpace RCLike
open scoped InnerProduct

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

noncomputable section

lemma inner_phaseDirichlet_eq_face (D : StationaryModel) (u : phaseH D) :
    ⟪u, phaseDirichlet D 2 u⟫_ℂ = ⟪phaseFaceMap D u, phaseFaceMap D u⟫_ℂ := by
  rw [← phaseFaceMap_adjoint_comp_eq_phaseDirichlet (D := D)]
  exact (phaseFaceMap D).adjoint_inner_right u (phaseFaceMap D u)

lemma norm_sq_face_add_mass_eq_re_inner (D : StationaryModel) {μ : ℝ} {u v : phaseH D}
    (hres : phaseFaceMassiveOperator D μ u = v) :
    ‖phaseFaceMap D u‖ ^ 2 + μ * ‖u‖ ^ 2 = re ⟪u, v⟫_ℂ := by
  have hL : phaseFaceMassiveOperator D μ u = (μ : ℂ) • u + phaseDirichlet D 2 u := by
    simp only [phaseFaceMassiveOperator, add_apply, smul_apply,
      ContinuousLinearMap.id_apply]
    rw [phaseFaceMap_adjoint_comp_eq_phaseDirichlet]
  rw [← hres, hL, inner_add_right, inner_smul_right, inner_phaseDirichlet_eq_face]
  simp [map_add]; norm_cast; ring

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
