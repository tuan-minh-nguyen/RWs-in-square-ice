/-
The StationaryModel instantiation is new project code. The generic API it uses
is adapted from MarkovProcess at commit 666cda029098a1106914fc9fa7abd1727573284a
under Apache-2.0; see ContractiveResolvent.lean for its copyright notice.
-/
import SquareIce.Analysis.ContractiveResolvent
import SquareIce.InfiniteVolume.DirichletEnergy

/-!
# The actual full-plane coercive resolvent as a contractive resolvent

This module proves the classical resolvent identity and dense range for
`StationaryModel.resolventEquiv`. It then obtains commutation and strong
large-mass normalization from the dependency-light generic API. It assumes only
the input stationary law already present in `StationaryModel`; no semigroup,
Gibbs-law construction, or path-space contraction is introduced.
-/

open Filter Topology
open SquareIce.Analysis.ContractiveResolventAPI

namespace SquareIce.InfiniteVolume.StationaryModel

noncomputable section

variable (D : StationaryModel)

/-- The actual bounded inverse, as a continuous complex-linear operator indexed
by a positive real mass. -/
noncomputable def resolventOperator (α : PositiveShift) : D.H →L[ℂ] D.H :=
  (D.resolventEquiv α.property).toContinuousLinearMap

@[simp] lemma resolventOperator_apply (α : PositiveShift) (f : D.H) :
    D.resolventOperator α f = D.resolventEquiv α.property f := rfl

/-- Left-inverse form of the actual resolvent equation. -/
lemma resolventEquiv_lambda_sub_G {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    D.resolventEquiv hlambda
      (((lambda : ℂ) • ContinuousLinearMap.id ℂ D.H - D.G) f) = f := by
  apply (D.lambda_sub_G_bijective hlambda).1
  exact D.resolventEquiv_spec hlambda _

/-- The classical resolvent identity for the actual full-plane inverse. -/
lemma resolventOperator_resolvent_identity (α β : PositiveShift) :
    D.resolventOperator α - D.resolventOperator β =
      (((β : ℝ) - (α : ℝ) : ℝ) : ℂ) •
        (D.resolventOperator α).comp (D.resolventOperator β) := by
  apply ContinuousLinearMap.ext
  intro y
  change D.resolventEquiv α.property y - D.resolventEquiv β.property y =
    (((β : ℝ) - (α : ℝ) : ℝ) : ℂ) •
      D.resolventEquiv α.property (D.resolventEquiv β.property y)
  apply (D.lambda_sub_G_bijective α.property).1
  have hα := D.resolventEquiv_spec α.property y
  have hαβ := D.resolventEquiv_spec α.property (D.resolventEquiv β.property y)
  have hβ := D.resolventEquiv_spec β.property y
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply] at hα hαβ hβ
  rw [map_sub, map_smul]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  rw [hα, hαβ]
  change y - ((α : ℂ) • D.resolventEquiv β.property y -
      D.G (D.resolventEquiv β.property y)) =
    (((β : ℝ) - (α : ℝ) : ℝ) : ℂ) • D.resolventEquiv β.property y
  have hG : D.G (D.resolventEquiv β.property y) =
      (β : ℂ) • D.resolventEquiv β.property y - y := by
    calc
      D.G (D.resolventEquiv β.property y) =
          (β : ℂ) • D.resolventEquiv β.property y -
            ((β : ℂ) • D.resolventEquiv β.property y -
              D.G (D.resolventEquiv β.property y)) := by abel
      _ = (β : ℂ) • D.resolventEquiv β.property y - y := by rw [hβ]
  rw [hG]
  push_cast
  module

/-- Every actual resolvent has dense (indeed, full) range. -/
lemma denseRange_resolventOperator (α : PositiveShift) :
    DenseRange (D.resolventOperator α) := by
  show Dense (Set.range (D.resolventOperator α))
  have hrange : Set.range (D.resolventOperator α) = Set.univ := by
    apply Set.range_eq_univ.mpr
    intro y
    refine ⟨((α : ℂ) • ContinuousLinearMap.id ℂ D.H - D.G) y, ?_⟩
    exact D.resolventEquiv_lambda_sub_G α.property y
  rw [hrange]
  exact dense_univ

/-- Sharp Hille--Yosida form of the already proved pointwise resolvent bound. -/
lemma opNorm_resolventOperator_le (α : PositiveShift) :
    ‖D.resolventOperator α‖ ≤ (α : ℝ)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr α.property.le)
  intro f
  exact D.resolventEquiv_norm_le α.property f

/-- The actual full-plane coercive resolvent is a contractive resolvent family. -/
noncomputable def contractiveResolvent : ContractiveResolvent ℂ D.H where
  operator := D.resolventOperator
  resolvent_identity := D.resolventOperator_resolvent_identity
  opNorm_le_inv := D.opNorm_resolventOperator_le
  denseRange := D.denseRange_resolventOperator

/-- The actual resolvents at two positive masses commute. -/
lemma resolventOperator_comp_comm (α β : PositiveShift) :
    (D.resolventOperator α).comp (D.resolventOperator β) =
      (D.resolventOperator β).comp (D.resolventOperator α) :=
  D.contractiveResolvent.operator_comm α β

/-- The normalized actual resolvent is an operator-norm contraction. -/
lemma opNorm_scaledResolvent_le_one (α : PositiveShift) :
    ‖(α : ℂ) • D.resolventOperator α‖ ≤ 1 :=
  D.contractiveResolvent.opNorm_scaledOperator_le_one α

/-- Pointwise contraction for the normalized actual resolvent. -/
lemma norm_scaledResolvent_apply_le (α : PositiveShift) (f : D.H) :
    ‖(α : ℂ) • D.resolventOperator α f‖ ≤ ‖f‖ :=
  D.contractiveResolvent.norm_scaledOperator_apply_le α f

/-- Strong large-mass normalization of the actual bounded-observable resolvent:
`α (α I - G)⁻¹ f → f` in the full-plane `L²` norm. -/
theorem tendsto_scaledResolvent_apply (f : D.H) :
    Tendsto (fun α : PositiveShift => (α : ℂ) • D.resolventOperator α f)
      atTop (nhds f) :=
  D.contractiveResolvent.tendsto_scaledOperator_apply f

/-- The core quantitative normalization estimate on the range of the resolvent
at mass `μ`. -/
lemma norm_scaledResolvent_sub_on_range_le (α μ : PositiveShift) (y : D.H) :
    ‖(α : ℂ) • D.resolventOperator α (D.resolventOperator μ y) -
        D.resolventOperator μ y‖ ≤
      ‖(μ : ℂ) • D.resolventOperator μ y - y‖ * (α : ℝ)⁻¹ := by
  have h := D.contractiveResolvent.scaledOperator_apply_sub_on_range α μ y
  change (α : ℂ) • D.resolventOperator α (D.resolventOperator μ y) -
      D.resolventOperator μ y =
    D.resolventOperator α ((μ : ℂ) • D.resolventOperator μ y - y) at h
  rw [h]
  calc
    ‖D.resolventOperator α ((μ : ℂ) • D.resolventOperator μ y - y)‖ ≤
        ‖D.resolventOperator α‖ * ‖(μ : ℂ) • D.resolventOperator μ y - y‖ :=
      (D.resolventOperator α).le_opNorm _
    _ ≤ (α : ℝ)⁻¹ * ‖(μ : ℂ) • D.resolventOperator μ y - y‖ :=
      mul_le_mul_of_nonneg_right (D.opNorm_resolventOperator_le α) (norm_nonneg _)
    _ = ‖(μ : ℂ) • D.resolventOperator μ y - y‖ * (α : ℝ)⁻¹ := mul_comm _ _

#print axioms resolventEquiv_lambda_sub_G
#print axioms resolventOperator_resolvent_identity
#print axioms denseRange_resolventOperator
#print axioms opNorm_resolventOperator_le
#print axioms resolventOperator_comp_comm
#print axioms tendsto_scaledResolvent_apply
#print axioms norm_scaledResolvent_sub_on_range_le

end
end SquareIce.InfiniteVolume.StationaryModel
