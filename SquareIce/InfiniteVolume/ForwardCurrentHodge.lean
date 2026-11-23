import SquareIce.InfiniteVolume.ScaledStreamResidual
import SquareIce.InfiniteVolume.TiledOffsetFaceMap

/-!
# Two-forward-current Hodge representation

A two-component forward lattice current is not definitionally a four-component
face current.  This file gives the exact conversion.  The inverse `faceScale`
coefficients are essential: they make the adjoint face map the ordinary sum of
backward differences, and their squares produce the displayed factor two.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial

noncomputable section

variable (D : StationaryModel)

/-- Pack a two-forward current into the four oriented components of `faceMap`.
The signs in positions zero and three are the ones dual to the two forward
gradient differences. -/
noncomputable def forwardCurrent (Z0 Z1 : D.H) :
    PiLp 2 (fun _ : Fin 4 => D.H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 => D.H)).symm
    ![(SquareIce.Stream.faceScale : ℂ)⁻¹ • Z0, 0, 0,
      -(SquareIce.Stream.faceScale : ℂ)⁻¹ • Z1]

@[simp] lemma forwardCurrent_apply (Z0 Z1 : D.H) (k : Fin 4) :
    forwardCurrent D Z0 Z1 k =
      (![(SquareIce.Stream.faceScale : ℂ)⁻¹ • Z0, 0, 0,
        -(SquareIce.Stream.faceScale : ℂ)⁻¹ • Z1] : Fin 4 → D.H) k := rfl

lemma faceScale_real_ne_zero : SquareIce.Stream.faceScale ≠ 0 := by
  intro h
  have hs := SquareIce.Stream.faceScale_sq
  rw [h] at hs
  norm_num at hs

lemma faceScale_real_inv_sq :
    (SquareIce.Stream.faceScale⁻¹) ^ 2 = 2 := by
  have hs := SquareIce.Stream.faceScale_sq
  have hn := faceScale_real_ne_zero
  field_simp [hn]
  nlinarith

/-- The norm cost of the oriented packing is exactly two, with no Cauchy or
triangle inequality involved. -/
theorem norm_forwardCurrent_sq (Z0 Z1 : D.H) :
    ‖forwardCurrent D Z0 Z1‖ ^ 2 = 2 * (‖Z0‖ ^ 2 + ‖Z1‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
  simp only [forwardCurrent_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, norm_zero, norm_neg,
    norm_smul, norm_inv, complex_norm_faceScale, mul_pow]
  norm_num
  rw [← inv_pow, faceScale_real_inv_sq]
  ring

lemma adjoint_component_zero :
    (D.component 0)† =
      (SquareIce.Stream.faceScale : ℂ) • D.difference (-step 0) := by
  change ((SquareIce.Stream.faceScale : ℂ) • D.difference (step 0))† = _
  rw [map_smulₛₗ, D.adjoint_difference]
  simp

lemma adjoint_component_three :
    (D.component 3)† =
      -(SquareIce.Stream.faceScale : ℂ) • D.difference (-step 1) := by
  change (-(SquareIce.Stream.faceScale : ℂ) • D.difference (step 1))† = _
  rw [map_smulₛₗ, D.adjoint_difference]
  simp

/-- The divergence represented by the oriented packing. -/
noncomputable def forwardDivergence (Z0 Z1 : D.H) : D.H :=
  ((D.faceMap)†) (forwardCurrent D Z0 Z1)

/-- Exact adjoint/divergence identity.  No mass or ellipticity is used. -/
theorem forwardDivergence_eq (Z0 Z1 : D.H) :
    forwardDivergence D Z0 Z1 =
      D.difference (-step 0) Z0 + D.difference (-step 1) Z1 := by
  unfold forwardDivergence
  rw [D.adjoint_faceMap, Fin.sum_univ_four]
  simp only [forwardCurrent_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, map_zero, add_zero,
    adjoint_component_zero, adjoint_component_three,
    smul_apply, map_smul, smul_smul]
  have hs : (SquareIce.Stream.faceScale : ℂ) ≠ 0 := faceScale_nonzero
  rw [show (SquareIce.Stream.faceScale : ℂ)⁻¹ *
      (SquareIce.Stream.faceScale : ℂ) = 1 from inv_mul_cancel₀ hs]
  rw [show -(SquareIce.Stream.faceScale : ℂ)⁻¹ *
      -(SquareIce.Stream.faceScale : ℂ) = 1 by field_simp]
  module

/-- Dual divergence estimate in two-forward-current coordinates. -/
theorem scaledStreamDualEnergy_forwardDivergence_le
    {nu m : ℝ} (hnu : 0 < nu) (hm : 0 < m) (Z0 Z1 : D.H) :
    D.scaledStreamDualEnergy hnu.le hm (forwardDivergence D Z0 Z1) ≤
      (2 * (‖Z0‖ ^ 2 + ‖Z1‖ ^ 2)) / nu := by
  unfold forwardDivergence
  calc
    _ ≤ ‖forwardCurrent D Z0 Z1‖ ^ 2 / nu :=
      D.scaledStreamDualEnergy_adjoint_faceMap_le hnu hm _
    _ = _ := by rw [norm_forwardCurrent_sq]

/-- Exact scaled-generator residual gate for a two-forward physical residual
current.  The coefficient `8 * nu` is the literal composition of the cell
parallelogram constant and the oriented Hodge packing norm; it is not an
unidentified geometric constant. -/
theorem two_scaled_hMinusEnergy_actualResidual_le_of_forwardCurrent
    {nu lambda : ℝ} (hnu : 0 < nu) (hlambda : 0 < lambda)
    (xi : Axis → ℝ) (u w Z0 Z1 : D.H)
    (hdecomp : D.scaledStreamResidual (2 * lambda) nu xi u =
        ((2 * lambda : ℝ) : ℂ) • u +
          ((nu : ℂ) • forwardDivergence D Z0 Z1 + w)) :
    2 * (D.dissipativeSkewPair.scaleSymmetric nu hnu.le).hMinusEnergy hlambda
        ((D.dissipativeSkewPair.scaleSymmetric nu hnu.le).minus lambda u -
          D.driftXi xi) ≤
      2 * (2 * lambda) * ‖u‖ ^ 2 +
        8 * nu * (‖Z0‖ ^ 2 + ‖Z1‖ ^ 2) +
        4 * D.scaledStreamDualEnergy hnu.le
          (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda) w := by
  have h := D.two_scaled_hMinusEnergy_actualResidual_le_of_decomposition
    hnu hlambda xi u w (forwardCurrent D Z0 Z1) hdecomp
  rw [norm_forwardCurrent_sq] at h
  nlinarith

end
end SquareIce.InfiniteVolume.StationaryModel

#print axioms SquareIce.InfiniteVolume.StationaryModel.norm_forwardCurrent_sq
#print axioms SquareIce.InfiniteVolume.StationaryModel.forwardDivergence_eq
#print axioms SquareIce.InfiniteVolume.StationaryModel.scaledStreamDualEnergy_forwardDivergence_le
#print axioms SquareIce.InfiniteVolume.StationaryModel.two_scaled_hMinusEnergy_actualResidual_le_of_forwardCurrent
