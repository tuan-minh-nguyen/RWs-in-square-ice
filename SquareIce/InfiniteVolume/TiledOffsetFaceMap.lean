import SquareIce.InfiniteVolume.OffsetEnergy
import SquareIce.InfiniteVolume.PhaseStreamDictionary

/-!
# Joint translation face map and the exact tiled offset energy

The independent grid offset is retained in the Hilbert space.  A covariant
finite-range joint field has a canonical complex `L²` representative at every
lattice point.  The four-component face map on this joint space uses the same
normalization as the full-plane face map.

For the actual tiled zero-boundary potential, its joint face-map squared norm
is exactly the sum of the two stationary forward-gradient moments. Transporting
these to arrow-only `L²` is *not* asserted: that requires a further projection
and compatibility input.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel

local instance tiledFaceOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

noncomputable section

/-- Canonical complex `L²` representative of a real covariant finite-range
joint field at a lattice point. -/
noncomputable def FiniteRangeJointField.l2 {U : Rect} (D : StationaryModel)
    (F : FiniteRangeJointField U) (x : Lattice) : Lp ℂ 2 (jointLaw D U) :=
  F.data.toLp (μ := jointLaw D U) 2 (fun H => (H x : ℂ))

lemma FiniteRangeJointField.coeFn_l2 {U : Rect} (D : StationaryModel)
    (F : FiniteRangeJointField U) (x : Lattice) :
    F.l2 D x =ᵐ[jointLaw D U] fun a => (F.data.toFun a x : ℂ) :=
  F.data.coeFn_toLp (μ := jointLaw D U) 2 _

/-- Exact stationary quadratic moment of the canonical representative. -/
theorem FiniteRangeJointField.norm_l2_sq {U : Rect} (D : StationaryModel)
    (F : FiniteRangeJointField U) (x : Lattice) :
    ‖F.l2 D x‖ ^ 2 = ∫ a, (F.data.toFun a x) ^ 2 ∂jointLaw D U := by
  let v := F.l2 D x
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards [F.coeFn_l2 D x] with a ha
  rw [ha]
  simp only [RCLike.inner_apply, Complex.conj_ofReal]
  simp [pow_two]

/-- Translation covariance of every canonical joint-field representative. -/
theorem jointTranslateLp_jointField_l2 {U : Rect} (D : StationaryModel)
    (F : FiniteRangeJointField U) (z x : Lattice) :
    jointTranslateLp D U 2 z (F.l2 D x) = F.l2 D (x + z) := by
  apply Lp.ext
  filter_upwards [coeFn_jointTranslateLp D U 2 z (F.l2 D x),
    F.coeFn_l2 D (x + z),
    (measurePreserving_jointTranslate D U z).quasiMeasurePreserving.ae
      (F.coeFn_l2 D x)] with a htrans hright hleft
  rw [htrans, hleft, hright]
  exact congrArg (fun r : ℝ => (r : ℂ)) (by
    simpa only [add_sub_cancel_right] using F.covariant z a (x + z))

/-- The literal tiled forward gradient in joint `L²`. -/
noncomputable def tiledGradientL2 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (x : Lattice) : Lp ℂ 2 (jointLaw D U) :=
  (tiledGradientJointField G U ν hν P i).l2 D x

/-- Squared joint `L²` norm of the literal tiled potential. -/
theorem norm_tiledPotentialL2_sq (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (x : Lattice) :
    ‖tiledPotentialL2 D G U ν hν P x‖ ^ 2 =
      ∫ a, (tiledPotentialValue G U ν hν P a x) ^ 2 ∂jointLaw D U :=
  (tiledPotentialJointField G U ν hν P).norm_l2_sq D x

lemma coeFn_tiledGradientL2 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (x : Lattice) :
    tiledGradientL2 D G U ν hν P i x =ᵐ[jointLaw D U] fun a =>
      (tiledGradientValue G U ν hν P i a x : ℂ) :=
  (tiledGradientJointField G U ν hν P i).coeFn_l2 D x

/-- The squared norm is the literal tiled-gradient moment. -/
theorem norm_tiledGradientL2_sq (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (x : Lattice) :
    ‖tiledGradientL2 D G U ν hν P i x‖ ^ 2 =
      ∫ a, (tiledGradientValue G U ν hν P i a x) ^ 2 ∂jointLaw D U :=
  (tiledGradientJointField G U ν hν P i).norm_l2_sq D x

/-- Translation on the independent environment/offset space, as a bounded
operator with the same lattice action as the joint fields. -/
noncomputable def jointTranslateL (D : StationaryModel) (U : Rect)
    (z : Lattice) : Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  (jointTranslateLp D U 2 z).toContinuousLinearMap

lemma coeFn_jointTranslateL (D : StationaryModel) (U : Rect)
    (z : Lattice) (v : Lp ℂ 2 (jointLaw D U)) :
    jointTranslateL D U z v =ᵐ[jointLaw D U] fun a => v (jointTranslate U z a) :=
  coeFn_jointTranslateLp D U 2 z v

@[simp] lemma norm_jointTranslateL (D : StationaryModel) (U : Rect)
    (z : Lattice) (v : Lp ℂ 2 (jointLaw D U)) :
    ‖jointTranslateL D U z v‖ = ‖v‖ :=
  (jointTranslateLp D U 2 z).norm_map v

lemma jointTranslateL_comp (D : StationaryModel) (U : Rect) (z w : Lattice) :
    (jointTranslateL D U z).comp (jointTranslateL D U w) =
      jointTranslateL D U (z + w) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  change (jointTranslateL D U z (jointTranslateL D U w v)) =ᵐ[jointLaw D U]
    jointTranslateL D U (z + w) v
  filter_upwards [coeFn_jointTranslateL D U z (jointTranslateL D U w v),
    coeFn_jointTranslateL D U (z + w) v,
    (measurePreserving_jointTranslate D U z).quasiMeasurePreserving.ae
      (coeFn_jointTranslateL D U w v)] with a hcomp hsum hw
  rw [hcomp, hw, hsum]
  exact congrArg v (by
    rw [← jointTranslate_add U w z, add_comm])

/-- Nearest-neighbor difference on joint `L²`. -/
noncomputable def jointDifference (D : StationaryModel) (U : Rect)
    (z : Lattice) : Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  jointTranslateL D U z - ContinuousLinearMap.id ℂ _

/-- The same four normalized components as `StationaryModel.faceMap`, now on
joint `L²`. -/
noncomputable def jointComponent (D : StationaryModel) (U : Rect) :
    Fin 4 → Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  ![((SquareIce.Stream.faceScale : ℂ) • jointDifference D U (step 0)),
    ((SquareIce.Stream.faceScale : ℂ) •
      (jointTranslateL D U (step 0)).comp (jointDifference D U (step 1))),
    (-(SquareIce.Stream.faceScale : ℂ) •
      (jointTranslateL D U (step 1)).comp (jointDifference D U (step 0))),
    (-(SquareIce.Stream.faceScale : ℂ) • jointDifference D U (step 1))]

noncomputable def jointFaceMap (D : StationaryModel) (U : Rect) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ]
      PiLp 2 (fun _ : Fin 4 => Lp ℂ 2 (jointLaw D U)) :=
  (PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Fin 4 => Lp ℂ 2 (jointLaw D U))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (jointComponent D U))

@[simp] lemma jointFaceMap_apply (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) (k : Fin 4) :
    jointFaceMap D U v k = jointComponent D U k v := rfl

lemma complex_norm_faceScale :
    ‖(SquareIce.Stream.faceScale : ℂ)‖ = SquareIce.Stream.faceScale := by
  rw [Complex.norm_real, Real.norm_of_nonneg]
  unfold SquareIce.Stream.faceScale
  positivity

/-- Exact joint face-gradient normalization: two translated copies of each
forward difference, each with weight `faceScale² = 1/2`. -/
theorem jointFaceMap_norm_sq (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) :
    ‖jointFaceMap D U v‖ ^ 2 =
      ‖jointDifference D U (step 0) v‖ ^ 2 +
        ‖jointDifference D U (step 1) v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
  simp only [jointFaceMap_apply, jointComponent, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, smul_apply, neg_smul,
    ContinuousLinearMap.comp_apply, neg_apply, norm_neg, norm_smul,
    complex_norm_faceScale, norm_jointTranslateL]
  have hs := SquareIce.Stream.faceScale_sq
  change _ = ‖jointDifference D U (step 0) v‖ ^ 2 +
    ‖jointDifference D U (step 1) v‖ ^ 2
  nlinarith

/-- A forward tiled gradient is exactly the corresponding joint difference of
the tiled potential at the origin. -/
theorem jointDifference_tiledPotentialL2 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) :
    jointDifference D U (step i) (tiledPotentialL2 D G U ν hν P 0) =
      tiledGradientL2 D G U ν hν P i 0 := by
  unfold jointDifference jointTranslateL
  change jointTranslateLp D U 2 (step i) (tiledPotentialL2 D G U ν hν P 0) -
    tiledPotentialL2 D G U ν hν P 0 = _
  rw [jointTranslateLp_tiledPotentialL2]
  simp only [zero_add]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (tiledPotentialL2 D G U ν hν P (step i))
      (tiledPotentialL2 D G U ν hν P 0),
    coeFn_tiledPotentialL2 D G U ν hν P (step i),
    coeFn_tiledPotentialL2 D G U ν hν P 0,
    coeFn_tiledGradientL2 D G U ν hν P i 0] with a hsub hi h0 hg
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hi, h0, hg]
  simp [tiledPotentialComplex, tiledGradientValue]

/-- The actual tiled potential's joint massive gradient moment is exactly the
sum of its horizontal and vertical stationary forward-gradient moments. -/
theorem jointFaceMap_tiledPotential_norm_sq (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    ‖jointFaceMap D U (tiledPotentialL2 D G U ν hν P 0)‖ ^ 2 =
      (∫ a, (tiledGradientValue G U ν hν P 0 a 0) ^ 2 ∂jointLaw D U) +
        ∫ a, (tiledGradientValue G U ν hν P 1 a 0) ^ 2 ∂jointLaw D U := by
  rw [jointFaceMap_norm_sq, jointDifference_tiledPotentialL2,
    jointDifference_tiledPotentialL2, norm_tiledGradientL2_sq,
    norm_tiledGradientL2_sq]

/-- Equivalent form using the existing full rectangular offset-energy
conversion. -/
theorem integral_tiledGradient_energy_eq_jointFaceMap_norm_sq
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (fieldCellFaceData G U a 0) P)‖ ^ 2 ∂jointLaw D U) =
      ‖jointFaceMap D U (tiledPotentialL2 D G U ν hν P 0)‖ ^ 2 := by
  rw [integral_tiledGradient_energy, jointFaceMap_tiledPotential_norm_sq]

end
end SquareIce.InfiniteVolume.StationaryCellTrial

#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.FiniteRangeJointField.norm_l2_sq
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.jointTranslateLp_jointField_l2
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.norm_tiledPotentialL2_sq
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.jointTranslateL_comp
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.jointFaceMap_norm_sq
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.jointDifference_tiledPotentialL2
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.jointFaceMap_tiledPotential_norm_sq
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.integral_tiledGradient_energy_eq_jointFaceMap_norm_sq
