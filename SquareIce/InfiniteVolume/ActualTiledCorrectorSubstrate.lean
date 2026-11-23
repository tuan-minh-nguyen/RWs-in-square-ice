import SquareIce.InfiniteVolume.StationaryStreamEstimates
import SquareIce.InfiniteVolume.FluxGluingResidual
import SquareIce.InfiniteVolume.TiledResidualEnergy
import SquareIce.InfiniteVolume.TiledOffsetFaceMap
import SquareIce.InfiniteVolume.ScaledResponseGate
import SquareIce.InfiniteVolume.TiledMinimizerFluxBalance
import SquareIce.InfiniteVolume.TiledResidualArrowBridgeConstruction

/-!
# Checked substrate for the actual tiled residual decomposition

The five sections below are the locally rebuilt stream-dictionary and
finite-cutoff tiled-corrector modules used by `ActualTiledResidualHdecomp`.
The integrated `TiledMinimizerFluxBalance` supplies flux solenoidality directly.
-/



-- ==== StreamRawCorrector ==== --


open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

/-- Ordinary backward divergence of a two-forward real lattice current. -/
def backwardDivergence (F : Axis → Lattice → ℝ) (x : Lattice) : ℝ :=
  F 0 (x - step 0) - F 0 x + (F 1 (x - step 1) - F 1 x)

/-- The raw forward-gradient current of a real vertex field. -/
def forwardGradient (u : Lattice → ℝ) (i : Axis) (x : Lattice) : ℝ :=
  u (x + step i) - u x

/-- The expanded diagonal stream at the origin, without stationarity or boundedness. -/
def rawDiagonalStream (H u : Lattice → ℝ) : ℝ :=
  H 0 * (u (step 1) - u (step 0)) +
    H (-step 1) * (u (step 0) - u (-step 1)) -
    H (-step 0) * (u (step 1) - u (-step 0)) -
    H (-step 0 - step 1) * (u (-step 0) - u (-step 1))

/-- The backward divergence of the literal two-forward stream current is the
literal diagonal stream, with no constant or factor-two adjustment. -/
theorem backwardDivergence_fullStreamData_forwardGradient (H u : Lattice → ℝ) :
    backwardDivergence (fun i x => fullStreamData H (forwardGradient u) i x) 0 =
      rawDiagonalStream H u := by
  simp only [backwardDivergence, fullStreamData, fullFaceA, fullFaceB,
    forwardGradient, rawDiagonalStream]
  simp [step]
  ring

/-- Stream current of a constant forward-gradient datum. -/
def datumStream (H : Lattice → ℝ) (xi : Axis → ℝ) (i : Axis) (x : Lattice) : ℝ :=
  fullStreamData H (fun j _ => xi j) i x

/-- Height formula for the constant-datum stream divergence at the origin. -/
def rawHeightForcing (H : Lattice → ℝ) (xi : Axis → ℝ) : ℝ :=
  (xi 0 + xi 1) * (H (-step 1) - H (-step 0)) +
    (xi 0 - xi 1) * (H (-step 0 - step 1) - H 0)

/-- The constant datum is retained, with both axes and exactly the forcing sign. -/
theorem backwardDivergence_datumStream (H : Lattice → ℝ) (xi : Axis → ℝ) :
    backwardDivergence (fun i x => datumStream H xi i x) 0 =
      rawHeightForcing H xi := by
  simp only [backwardDivergence, datumStream, fullStreamData,
    fullFaceA, fullFaceB, rawHeightForcing]
  simp [step]
  ring

/-- Complex version of the literal four-face stream current. -/
def fullFaceAC (F : Axis → Lattice → ℂ) (x : Lattice) : ℂ :=
  (F 0 x + F 0 (x + step 1)) / 2

def fullFaceBC (F : Axis → Lattice → ℂ) (x : Lattice) : ℂ :=
  (F 1 x + F 1 (x + step 0)) / 2

def fullStreamDataC (H : Lattice → ℂ) (F : Axis → Lattice → ℂ)
    (i : Axis) (x : Lattice) : ℂ :=
  match i with
  | 0 => -(H x * fullFaceBC F x + H (x - step 1) * fullFaceBC F (x - step 1))
  | 1 => H (x - step 0) * fullFaceAC F (x - step 0) + H x * fullFaceAC F x

def backwardDivergenceC (F : Axis → Lattice → ℂ) (x : Lattice) : ℂ :=
  F 0 (x - step 0) - F 0 x + (F 1 (x - step 1) - F 1 x)

def forwardGradientC (u : Lattice → ℂ) (i : Axis) (x : Lattice) : ℂ :=
  u (x + step i) - u x

def rawDiagonalStreamC (H u : Lattice → ℂ) : ℂ :=
  H 0 * (u (step 1) - u (step 0)) +
    H (-step 1) * (u (step 0) - u (-step 1)) -
    H (-step 0) * (u (step 1) - u (-step 0)) -
    H (-step 0 - step 1) * (u (-step 0) - u (-step 1))

theorem backwardDivergenceC_fullStreamDataC_forwardGradientC
    (H u : Lattice → ℂ) :
    backwardDivergenceC (fun i x => fullStreamDataC H (forwardGradientC u) i x) 0 =
      rawDiagonalStreamC H u := by
  simp only [backwardDivergenceC, fullStreamDataC, fullFaceAC, fullFaceBC,
    forwardGradientC, rawDiagonalStreamC]
  simp [step]
  ring

def rawHeightForcingC (H : Lattice → ℂ) (xi : Axis → ℝ) : ℂ :=
  ((xi 0 + xi 1 : ℝ) : ℂ) * (H (-step 1) - H (-step 0)) +
    ((xi 0 - xi 1 : ℝ) : ℂ) * (H (-step 0 - step 1) - H 0)

def datumStreamC (H : Lattice → ℂ) (xi : Axis → ℝ)
    (i : Axis) (x : Lattice) : ℂ :=
  fullStreamDataC H (fun j _ => (xi j : ℂ)) i x

theorem backwardDivergenceC_datumStreamC (H : Lattice → ℂ) (xi : Axis → ℝ) :
    backwardDivergenceC (fun i x => datumStreamC H xi i x) 0 =
      rawHeightForcingC H xi := by
  simp only [backwardDivergenceC, datumStreamC, fullStreamDataC,
    fullFaceAC, fullFaceBC, rawHeightForcingC]
  simp [step]
  ring

namespace StationaryModel

variable (D : SquareIce.InfiniteVolume.StationaryModel)

/-- The actual full-height stream is exactly the backward divergence of the
literal full-minimizer stream current applied to the translated corrector. -/
theorem coeFn_fullStream_eq_rawDiagonalStreamC (v : D.H) :
    D.fullStream v =ᵐ[D.π] fun ω =>
      rawDiagonalStreamC (fun x => (normalizedHeight ω x : ℂ))
        (fun x => v (SquareIce.translate x ω)) := by
  filter_upwards [D.coeFn_fullStream v] with ω hω
  rw [hω]
  have ha00 := (normalizedHeight_rep ω 0).1
  have ha10 := (normalizedHeight_rep ω 0).2
  have ha1m := (normalizedHeight_rep ω (-step 1)).2
  have ha0m := (normalizedHeight_rep ω (-step 0)).1
  have ha00C : (ω.omega1 0 : ℂ) =
      (normalizedHeight ω 0 : ℂ) - normalizedHeight ω (0 - step 1) := by
    exact_mod_cast ha00
  have ha10C : (ω.omega2 0 : ℂ) =
      (normalizedHeight ω (0 - step 0) : ℂ) - normalizedHeight ω 0 := by
    exact_mod_cast ha10
  have ha1mC : (ω.omega2 (-step 1) : ℂ) =
      (normalizedHeight ω (-step 1 - step 0) : ℂ) - normalizedHeight ω (-step 1) := by
    exact_mod_cast ha1m
  have ha0mC : (ω.omega1 (-step 0) : ℂ) =
      (normalizedHeight ω (-step 0) : ℂ) - normalizedHeight ω (-step 0 - step 1) := by
    exact_mod_cast ha0m
  simp only [rawDiagonalStreamC, arrow_zero, arrow_one]
  rw [ha00C, ha10C, ha1mC, ha0mC]
  have hzero : normalizedHeight ω 0 = 0 := normalizedHeight_zero ω
  simp [step, hzero]
  ring_nf

/-- The actual full-height forcing is exactly the constant-datum current
 divergence, including both axes and the original signs. -/
theorem coeFn_fullForcing_eq_rawHeightForcingC (xi : Axis → ℝ) :
    D.fullForcing xi =ᵐ[D.π] fun ω =>
      rawHeightForcingC (fun x => (normalizedHeight ω x : ℂ)) xi := by
  filter_upwards [D.coeFn_fullForcing xi] with ω hω
  rw [hω]
  unfold rawHeightForcingC forcingFunction heightStepX heightStepY
  push_cast
  have hzero : normalizedHeight ω 0 = 0 := normalizedHeight_zero ω
  simp [step, hzero]
  exact Or.inl hzero

end StationaryModel

#print axioms backwardDivergence_fullStreamData_forwardGradient
#print axioms backwardDivergence_datumStream
#print axioms backwardDivergenceC_fullStreamDataC_forwardGradientC
#print axioms backwardDivergenceC_datumStreamC
#print axioms StationaryModel.coeFn_fullStream_eq_rawDiagonalStreamC
#print axioms StationaryModel.coeFn_fullForcing_eq_rawHeightForcingC

end
end SquareIce.InfiniteVolume.StationaryCellTrial


-- ==== FiniteCutoffStream ==== --


open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

namespace StationaryModel.StreamEstimates

variable (D : SquareIce.InfiniteVolume.StationaryModel)

lemma coeFn_streamDplus (v : D.H) :
    streamDplusLp D 2 v =ᵐ[D.π] fun ω =>
      v (translate (step 0 + step 1) ω) - v ω := by
  change (D.translateL (step 0 + step 1) - ContinuousLinearMap.id ℂ D.H) v =ᵐ[D.π] _
  filter_upwards [Lp.coeFn_sub (D.translateL (step 0 + step 1) v) v,
    D.coeFn_translateL (step 0 + step 1) v] with ω hsub htrans
  change (D.translateL (step 0 + step 1) v - v) ω = _
  rw [hsub]
  simp only [Pi.sub_apply, ContinuousLinearMap.id_apply, htrans]

lemma coeFn_streamDminus (v : D.H) :
    streamDminusLp D 2 v =ᵐ[D.π] fun ω =>
      v (translate (step 1) ω) - v (translate (step 0) ω) := by
  change (D.translateL (step 1) - D.translateL (step 0)) v =ᵐ[D.π] _
  filter_upwards [Lp.coeFn_sub (D.translateL (step 1) v) (D.translateL (step 0) v),
    D.coeFn_translateL (step 1) v, D.coeFn_translateL (step 0) v] with ω hsub h1 h0
  change (D.translateL (step 1) v - D.translateL (step 0) v) ω = _
  rw [hsub]
  simp only [Pi.sub_apply, h1, h0]

/-- Expanded pointwise representative of the bounded stationary stream. -/
theorem coeFn_streamOperator (psi : StreamBoundedFace D) (v : D.H) :
    streamOperator D psi v =ᵐ[D.π] fun ω =>
      rawDiagonalStreamC (fun x => psi.toFun (translate x ω))
        (fun x => v (translate x ω)) := by
  let A := D.mulL (psi.toLp ∞) (streamDplusLp D 2 v)
  let B := D.mulL (psi.toLp ∞) (streamDminusLp D 2 v)
  rw [streamOperator, adjoint_streamDplus, adjoint_streamDminus]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply]
  change D.translateL (-step 1) A - D.translateL (-step 0) A -
    (D.translateL (-(step 0 + step 1)) B - B) =ᵐ[D.π] _
  have hA : A =ᵐ[D.π] fun ω => psi.toFun ω * (streamDplusLp D 2 v ω) := by
    filter_upwards [D.coeFn_mulL (psi.toLp ∞) (streamDplusLp D 2 v),
      psi.coeFn_toLp ∞] with ω hmul hψ
    rw [hmul, hψ]
    rfl
  have hB : B =ᵐ[D.π] fun ω => psi.toFun ω * (streamDminusLp D 2 v ω) := by
    filter_upwards [D.coeFn_mulL (psi.toLp ∞) (streamDminusLp D 2 v),
      psi.coeFn_toLp ∞] with ω hmul hψ
    rw [hmul, hψ]
    rfl
  filter_upwards [
    Lp.coeFn_sub (D.translateL (-step 1) A - D.translateL (-step 0) A)
      (D.translateL (-(step 0 + step 1)) B - B),
    Lp.coeFn_sub (D.translateL (-step 1) A) (D.translateL (-step 0) A),
    Lp.coeFn_sub (D.translateL (-(step 0 + step 1)) B) B,
    D.coeFn_translateL (-step 1) A, D.coeFn_translateL (-step 0) A,
    D.coeFn_translateL (-(step 0 + step 1)) B,
    D.ae_translate (-step 1) hA, D.ae_translate (-step 0) hA,
    D.ae_translate (-(step 0 + step 1)) hB, hA, hB,
    D.ae_translate (-step 1) (coeFn_streamDplus D v),
    D.ae_translate (-step 0) (coeFn_streamDplus D v),
    D.ae_translate (-(step 0 + step 1)) (coeFn_streamDminus D v),
    coeFn_streamDplus D v, coeFn_streamDminus D v]
    with ω hout hleft hright htA1 htA0 htB hA1 hA0 hBt hAz hBz
      hdp1 hdp0 hdmt hdp hdm
  rw [hout]
  simp only [Pi.sub_apply]
  rw [hleft, hright]
  simp only [Pi.sub_apply]
  rw [htA1, htA0, htB, hA1, hA0, hBt, hBz,
    hdp1, hdp0, hdmt, hdm]
  simp only [translate_translate]
  have hz1 : step 0 + step 1 + -step 1 = step 0 := by abel
  have hz0 : step 0 + step 1 + -step 0 = step 1 := by abel
  have hzm1 : step 1 + -(step 0 + step 1) = -step 0 := by abel
  have hzm0 : step 0 + -(step 0 + step 1) = -step 1 := by abel
  rw [hz1, hz0, hzm1, hzm0]
  unfold rawDiagonalStreamC
  change _ = _
  push_cast
  simp only [translate_zero]
  ring

/-- A covariant finite-range field determines a bounded face observable. -/
noncomputable def cutoffFace (E : FiniteRangeFaceField) : StreamBoundedFace D where
  toFun ω := E.data.toFun ω 0
  measurable_toFun := E.data.measurable_comp (fun H => H 0)
  bound := Classical.choose (E.data.bound_comp (fun H : Lattice → ℝ => H 0))
  norm_le ω := Classical.choose_spec (E.data.bound_comp (fun H : Lattice → ℝ => H 0)) ω

@[simp] lemma cutoffFace_apply (E : FiniteRangeFaceField) (ω : Environment) :
    (cutoffFace D E).toFun ω = E.data.toFun ω 0 := rfl

@[simp] lemma cutoffFace_translate (E : FiniteRangeFaceField) (ω : Environment)
    (x : Lattice) :
    (cutoffFace D E).toFun (translate x ω) = E.data.toFun ω x := by
  simpa using E.covariant x ω 0

/-- The bounded stream associated to a finite-range field is the divergence of
its literal full-stream current, with no additional factor. -/
theorem coeFn_streamOperator_cutoffFace (E : FiniteRangeFaceField) (v : D.H) :
    streamOperator D (cutoffFace D E) v =ᵐ[D.π] fun ω =>
      rawDiagonalStreamC (fun x => (E.data.toFun ω x : ℂ))
        (fun x => v (translate x ω)) := by
  filter_upwards [coeFn_streamOperator D (cutoffFace D E) v] with ω hω
  rw [hω]
  unfold rawDiagonalStreamC
  simp only [cutoffFace_translate]


end StationaryModel.StreamEstimates

#print axioms StationaryModel.StreamEstimates.coeFn_streamDplus
#print axioms StationaryModel.StreamEstimates.coeFn_streamDminus
#print axioms StationaryModel.StreamEstimates.coeFn_streamOperator
#print axioms StationaryModel.StreamEstimates.coeFn_streamOperator_cutoffFace

end
end SquareIce.InfiniteVolume.StationaryCellTrial


-- ==== TiledCorrectorBase ==== --


/-!
# Joint-space scaled corrector equation for the literal tiled trial

The minimizing field is `F = p + ∇u`, not just `∇u`. This module keeps that
datum, the physical flux, and the residual current separate. All stream
currents below are the literal `fullStreamData` of the finite-range input field.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel

noncomputable section

/-- The full minimizing gradient as an environment/offset observable. -/
def tiledMinimizingValue (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  tiledGradientData U ν hν P (G.data.toFun a.1) i a.2 x

/-- The literal stream current of the full minimizing gradient. -/
def tiledStreamCurrentValue (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  fullStreamData (G.data.toFun a.1)
    (fun j y => tiledGradientData U ν hν P (G.data.toFun a.1) j a.2 y) i x

lemma tiledMinimizingValue_translate (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (z x : Lattice) (a : Environment × GridOffset U) :
    tiledMinimizingValue G U ν hν P i (jointTranslate U z a) (x - z) =
      tiledMinimizingValue G U ν hν P i a x := by
  have hoffset : (jointTranslate U z a).2 = a.2 - offsetCast U z := by
    rcases a with ⟨ω, θ⟩
    rfl
  have hdata : cellFaceData U (a.2 - offsetCast U z) (x - z)
      (G.data.toFun (translate z a.1)) =
      cellFaceData U a.2 x (G.data.toFun a.1) :=
    fieldCellFaceData_translate G U z x a
  unfold tiledMinimizingValue
  rw [show (jointTranslate U z a).1 = translate z a.1 from rfl, hoffset]
  fin_cases i
  · change tiledGradientData U ν hν P (G.data.toFun (translate z a.1)) 0
      (a.2 - offsetCast U z) (x - z) =
      tiledGradientData U ν hν P (G.data.toFun a.1) 0 a.2 x
    rw [tiledGradientData_horizontal_current,
      tiledGradientData_horizontal_current, gridHEdge_translate]
    exact congrArg (fun g => localGradient U ν hν g P
      (Sum.inl (gridHEdge U a.2 x))) hdata
  · change tiledGradientData U ν hν P (G.data.toFun (translate z a.1)) 1
      (a.2 - offsetCast U z) (x - z) =
      tiledGradientData U ν hν P (G.data.toFun a.1) 1 a.2 x
    rw [tiledGradientData_vertical_current,
      tiledGradientData_vertical_current, gridVEdge_translate]
    exact congrArg (fun g => localGradient U ν hν g P
      (Sum.inr (gridVEdge U a.2 x))) hdata

/-- Covariance of the literal stream current follows from the defect-free
physical residual identity; no expanded-height algebraic proxy is used. -/
lemma tiledStreamCurrentValue_translate (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (z x : Lattice) (a : Environment × GridOffset U) :
    tiledStreamCurrentValue G U ν hν P i (jointTranslate U z a) (x - z) =
      tiledStreamCurrentValue G U ν hν P i a x := by
  have hleft := tiled_fullStream_residual U ν hν P
    (G.data.toFun (jointTranslate U z a).1) i (jointTranslate U z a).2 (x - z)
  have hright := tiled_fullStream_residual U ν hν P
    (G.data.toFun a.1) i a.2 x
  rw [← tiledResidualZData_eq] at hleft hright
  change ν * tiledMinimizingValue G U ν hν P i (jointTranslate U z a) (x - z) +
      tiledStreamCurrentValue G U ν hν P i (jointTranslate U z a) (x - z) -
      tiledFluxValue G U ν hν P i (jointTranslate U z a) (x - z) =
    ν * tiledResidualZValue G U ν hν P i (jointTranslate U z a) (x - z) at hleft
  change ν * tiledMinimizingValue G U ν hν P i a x +
      tiledStreamCurrentValue G U ν hν P i a x -
      tiledFluxValue G U ν hν P i a x =
    ν * tiledResidualZValue G U ν hν P i a x at hright
  rw [tiledMinimizingValue_translate, tiledFluxValue_translate,
    tiledResidualZValue_translate] at hleft
  linear_combination hleft - hright

/-- The full minimizing field, with exact joint covariance. -/
def tiledMinimizingJointField (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) : FiniteRangeJointField U where
  data := (fieldOffsetMap G U).map (fun Hθ x =>
    tiledGradientData U ν hν P Hθ.1 i Hθ.2 x)
  covariant := by
    intro z a x
    exact tiledMinimizingValue_translate G U ν hν P i z x a

/-- The literal stream current, with exact joint covariance. -/
def tiledStreamCurrentJointField (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) : FiniteRangeJointField U where
  data := (fieldOffsetMap G U).map (fun Hθ x =>
    fullStreamData Hθ.1
      (fun j y => tiledGradientData U ν hν P Hθ.1 j Hθ.2 y) i x)
  covariant := by
    intro z a x
    exact tiledStreamCurrentValue_translate G U ν hν P i z x a

/-- The boundary-weighted physical flux as a covariant joint field. -/
def tiledFluxJointField (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) : FiniteRangeJointField U where
  data := (fieldOffsetMap G U).map (fun Hθ x =>
    tiledFluxData U ν hν P i Hθ.1 Hθ.2 x)
  covariant := by
    intro z a x
    exact tiledFluxValue_translate G U ν hν P i z x a

lemma tiledMinimizingJointField_toFun (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Environment × GridOffset U) (x : Lattice) :
    (tiledMinimizingJointField G U ν hν P i).data.toFun a x =
      tiledMinimizingValue G U ν hν P i a x := rfl

lemma tiledStreamCurrentJointField_toFun (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Environment × GridOffset U) (x : Lattice) :
    (tiledStreamCurrentJointField G U ν hν P i).data.toFun a x =
      tiledStreamCurrentValue G U ν hν P i a x := rfl

lemma tiledFluxJointField_toFun (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Environment × GridOffset U) (x : Lattice) :
    (tiledFluxJointField G U ν hν P i).data.toFun a x =
      tiledFluxValue G U ν hν P i a x := rfl

lemma cellHEdgePoint_gridHEdge_zero (U : Rect) (θ : GridOffset U) :
    cellHEdgePoint U θ (gridHEdge U θ 0) = 0 := by
  exact cellAnchor_add_localFaceCoordinate U θ 0

lemma cellVEdgePoint_gridVEdge_zero (U : Rect) (θ : GridOffset U) :
    cellVEdgePoint U θ (gridVEdge U θ 0) = 0 := by
  exact cellAnchor_add_localFaceCoordinate U θ 0

/-- At the origin the full minimizing field is literally the prescribed
constant datum plus the forward gradient of the tiled potential. -/
theorem tiledMinimizingValue_zero_eq_datum_add_gradient
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (a : Environment × GridOffset U) :
    tiledMinimizingValue G U ν hν P i a 0 =
      (WithLp.fst P).ofLp i + tiledGradientValue G U ν hν P i a 0 := by
  fin_cases i
  · change tiledGradientData U ν hν P (G.data.toFun a.1) 0 a.2 0 = _
    rw [tiledGradientData_horizontal_current]
    let e := gridHEdge U a.2 0
    have hpot := tiledGradient_cellHEdgePoint G U ν hν P a e
    have he : cellHEdgePoint U a.2 e = 0 :=
      cellHEdgePoint_gridHEdge_zero U a.2
    rw [he] at hpot
    change cellGradientData U ν hν P (G.data.toFun a.1) a.2 0 (Sum.inl e) =
      (WithLp.fst P).ofLp 0 + tiledGradientValue G U ν hν P 0 a 0
    rw [hpot]
    have hdecomp := congrFun (gradient_localPotential U ν hν
      (fieldCellFaceData G U a 0) P) (Sum.inl e)
    exact hdecomp
  · change tiledGradientData U ν hν P (G.data.toFun a.1) 1 a.2 0 = _
    rw [tiledGradientData_vertical_current]
    let e := gridVEdge U a.2 0
    have hpot := tiledGradient_cellVEdgePoint G U ν hν P a e
    have he : cellVEdgePoint U a.2 e = 0 :=
      cellVEdgePoint_gridVEdge_zero U a.2
    rw [he] at hpot
    change cellGradientData U ν hν P (G.data.toFun a.1) a.2 0 (Sum.inr e) =
      (WithLp.fst P).ofLp 1 + tiledGradientValue G U ν hν P 1 a 0
    rw [hpot]
    have hdecomp := congrFun (gradient_localPotential U ν hν
      (fieldCellFaceData G U a 0) P) (Sum.inr e)
    exact hdecomp

/-- Covariance promotes the origin decomposition to every lattice point. -/
theorem tiledMinimizingValue_eq_datum_add_gradient
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (a : Environment × GridOffset U) (x : Lattice) :
    tiledMinimizingValue G U ν hν P i a x =
      (WithLp.fst P).ofLp i + tiledGradientValue G U ν hν P i a x := by
  have h := tiledMinimizingValue_zero_eq_datum_add_gradient G U ν hν P i
    (jointTranslate U x a)
  have hF := tiledMinimizingValue_translate G U ν hν P i x x a
  have hg := tiledGradientValue_translate G U ν hν P i x x a
  simp only [sub_self] at hF hg
  rw [hF, hg] at h
  exact h

/-- Ordinary backward divergence of a two-forward lattice current. -/
def currentDivergenceData (F : Axis → Lattice → ℝ) (x : Lattice) : ℝ :=
  F 0 (x - step 0) - F 0 x + (F 1 (x - step 1) - F 1 x)

/-- Backward divergence of an environment/offset-dependent current. -/
def currentDivergenceValue {U : Rect}
    (F : Axis → (Environment × GridOffset U) → Lattice → ℝ)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  currentDivergenceData (fun i => F i a) x

/-- The exact equation `ν∇*z = ∇*((νI+K_G)F-J)`. -/
theorem tiled_residual_divergence (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) :
    ν * currentDivergenceValue (tiledResidualZValue G U ν hν P) a x =
      ν * currentDivergenceValue (tiledMinimizingValue G U ν hν P) a x +
        currentDivergenceValue (tiledStreamCurrentValue G U ν hν P) a x -
        currentDivergenceValue (tiledFluxValue G U ν hν P) a x := by
  have h0 := tiled_fullStream_residual U ν hν P (G.data.toFun a.1) 0 a.2 x
  have h0' := tiled_fullStream_residual U ν hν P (G.data.toFun a.1) 0 a.2
    (x - step 0)
  have h1 := tiled_fullStream_residual U ν hν P (G.data.toFun a.1) 1 a.2 x
  have h1' := tiled_fullStream_residual U ν hν P (G.data.toFun a.1) 1 a.2
    (x - step 1)
  rw [← tiledResidualZData_eq] at h0 h0' h1 h1'
  change ν * tiledMinimizingValue G U ν hν P 0 a x +
      tiledStreamCurrentValue G U ν hν P 0 a x -
      tiledFluxValue G U ν hν P 0 a x =
    ν * tiledResidualZValue G U ν hν P 0 a x at h0
  change ν * tiledMinimizingValue G U ν hν P 0 a (x - step 0) +
      tiledStreamCurrentValue G U ν hν P 0 a (x - step 0) -
      tiledFluxValue G U ν hν P 0 a (x - step 0) =
    ν * tiledResidualZValue G U ν hν P 0 a (x - step 0) at h0'
  change ν * tiledMinimizingValue G U ν hν P 1 a x +
      tiledStreamCurrentValue G U ν hν P 1 a x -
      tiledFluxValue G U ν hν P 1 a x =
    ν * tiledResidualZValue G U ν hν P 1 a x at h1
  change ν * tiledMinimizingValue G U ν hν P 1 a (x - step 1) +
      tiledStreamCurrentValue G U ν hν P 1 a (x - step 1) -
      tiledFluxValue G U ν hν P 1 a (x - step 1) =
    ν * tiledResidualZValue G U ν hν P 1 a (x - step 1) at h1'
  unfold currentDivergenceValue currentDivergenceData
  linear_combination h0 - h0' + h1 - h1'

/-- The constant datum has zero backward divergence, so divergence of the full
minimizing field is precisely the corrector's symmetric second difference. -/
theorem tiledMinimizing_divergence (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) :
    currentDivergenceValue (tiledMinimizingValue G U ν hν P) a x =
      currentDivergenceValue (tiledGradientValue G U ν hν P) a x := by
  unfold currentDivergenceValue currentDivergenceData
  dsimp only
  rw [tiledMinimizingValue_eq_datum_add_gradient,
    tiledMinimizingValue_eq_datum_add_gradient,
    tiledMinimizingValue_eq_datum_add_gradient,
    tiledMinimizingValue_eq_datum_add_gradient]
  ring

/-- Stream current of the constant datum, with an arbitrary raw height field. -/
def tiledDatumStreamCurrentValue (H : Lattice → ℝ) (P : Datum2)
    (i : Axis) (x : Lattice) : ℝ :=
  fullStreamData H (fun j _ => (WithLp.fst P).ofLp j) i x

/-- Stream current of only the tiled corrector gradient. -/
def tiledCorrectorStreamCurrentValue (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (H : Lattice → ℝ) (i : Axis)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  fullStreamData H (fun j y => tiledGradientValue G U ν hν P j a y) i x

lemma fullStreamData_add (H : Lattice → ℝ) (F K : Axis → Lattice → ℝ)
    (i : Axis) (x : Lattice) :
    fullStreamData H (fun j y => F j y + K j y) i x =
      fullStreamData H F i x + fullStreamData H K i x := by
  fin_cases i <;> simp only [fullStreamData, fullFaceA, fullFaceB] <;> ring

/-- The literal stream of `F=p+∇u` splits into its datum and corrector parts. -/
theorem tiledStreamCurrentValue_eq_datum_add_corrector
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (a : Environment × GridOffset U) (x : Lattice) :
    tiledStreamCurrentValue G U ν hν P i a x =
      tiledDatumStreamCurrentValue (G.data.toFun a.1) P i x +
        tiledCorrectorStreamCurrentValue G U ν hν P (G.data.toFun a.1) i a x := by
  unfold tiledStreamCurrentValue tiledDatumStreamCurrentValue
    tiledCorrectorStreamCurrentValue
  rw [show (fun j y => tiledGradientData U ν hν P (G.data.toFun a.1) j a.2 y) =
      (fun j y => (WithLp.fst P).ofLp j +
        tiledGradientValue G U ν hν P j a y) from by
    funext j y
    exact tiledMinimizingValue_eq_datum_add_gradient G U ν hν P j a y]
  exact fullStreamData_add (G.data.toFun a.1)
    (fun j _ => (WithLp.fst P).ofLp j)
    (fun j y => tiledGradientValue G U ν hν P j a y) i x

/-- The omitted current is exactly the full-minus-truncated stream applied to
both the constant datum and the genuine tiled corrector gradient. -/
def tiledOmittedStreamCurrentValue (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (H : Lattice → ℝ) (i : Axis)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  (tiledCorrectorStreamCurrentValue G U ν hν P H i a x -
      tiledCorrectorStreamCurrentValue G U ν hν P (G.data.toFun a.1) i a x) +
    (tiledDatumStreamCurrentValue H P i x -
      tiledDatumStreamCurrentValue (G.data.toFun a.1) P i x)

local instance correctorRepairNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance correctorRepairNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

theorem tiledFluxData_divergence (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) :
    currentDivergenceData (fun i => tiledFluxData U ν hν P i H θ) x = 0 := by
  exact MinimizerDivergence.tiledFluxData_divergence U ν hν P H θ x


/-- The truncated massive stream residual of the actual tiled trial. -/
def tiledTruncatedScaledCorrectorValue (G : FiniteRangeFaceField) (U : Rect)
    (m ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  m * tiledPotentialValue G U ν hν P a x +
    ν * currentDivergenceValue (tiledGradientValue G U ν hν P) a x +
    currentDivergenceValue
      (tiledCorrectorStreamCurrentValue G U ν hν P (G.data.toFun a.1)) a x +
    currentDivergenceValue (fun i a x =>
      tiledDatumStreamCurrentValue (G.data.toFun a.1) P i x) a x

/-- The same expression with the full height `H` replacing the cell cutoff. -/
def tiledFullScaledCorrectorValue (G : FiniteRangeFaceField) (U : Rect)
    (m ν : ℝ) (hν : 0 < ν) (P : Datum2) (H : Lattice → ℝ)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  m * tiledPotentialValue G U ν hν P a x +
    ν * currentDivergenceValue (tiledGradientValue G U ν hν P) a x +
    currentDivergenceValue (tiledCorrectorStreamCurrentValue G U ν hν P H) a x +
    currentDivergenceValue (fun i _ x => tiledDatumStreamCurrentValue H P i x) a x

/-- Exact truncated corrector equation, conditional only on the named geometric
fact that the boundary-glued physical flux is solenoidal. -/
theorem tiled_truncatedScaledCorrector_eq
    (G : FiniteRangeFaceField) (U : Rect) (m ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (x : Lattice) :
    tiledTruncatedScaledCorrectorValue G U m ν hν P a x =
      m * tiledPotentialValue G U ν hν P a x +
        ν * currentDivergenceValue (tiledResidualZValue G U ν hν P) a x := by
  have hres := tiled_residual_divergence G U ν hν P a x
  have hflux : currentDivergenceValue (tiledFluxValue G U ν hν P) a x = 0 :=
    tiledFluxData_divergence U ν hν P (G.data.toFun a.1) a.2 x
  rw [tiledMinimizing_divergence, hflux, sub_zero] at hres
  have hstream : currentDivergenceValue (tiledStreamCurrentValue G U ν hν P) a x =
      currentDivergenceValue (fun i a => tiledDatumStreamCurrentValue (G.data.toFun a.1) P i) a x +
        currentDivergenceValue
          (tiledCorrectorStreamCurrentValue G U ν hν P (G.data.toFun a.1)) a x := by
    unfold currentDivergenceValue currentDivergenceData
    dsimp only
    rw [tiledStreamCurrentValue_eq_datum_add_corrector,
      tiledStreamCurrentValue_eq_datum_add_corrector,
      tiledStreamCurrentValue_eq_datum_add_corrector,
      tiledStreamCurrentValue_eq_datum_add_corrector]
    ring
  rw [hstream] at hres
  unfold tiledTruncatedScaledCorrectorValue
  linear_combination -hres

/-- **Full scaled corrector equation with named omitted stream.**  The omitted
term is not an arbitrary remainder: it is the divergence of the exact
full-minus-cutoff current on the constant datum and the tiled corrector. -/
theorem tiled_fullScaledCorrector_eq
    (G : FiniteRangeFaceField) (U : Rect) (m ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ)
    (a : Environment × GridOffset U) (x : Lattice) :
    tiledFullScaledCorrectorValue G U m ν hν P H a x =
      m * tiledPotentialValue G U ν hν P a x +
        ν * currentDivergenceValue (tiledResidualZValue G U ν hν P) a x +
        currentDivergenceValue (tiledOmittedStreamCurrentValue G U ν hν P H) a x := by
  have h := tiled_truncatedScaledCorrector_eq G U m ν hν P a x
  unfold tiledFullScaledCorrectorValue tiledOmittedStreamCurrentValue
    currentDivergenceValue currentDivergenceData
  unfold tiledTruncatedScaledCorrectorValue currentDivergenceValue
    currentDivergenceData at h
  dsimp only at h ⊢
  linear_combination h

/-- Backward divergence on the joint `L²` space, using only translation and
addition. -/
noncomputable def jointCurrentDivergence (D : StationaryModel) (U : Rect)
    (Z0 Z1 : Lp ℂ 2 (jointLaw D U)) : Lp ℂ 2 (jointLaw D U) :=
  jointDifference D U (-step 0) Z0 + jointDifference D U (-step 1) Z1

/-- The raw value of the same divergence for two covariant joint fields. -/
def jointFieldDivergenceValue {U : Rect} (F0 F1 : FiniteRangeJointField U)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  F0.data.toFun a (x - step 0) - F0.data.toFun a x +
    (F1.data.toFun a (x - step 1) - F1.data.toFun a x)

lemma jointCurrentDivergence_jointField_l2 (D : StationaryModel) {U : Rect}
    (F0 F1 : FiniteRangeJointField U) :
    jointCurrentDivergence D U (F0.l2 D 0) (F1.l2 D 0) =
      (F0.l2 D (-step 0) - F0.l2 D 0) +
        (F1.l2 D (-step 1) - F1.l2 D 0) := by
  unfold jointCurrentDivergence jointDifference jointTranslateL
  change (jointTranslateLp D U 2 (-step 0) (F0.l2 D 0) - F0.l2 D 0) +
    (jointTranslateLp D U 2 (-step 1) (F1.l2 D 0) - F1.l2 D 0) = _
  rw [jointTranslateLp_jointField_l2, jointTranslateLp_jointField_l2]
  simp only [zero_add]

lemma coeFn_jointCurrentDivergence_jointField_l2 (D : StationaryModel) {U : Rect}
    (F0 F1 : FiniteRangeJointField U) :
    jointCurrentDivergence D U (F0.l2 D 0) (F1.l2 D 0) =ᵐ[jointLaw D U]
      fun a => (jointFieldDivergenceValue F0 F1 a 0 : ℂ) := by
  rw [jointCurrentDivergence_jointField_l2]
  filter_upwards [Lp.coeFn_add (F0.l2 D (-step 0) - F0.l2 D 0)
      (F1.l2 D (-step 1) - F1.l2 D 0),
    Lp.coeFn_sub (F0.l2 D (-step 0)) (F0.l2 D 0),
    Lp.coeFn_sub (F1.l2 D (-step 1)) (F1.l2 D 0),
    F0.coeFn_l2 D (-step 0), F0.coeFn_l2 D 0,
    F1.coeFn_l2 D (-step 1), F1.coeFn_l2 D 0] with a hadd hsub0 hsub1
    hF0back hF0 hF1back hF1
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hsub0, hsub1]
  simp only [Pi.sub_apply]
  rw [hF0back, hF0, hF1back, hF1]
  push_cast
  simp [jointFieldDivergenceValue]

end
end SquareIce.InfiniteVolume.StationaryCellTrial


-- ==== TiledCorrectorMarginalBase ==== --


/-!
# Joint and environment-marginal scaled corrector equations

This extension uses a second covariant finite-range stream `E`.  Thus the
full-minus-cutoff current is an actual covariant joint field, not a fixed
nonstationary height substituted into the raw equation.  All equations below
are at finite upper cutoff; no unbounded full-height `L²` current is asserted.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

/-- Pair two finite-range observables on the same probability space. -/
def FiniteRangeMap.pair {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (F : FiniteRangeMap α β) (E : FiniteRangeMap α γ) : FiniteRangeMap α (β × γ) where
  toFun a := (F.toFun a, E.toFun a)
  measurable_toFun := F.measurable_toFun.prodMk E.measurable_toFun
  finite_range := by
    apply (F.finite_range.prod E.finite_range).subset
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, ⟨a, rfl⟩⟩

@[simp] lemma FiniteRangeMap.pair_toFun {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (F : FiniteRangeMap α β) (E : FiniteRangeMap α γ) (a : α) :
    (F.pair E).toFun a = (F.toFun a, E.toFun a) := rfl

/-- Translation covariance of the literal two-dimensional Riesz current. -/
lemma fullStreamData_translate (H : Lattice → ℝ) (F : Axis → Lattice → ℝ)
    (i : Axis) (z x : Lattice) :
    fullStreamData (fun y => H (y + z)) (fun j y => F j (y + z)) i (x - z) =
      fullStreamData H F i x := by
  fin_cases i <;>
    simp only [fullStreamData, fullFaceA, fullFaceB] <;>
    congr 1 <;> congr 1 <;> abel

/-- The constant-datum stream of a covariant finite-range upper stream. -/
def tiledDatumStreamJointField (E : FiniteRangeFaceField) (P : Datum2)
    (i : Axis) : FiniteRangeJointField U where
  data := (fieldOffsetMap E U).map (fun Hθ x =>
    tiledDatumStreamCurrentValue Hθ.1 P i x)
  covariant := by
    intro z a x
    change fullStreamData (E.data.toFun (translate z a.1))
      (fun j _ => (WithLp.fst P).ofLp j) i (x - z) =
        tiledDatumStreamCurrentValue (E.data.toFun a.1) P i x
    have hE : E.data.toFun (translate z a.1) =
        (fun y => E.data.toFun a.1 (y + z)) := by
      funext y
      exact E.covariant z a.1 y
    rw [hE]
    exact fullStreamData_translate (E.data.toFun a.1)
      (fun j _ => (WithLp.fst P).ofLp j) i z x

/-- The stream of the tiled corrector gradient under a possibly different
covariant finite-range upper stream. -/
def tiledCorrectorStreamJointField (G E : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) : FiniteRangeJointField U where
  data := ((tiledPotentialJointField G U ν hν P).data.pair
      (E.data.comp (Prod.fst : Environment × GridOffset U → Environment)
        measurable_fst)).map (fun uH x =>
    fullStreamData uH.2 (fun j y => uH.1 (y + step j) - uH.1 y) i x)
  covariant := by
    intro z a x
    dsimp only [FiniteRangeMap.map, FiniteRangeMap.pair, FiniteRangeMap.comp]
    change fullStreamData (E.data.toFun (translate z a.1))
      (fun j y => tiledGradientValue G U ν hν P j (jointTranslate U z a) y) i
        (x - z) = tiledCorrectorStreamCurrentValue G U ν hν P
          (E.data.toFun a.1) i a x
    have hE : E.data.toFun (translate z a.1) =
        (fun y => E.data.toFun a.1 (y + z)) := by
      funext y
      exact E.covariant z a.1 y
    rw [hE]
    have hF : (fun j y => tiledGradientValue G U ν hν P j (jointTranslate U z a) y) =
        (fun j y => tiledGradientValue G U ν hν P j a (y + z)) := by
      funext j y
      simpa only [add_sub_cancel_right] using
        tiledGradientValue_translate G U ν hν P j z (y + z) a
    rw [hF]
    exact fullStreamData_translate (E.data.toFun a.1)
      (fun j y => tiledGradientValue G U ν hν P j a y) i z x

/-- Addition of covariant joint fields, using the same finite-range pair
construction; covariance is pointwise and no measurability premise is added. -/
def FiniteRangeJointField.add {U : Rect} (F K : FiniteRangeJointField U) :
    FiniteRangeJointField U where
  data := (F.data.pair K.data).map (fun f x => f.1 x + f.2 x)
  covariant := by
    intro z a x
    dsimp only [FiniteRangeMap.map, FiniteRangeMap.pair]
    rw [F.covariant, K.covariant]

/-- Pointwise subtraction of covariant joint fields. -/
def FiniteRangeJointField.sub {U : Rect} (F K : FiniteRangeJointField U) :
    FiniteRangeJointField U where
  data := (F.data.pair K.data).map (fun f x => f.1 x - f.2 x)
  covariant := by
    intro z a x
    dsimp only [FiniteRangeMap.map, FiniteRangeMap.pair]
    rw [F.covariant, K.covariant]

@[simp] lemma FiniteRangeJointField.add_toFun {U : Rect}
    (F K : FiniteRangeJointField U) (a : Environment × GridOffset U) (x : Lattice) :
    (F.add K).data.toFun a x = F.data.toFun a x + K.data.toFun a x := rfl

@[simp] lemma FiniteRangeJointField.sub_toFun {U : Rect}
    (F K : FiniteRangeJointField U) (a : Environment × GridOffset U) (x : Lattice) :
    (F.sub K).data.toFun a x = F.data.toFun a x - K.data.toFun a x := rfl

lemma tiledDatumStreamJointField_toFun (E : FiniteRangeFaceField) (U : Rect)
    (P : Datum2) (i : Axis) (a : Environment × GridOffset U) (x : Lattice) :
    (tiledDatumStreamJointField (U := U) E P i).data.toFun a x =
      tiledDatumStreamCurrentValue (E.data.toFun a.1) P i x := rfl

lemma tiledCorrectorStreamJointField_toFun (G E : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Environment × GridOffset U) (x : Lattice) :
    (tiledCorrectorStreamJointField G E U ν hν P i).data.toFun a x =
      tiledCorrectorStreamCurrentValue G U ν hν P (E.data.toFun a.1) i a x := rfl

/-- The named omitted current is full-minus-cutoff on both the corrector and
constant datum, with covariance inherited from all four constituent fields. -/
def tiledOmittedStreamJointField (G E : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) : FiniteRangeJointField U :=
  ((tiledCorrectorStreamJointField G E U ν hν P i).sub
    (tiledCorrectorStreamJointField G G U ν hν P i)).add
  ((tiledDatumStreamJointField (U := U) E P i).sub
    (tiledDatumStreamJointField (U := U) G P i))

lemma tiledOmittedStreamJointField_toFun (G E : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Environment × GridOffset U) (x : Lattice) :
    (tiledOmittedStreamJointField G E U ν hν P i).data.toFun a x =
      tiledOmittedStreamCurrentValue G U ν hν P (E.data.toFun a.1) i a x := rfl

/-- Exact joint `L²` scaled corrector equation at finite upper cutoff `E`.
The mass term, symmetric rate, constant datum, physical residual current, and
omitted full-minus-cutoff current retain their original normalizations. -/
theorem joint_tiled_fullScaledCorrector_eq (D : StationaryModel)
    (G E : FiniteRangeFaceField) (U : Rect) (m ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    (m : ℂ) • tiledPotentialL2 D G U ν hν P 0 +
        (ν : ℂ) • jointCurrentDivergence D U
          (tiledGradientL2 D G U ν hν P 0 0)
          (tiledGradientL2 D G U ν hν P 1 0) +
      jointCurrentDivergence D U
        ((tiledCorrectorStreamJointField G E U ν hν P 0).l2 D 0)
        ((tiledCorrectorStreamJointField G E U ν hν P 1).l2 D 0) +
      jointCurrentDivergence D U
        ((tiledDatumStreamJointField (U := U) E P 0).l2 D 0)
        ((tiledDatumStreamJointField (U := U) E P 1).l2 D 0) =
    (m : ℂ) • tiledPotentialL2 D G U ν hν P 0 +
        (ν : ℂ) • jointCurrentDivergence D U
          ((tiledResidualZJointField G U ν hν P 0).l2 D 0)
          ((tiledResidualZJointField G U ν hν P 1).l2 D 0) +
      jointCurrentDivergence D U
        ((tiledOmittedStreamJointField G E U ν hν P 0).l2 D 0)
        ((tiledOmittedStreamJointField G E U ν hν P 1).l2 D 0) := by
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_add
      ((m : ℂ) • tiledPotentialL2 D G U ν hν P 0 +
        (ν : ℂ) • jointCurrentDivergence D U
          (tiledGradientL2 D G U ν hν P 0 0)
          (tiledGradientL2 D G U ν hν P 1 0) +
        jointCurrentDivergence D U
          ((tiledCorrectorStreamJointField G E U ν hν P 0).l2 D 0)
          ((tiledCorrectorStreamJointField G E U ν hν P 1).l2 D 0))
      (jointCurrentDivergence D U
        ((tiledDatumStreamJointField (U := U) E P 0).l2 D 0)
        ((tiledDatumStreamJointField (U := U) E P 1).l2 D 0)),
    Lp.coeFn_add
      ((m : ℂ) • tiledPotentialL2 D G U ν hν P 0 +
        (ν : ℂ) • jointCurrentDivergence D U
          (tiledGradientL2 D G U ν hν P 0 0)
          (tiledGradientL2 D G U ν hν P 1 0))
      (jointCurrentDivergence D U
        ((tiledCorrectorStreamJointField G E U ν hν P 0).l2 D 0)
        ((tiledCorrectorStreamJointField G E U ν hν P 1).l2 D 0)),
    Lp.coeFn_add ((m : ℂ) • tiledPotentialL2 D G U ν hν P 0)
      ((ν : ℂ) • jointCurrentDivergence D U
        (tiledGradientL2 D G U ν hν P 0 0)
        (tiledGradientL2 D G U ν hν P 1 0)),
    Lp.coeFn_add
      ((m : ℂ) • tiledPotentialL2 D G U ν hν P 0 +
        (ν : ℂ) • jointCurrentDivergence D U
          ((tiledResidualZJointField G U ν hν P 0).l2 D 0)
          ((tiledResidualZJointField G U ν hν P 1).l2 D 0))
      (jointCurrentDivergence D U
        ((tiledOmittedStreamJointField G E U ν hν P 0).l2 D 0)
        ((tiledOmittedStreamJointField G E U ν hν P 1).l2 D 0)),
    Lp.coeFn_add ((m : ℂ) • tiledPotentialL2 D G U ν hν P 0)
      ((ν : ℂ) • jointCurrentDivergence D U
        ((tiledResidualZJointField G U ν hν P 0).l2 D 0)
        ((tiledResidualZJointField G U ν hν P 1).l2 D 0)),
    Lp.coeFn_smul (m : ℂ) (tiledPotentialL2 D G U ν hν P 0),
    Lp.coeFn_smul (ν : ℂ) (jointCurrentDivergence D U
      (tiledGradientL2 D G U ν hν P 0 0)
      (tiledGradientL2 D G U ν hν P 1 0)),
    Lp.coeFn_smul (ν : ℂ) (jointCurrentDivergence D U
      ((tiledResidualZJointField G U ν hν P 0).l2 D 0)
      ((tiledResidualZJointField G U ν hν P 1).l2 D 0)),
    coeFn_tiledPotentialL2 D G U ν hν P 0,
    coeFn_jointCurrentDivergence_jointField_l2 D
      (tiledGradientJointField G U ν hν P 0)
      (tiledGradientJointField G U ν hν P 1),
    coeFn_jointCurrentDivergence_jointField_l2 D
      (tiledCorrectorStreamJointField G E U ν hν P 0)
      (tiledCorrectorStreamJointField G E U ν hν P 1),
    coeFn_jointCurrentDivergence_jointField_l2 D
      (tiledDatumStreamJointField (U := U) E P 0)
      (tiledDatumStreamJointField (U := U) E P 1),
    coeFn_jointCurrentDivergence_jointField_l2 D
      (tiledResidualZJointField G U ν hν P 0)
      (tiledResidualZJointField G U ν hν P 1),
    coeFn_jointCurrentDivergence_jointField_l2 D
      (tiledOmittedStreamJointField G E U ν hν P 0)
      (tiledOmittedStreamJointField G E U ν hν P 1)] with a hL hL0 hL1 hR hR0
      hm hmG hmZ hu hg hc hd hz ho
  rw [hL]
  simp only [Pi.add_apply]
  rw [hL0]
  simp only [Pi.add_apply]
  rw [hL1, hR]
  simp only [Pi.add_apply]
  rw [hR0]
  simp only [Pi.add_apply]
  rw [hm, hmG, hmZ]
  simp only [Pi.smul_apply, smul_eq_mul]
  simp only [tiledGradientL2]
  rw [hu, hg, hc, hd, hz, ho]
  simp only [jointFieldDivergenceValue, tiledGradientJointField_toFun,
    tiledCorrectorStreamJointField_toFun,
    tiledDatumStreamJointField_toFun, tiledResidualZJointField_toFun,
    tiledOmittedStreamJointField_toFun]
  have h := congrArg (fun r : ℝ => (r : ℂ))
    (tiled_fullScaledCorrector_eq G U m ν hν P (E.data.toFun a.1) a 0)
  unfold tiledFullScaledCorrectorValue currentDivergenceValue currentDivergenceData at h
  dsimp only at h
  push_cast at h
  push_cast
  simpa only [tiledPotentialComplex] using h

namespace TiledResidualArrowBridge

variable {D : StationaryModel} {G : FiniteRangeFaceField} {U : Rect}
  {ν : ℝ} {hν : 0 < ν} {Q : Datum2}
  (B : TiledResidualArrowBridge D G U ν hν Q)

/-- Environment-marginal value at the origin of any covariant joint field. -/
noncomputable def projectJointField (F : FiniteRangeJointField U) : D.H :=
  B.projection (F.l2 D 0)

/-- The arrow projection converts the ordinary backward joint divergence to the
exact `forwardDivergence` used by `ScaledResponseGate`. -/
theorem projection_jointCurrentDivergence (Z0 Z1 : Lp ℂ 2 (jointLaw D U)) :
    B.projection (jointCurrentDivergence D U Z0 Z1) =
      forwardDivergence D (B.projection Z0) (B.projection Z1) := by
  rw [forwardDivergence_eq]
  simp [jointCurrentDivergence, jointDifference, StationaryModel.difference,
    B.commute_translate]

/-- Covariant-field form of the same divergence conversion. -/
theorem projection_jointCurrentDivergence_jointField (F0 F1 : FiniteRangeJointField U) :
    B.projection (jointCurrentDivergence D U (F0.l2 D 0) (F1.l2 D 0)) =
      forwardDivergence D (B.projectJointField F0) (B.projectJointField F1) := by
  exact B.projection_jointCurrentDivergence (F0.l2 D 0) (F1.l2 D 0)

end TiledResidualArrowBridge

/-- The forward two-current divergence is exactly the adjoint face gram, with
its established `faceScale` normalization. -/
theorem forwardDivergence_forward_differences (D : StationaryModel) (u : D.H) :
    forwardDivergence D (D.difference (step 0) u) (D.difference (step 1) u) =
      ((D.faceMap)†.comp D.faceMap) u := by
  rw [forwardDivergence_eq, D.faceMap_adjoint_comp_eq_neg_two_explicitSymmetric]
  simp only [ContinuousLinearMap.comp_apply, smul_apply]
  unfold StationaryModel.explicitSymmetric StationaryModel.difference
  rw [Fin.sum_univ_two]
  simp only [sum_apply, sub_apply, add_apply, ContinuousLinearMap.id_apply,
    smul_sub, smul_add, map_sub, map_add, map_smul]
  simp_rw [D.translateL_apply_translateL]
  simp only [neg_add_cancel, D.translateL_zero, ContinuousLinearMap.id_apply]
  simp only [ContinuousLinearMap.smul_apply, smul_smul,
    ContinuousLinearMap.id_apply]
  norm_num
  module

/-- Environment-marginal form of the full scaled corrector equation.  No
compatibility beyond the already existing arrow bridge is assumed. -/
theorem environmentMarginal_tiled_fullScaledCorrector_eq
    {D : StationaryModel} {G : FiniteRangeFaceField} {U : Rect}
    {ν : ℝ} {hν : 0 < ν} {P : Datum2}
    (B : TiledResidualArrowBridge D G U ν hν P)
    (E : FiniteRangeFaceField) (m : ℝ) :
    (m : ℂ) • B.trial +
        (ν : ℂ) • forwardDivergence D
          (D.difference (step 0) B.trial) (D.difference (step 1) B.trial) +
      forwardDivergence D
        (B.projectJointField (tiledCorrectorStreamJointField G E U ν hν P 0))
        (B.projectJointField (tiledCorrectorStreamJointField G E U ν hν P 1)) +
      forwardDivergence D
        (B.projectJointField (tiledDatumStreamJointField (U := U) E P 0))
        (B.projectJointField (tiledDatumStreamJointField (U := U) E P 1)) =
    (m : ℂ) • B.trial +
        (ν : ℂ) • forwardDivergence D B.residualZero B.residualOne +
      forwardDivergence D
        (B.projectJointField (tiledOmittedStreamJointField G E U ν hν P 0))
        (B.projectJointField (tiledOmittedStreamJointField G E U ν hν P 1)) := by
  have h := congrArg (fun v : Lp ℂ 2 (jointLaw D U) => B.projection v)
    (joint_tiled_fullScaledCorrector_eq D G E U m ν hν P)
  simp only [map_add, map_smul, tiledGradientL2,
    B.projection_jointCurrentDivergence_jointField, B.trial_eq] at h
  have hg0 : B.projectJointField (tiledGradientJointField G U ν hν P 0) =
      D.difference (step 0) B.trial := B.projection_tiledGradient 0
  have hg1 : B.projectJointField (tiledGradientJointField G U ν hν P 1) =
      D.difference (step 1) B.trial := B.projection_tiledGradient 1
  have hz0 : B.projectJointField (tiledResidualZJointField G U ν hν P 0) =
      B.residualZero := B.residual_zero_eq
  have hz1 : B.projectJointField (tiledResidualZJointField G U ν hν P 1) =
      B.residualOne := B.residual_one_eq
  rw [hg0, hg1, hz0, hz1] at h
  exact h

namespace TiledResidualArrowBridge

variable {D : StationaryModel} {G : FiniteRangeFaceField} {U : Rect}
  {ν : ℝ} {hν : 0 < ν} {Q : Datum2}
  (B : TiledResidualArrowBridge D G U ν hν Q)

/-- The exact strong remainder for `ScaledResponseGate`.  Its first term is
the projected full-minus-cutoff current, including both datum and corrector.
The parenthesized term is the literal stream-dictionary defect: full actual
stream plus forcing minus the projected upper-stream current divergences. -/
noncomputable def tiledStrongOmittedStream (E : FiniteRangeFaceField)
    (xi : Axis → ℝ) : D.H :=
  forwardDivergence D
      (B.projectJointField (tiledOmittedStreamJointField G E U ν hν Q 0))
      (B.projectJointField (tiledOmittedStreamJointField G E U ν hν Q 1)) +
    (D.fullStream B.trial + D.fullForcing xi -
      (forwardDivergence D
        (B.projectJointField (tiledCorrectorStreamJointField G E U ν hν Q 0))
        (B.projectJointField (tiledCorrectorStreamJointField G E U ν hν Q 1)) +
      forwardDivergence D
        (B.projectJointField (tiledDatumStreamJointField (U := U) E Q 0))
        (B.projectJointField (tiledDatumStreamJointField (U := U) E Q 1))))

/-- **Actual scaled corrector decomposition.**  This is obtained from the
literal defect-free tiled residual equation, not from a premise asserting the
conclusion.  Physical residual currents and the factor-two mass convention are
unchanged. -/
theorem scaledStreamResidual_hdecomp (E : FiniteRangeFaceField)
    (m : ℝ) (xi : Axis → ℝ) :
    D.scaledStreamResidual m ν xi B.trial =
      (m : ℂ) • B.trial +
        ((ν : ℂ) • forwardDivergence D B.residualZero B.residualOne +
          B.tiledStrongOmittedStream E xi) := by
  have h := environmentMarginal_tiled_fullScaledCorrector_eq B E m
  rw [forwardDivergence_forward_differences] at h
  simp only [ContinuousLinearMap.comp_apply] at h
  unfold scaledStreamResidual scaledStreamMassiveOperator tiledStrongOmittedStream
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply]
  linear_combination (norm := module) h

/-- The precise remaining identification needed by `ScaledResponseGate`: the
already explicit strong remainder must equal the named strong
`streamOperator` term.  No part of the tiled equation remains as a premise. -/
theorem scaledStreamResidual_hdecomp_of_strongOmittedStream_eq
    (E : FiniteRangeFaceField) (lambda : ℝ) (xi : Axis → ℝ)
    (psi : StreamBoundedFace D) (u4 : Lp ℂ 4 D.π)
    (hstrong : B.tiledStrongOmittedStream E xi =
      streamOperator D psi (fourToTwo D u4)) :
    D.scaledStreamResidual (2 * lambda) ν xi B.trial =
      ((2 * lambda : ℝ) : ℂ) • B.trial +
        ((ν : ℂ) • forwardDivergence D B.residualZero B.residualOne +
          streamOperator D psi (fourToTwo D u4)) := by
  rw [B.scaledStreamResidual_hdecomp E (2 * lambda) xi, hstrong]

end TiledResidualArrowBridge

/-- Specialization to the concrete environment-marginal (offset-fiber average)
bridge. -/
theorem environmentMarginalBridge_scaledStreamResidual_hdecomp
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (E : FiniteRangeFaceField)
    (m : ℝ) (xi : Axis → ℝ) :
    D.scaledStreamResidual m ν xi (environmentMarginalBridge D G U ν hν P).trial =
      (m : ℂ) • (environmentMarginalBridge D G U ν hν P).trial +
        ((ν : ℂ) • forwardDivergence D
          (environmentMarginalBridge D G U ν hν P).residualZero
          (environmentMarginalBridge D G U ν hν P).residualOne +
          (environmentMarginalBridge D G U ν hν P).tiledStrongOmittedStream E xi) := by
  exact (environmentMarginalBridge D G U ν hν P).scaledStreamResidual_hdecomp E m xi

end
end SquareIce.InfiniteVolume.StationaryCellTrial


-- ==== ActualCutoffDictionary ==== --


open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial.StationaryModel

noncomputable section

local instance actualDictionaryNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance actualDictionaryNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance actualDictionaryOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Translated values of the concrete environment-marginal tiled trial. -/
theorem coeFn_environmentMarginalBridge_trial_translate
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (z : Lattice) :
    ∀ᵐ ω ∂D.π, (environmentMarginalBridge D G U ν hν P).trial (translate z ω) =
      ∫ θ, tiledPotentialComplex G U ν hν P (ω, θ) z ∂offsetLaw U := by
  have hvec : D.translateL z (environmentMarginalBridge D G U ν hν P).trial =
      offsetMarginal D U (tiledPotentialL2 D G U ν hν P z) := by
    change D.translateL z (offsetMarginal D U
      (tiledPotentialL2 D G U ν hν P 0)) = _
    rw [← offsetMarginal_commute_translate]
    change offsetMarginal D U (jointTranslateLp D U 2 z
      (tiledPotentialL2 D G U ν hν P 0)) = _
    rw [jointTranslateLp_tiledPotentialL2]
    simp
  have hoff : D.translateL z (environmentMarginalBridge D G U ν hν P).trial =ᵐ[D.π]
      fun ω => ∫ θ, tiledPotentialComplex G U ν hν P (ω, θ) z ∂offsetLaw U := by
    rw [hvec]
    exact coeFn_offsetMarginal_of_ae D U (coeFn_tiledPotentialL2 D G U ν hν P z)
  filter_upwards [D.coeFn_translateL z
      (environmentMarginalBridge D G U ν hν P).trial, hoff] with ω htrans hoffω
  rw [← htrans]
  exact hoffω

/-- Casting the raw diagonal stream from real to complex scalars. -/
theorem ofReal_rawDiagonalStream (H u : Lattice → ℝ) :
    (rawDiagonalStream H u : ℂ) = rawDiagonalStreamC
      (fun x => (H x : ℂ)) (fun x => (u x : ℂ)) := by
  simp only [rawDiagonalStream, rawDiagonalStreamC, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul]

/-- The literal projected corrector-current divergence is the diagonal stream
of the offset-dependent tiled potential. -/
theorem tiledCorrectorStream_jointDivergence_eq_raw
    (G E : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) :
    (jointFieldDivergenceValue (tiledCorrectorStreamJointField G E U ν hν P 0)
      (tiledCorrectorStreamJointField G E U ν hν P 1) a 0 : ℂ) =
      rawDiagonalStreamC (fun x => (E.data.toFun a.1 x : ℂ))
        (fun x => tiledPotentialComplex G U ν hν P a x) := by
  have h := congrArg (fun r : ℝ => (r : ℂ))
    (backwardDivergence_fullStreamData_forwardGradient (E.data.toFun a.1)
      (tiledPotentialValue G U ν hν P a))
  rw [ofReal_rawDiagonalStream] at h
  exact h

/-- The environment marginal of the upper-stream corrector current is exactly
its bounded stream operator on the actual offset-averaged trial. -/
theorem environmentMarginal_correctorStream_eq_streamOperator
    (D : StationaryModel) (G E : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    let B := environmentMarginalBridge D G U ν hν P
    forwardDivergence D
      (B.projectJointField (tiledCorrectorStreamJointField G E U ν hν P 0))
      (B.projectJointField (tiledCorrectorStreamJointField G E U ν hν P 1)) =
      streamOperator D (cutoffFace D E) B.trial := by
  let B := environmentMarginalBridge D G U ν hν P
  dsimp only
  rw [← B.projection_jointCurrentDivergence_jointField]
  change offsetMarginal D U (jointCurrentDivergence D U
    ((tiledCorrectorStreamJointField G E U ν hν P 0).l2 D 0)
    ((tiledCorrectorStreamJointField G E U ν hν P 1).l2 D 0)) = _
  apply Lp.ext
  filter_upwards [
    coeFn_offsetMarginal_of_ae D U (coeFn_jointCurrentDivergence_jointField_l2 D
      (tiledCorrectorStreamJointField G E U ν hν P 0)
      (tiledCorrectorStreamJointField G E U ν hν P 1)),
    coeFn_streamOperator_cutoffFace D E B.trial,
    coeFn_environmentMarginalBridge_trial_translate D G U ν hν P (step 0),
    coeFn_environmentMarginalBridge_trial_translate D G U ν hν P (step 1),
    coeFn_environmentMarginalBridge_trial_translate D G U ν hν P (-step 0),
    coeFn_environmentMarginalBridge_trial_translate D G U ν hν P (-step 1)]
    with ω hleft hright ht0 ht1 htn0 htn1
  rw [hleft, hright]
  simp_rw [tiledCorrectorStream_jointDivergence_eq_raw]
  change _ = rawDiagonalStreamC (fun x => (E.data.toFun ω x : ℂ))
    (fun x => (environmentMarginalBridge D G U ν hν P).trial (translate x ω))
  simp only [rawDiagonalStreamC]
  rw [ht0, ht1, htn0, htn1]
  rw [integral_sub MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite,
    integral_sub MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite,
    integral_add MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite]
  simp only [integral_const_mul]
  simp only [integral_sub MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite]


/-- Casting the raw constant-datum forcing from real to complex scalars. -/
theorem ofReal_rawHeightForcing (H : Lattice → ℝ) (xi : Axis → ℝ) :
    (rawHeightForcing H xi : ℂ) = rawHeightForcingC (fun x => (H x : ℂ)) xi := by
  simp only [rawHeightForcing, rawHeightForcingC, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul]

/-- The datum-current divergence is the raw height forcing with the prescribed
pair on both axes. -/
theorem tiledDatumStream_jointDivergence_eq_raw
    (E : FiniteRangeFaceField) (U : Rect) (P : Datum2)
    (a : Environment × GridOffset U) :
    (jointFieldDivergenceValue (tiledDatumStreamJointField (U := U) E P 0)
      (tiledDatumStreamJointField (U := U) E P 1) a 0 : ℂ) =
      rawHeightForcingC (fun x => (E.data.toFun a.1 x : ℂ))
        (fun i => (WithLp.fst P).ofLp i) := by
  have h := congrArg (fun r : ℝ => (r : ℂ))
    (backwardDivergence_datumStream (E.data.toFun a.1)
      (fun i => (WithLp.fst P).ofLp i))
  rw [ofReal_rawHeightForcing] at h
  exact h

/-- Bounded full-plane forcing associated to a covariant finite-range field. -/
noncomputable def cutoffForcing (D : StationaryModel) (E : FiniteRangeFaceField)
    (xi : Axis → ℝ) : D.H :=
  E.data.toLp (μ := D.π) 2 (fun H => rawHeightForcingC (fun x => (H x : ℂ)) xi)

lemma coeFn_cutoffForcing (D : StationaryModel) (E : FiniteRangeFaceField)
    (xi : Axis → ℝ) :
    cutoffForcing D E xi =ᵐ[D.π] fun ω =>
      rawHeightForcingC (fun x => (E.data.toFun ω x : ℂ)) xi := by
  exact E.data.coeFn_toLp (μ := D.π) 2 _

/-- Environment marginal of the datum current, with no corrector substituted
for the constant part. -/
theorem environmentMarginal_datumStream_eq_cutoffForcing
    (D : StationaryModel) (G E : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    let B := environmentMarginalBridge D G U ν hν P
    forwardDivergence D
      (B.projectJointField (tiledDatumStreamJointField (U := U) E P 0))
      (B.projectJointField (tiledDatumStreamJointField (U := U) E P 1)) =
      cutoffForcing D E (fun i => (WithLp.fst P).ofLp i) := by
  let B := environmentMarginalBridge D G U ν hν P
  dsimp only
  rw [← B.projection_jointCurrentDivergence_jointField]
  change offsetMarginal D U (jointCurrentDivergence D U
    ((tiledDatumStreamJointField (U := U) E P 0).l2 D 0)
    ((tiledDatumStreamJointField (U := U) E P 1).l2 D 0)) = _
  apply Lp.ext
  filter_upwards [
    coeFn_offsetMarginal_of_ae D U (coeFn_jointCurrentDivergence_jointField_l2 D
      (tiledDatumStreamJointField (U := U) E P 0)
      (tiledDatumStreamJointField (U := U) E P 1)),
    coeFn_cutoffForcing D E (fun i => (WithLp.fst P).ofLp i)] with ω hleft hright
  rw [hleft, hright]
  simp_rw [tiledDatumStream_jointDivergence_eq_raw]
  simp


lemma jointFieldDivergenceValue_add {U : Rect}
    (F0 F1 K0 K1 : FiniteRangeJointField U)
    (a : Environment × GridOffset U) (x : Lattice) :
    jointFieldDivergenceValue (F0.add K0) (F1.add K1) a x =
      jointFieldDivergenceValue F0 F1 a x + jointFieldDivergenceValue K0 K1 a x := by
  simp only [jointFieldDivergenceValue, FiniteRangeJointField.add_toFun]
  ring

lemma jointFieldDivergenceValue_sub {U : Rect}
    (F0 F1 K0 K1 : FiniteRangeJointField U)
    (a : Environment × GridOffset U) (x : Lattice) :
    jointFieldDivergenceValue (F0.sub K0) (F1.sub K1) a x =
      jointFieldDivergenceValue F0 F1 a x - jointFieldDivergenceValue K0 K1 a x := by
  simp only [jointFieldDivergenceValue, FiniteRangeJointField.sub_toFun]
  ring

/-- The omitted two-current has the explicit corrector-stream and datum-forcing
components, with the same signs as the tiled trial equation. -/
theorem tiledOmittedStream_jointDivergence_eq_raw
    (G E : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) :
    (jointFieldDivergenceValue (tiledOmittedStreamJointField G E U ν hν P 0)
      (tiledOmittedStreamJointField G E U ν hν P 1) a 0 : ℂ) =
      (rawDiagonalStreamC (fun x => (E.data.toFun a.1 x : ℂ))
          (fun x => tiledPotentialComplex G U ν hν P a x) -
        rawDiagonalStreamC (fun x => (G.data.toFun a.1 x : ℂ))
          (fun x => tiledPotentialComplex G U ν hν P a x)) +
      (rawHeightForcingC (fun x => (E.data.toFun a.1 x : ℂ))
          (fun i => (WithLp.fst P).ofLp i) -
        rawHeightForcingC (fun x => (G.data.toFun a.1 x : ℂ))
          (fun i => (WithLp.fst P).ofLp i)) := by
  have hE := tiledCorrectorStream_jointDivergence_eq_raw G E U ν hν P a
  have hG := tiledCorrectorStream_jointDivergence_eq_raw G G U ν hν P a
  have hdE := tiledDatumStream_jointDivergence_eq_raw E U P a
  have hdG := tiledDatumStream_jointDivergence_eq_raw G U P a
  unfold tiledOmittedStreamJointField
  simp only [jointFieldDivergenceValue_add, jointFieldDivergenceValue_sub]
  push_cast
  rw [hE, hG, hdE, hdG]

/-- Finite-offset integration commutes with the raw diagonal stream. -/
theorem integral_rawDiagonalStream (U : Rect) (H : Lattice → ℂ)
    (u : GridOffset U → Lattice → ℂ) :
    (∫ θ, rawDiagonalStreamC H (u θ) ∂offsetLaw U) =
      rawDiagonalStreamC H (fun x => ∫ θ, u θ x ∂offsetLaw U) := by
  simp only [rawDiagonalStreamC]
  rw [integral_sub MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite,
    integral_sub MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite,
    integral_add MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite]
  simp only [integral_const_mul]
  simp only [integral_sub MeasureTheory.Integrable.of_finite
    MeasureTheory.Integrable.of_finite]

/-- The projected omitted current is the difference of the two bounded
corrector streams and the two datum forcings. -/
theorem environmentMarginal_omittedStream_eq
    (D : StationaryModel) (G E : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    let B := environmentMarginalBridge D G U ν hν P
    forwardDivergence D
      (B.projectJointField (tiledOmittedStreamJointField G E U ν hν P 0))
      (B.projectJointField (tiledOmittedStreamJointField G E U ν hν P 1)) =
      (streamOperator D (cutoffFace D E) B.trial -
        streamOperator D (cutoffFace D G) B.trial) +
      (cutoffForcing D E (fun i => (WithLp.fst P).ofLp i) -
        cutoffForcing D G (fun i => (WithLp.fst P).ofLp i)) := by
  let B := environmentMarginalBridge D G U ν hν P
  dsimp only
  rw [← B.projection_jointCurrentDivergence_jointField]
  change offsetMarginal D U (jointCurrentDivergence D U
    ((tiledOmittedStreamJointField G E U ν hν P 0).l2 D 0)
    ((tiledOmittedStreamJointField G E U ν hν P 1).l2 D 0)) = _
  apply Lp.ext
  filter_upwards [
    coeFn_offsetMarginal_of_ae D U (coeFn_jointCurrentDivergence_jointField_l2 D
      (tiledOmittedStreamJointField G E U ν hν P 0)
      (tiledOmittedStreamJointField G E U ν hν P 1)),
    coeFn_streamOperator_cutoffFace D E B.trial,
    coeFn_streamOperator_cutoffFace D G B.trial,
    coeFn_cutoffForcing D E (fun i => (WithLp.fst P).ofLp i),
    coeFn_cutoffForcing D G (fun i => (WithLp.fst P).ofLp i),
    Lp.coeFn_add (streamOperator D (cutoffFace D E) B.trial -
        streamOperator D (cutoffFace D G) B.trial)
      (cutoffForcing D E (fun i => (WithLp.fst P).ofLp i) -
        cutoffForcing D G (fun i => (WithLp.fst P).ofLp i)),
    Lp.coeFn_sub (streamOperator D (cutoffFace D E) B.trial)
      (streamOperator D (cutoffFace D G) B.trial),
    Lp.coeFn_sub (cutoffForcing D E (fun i => (WithLp.fst P).ofLp i))
      (cutoffForcing D G (fun i => (WithLp.fst P).ofLp i)),
    coeFn_environmentMarginalBridge_trial_translate D G U ν hν P (step 0),
    coeFn_environmentMarginalBridge_trial_translate D G U ν hν P (step 1),
    coeFn_environmentMarginalBridge_trial_translate D G U ν hν P (-step 0),
    coeFn_environmentMarginalBridge_trial_translate D G U ν hν P (-step 1)]
    with ω hleft hE hG hfE hfG hadd hs hfd ht0 ht1 htn0 htn1
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hs, hfd]
  simp only [Pi.sub_apply]
  rw [hleft, hE, hG, hfE, hfG]
  simp_rw [tiledOmittedStream_jointDivergence_eq_raw]
  rw [integral_add MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite,
    integral_sub MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite,
    integral_sub MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite]
  simp only [integral_rawDiagonalStream]
  simp
  change (rawDiagonalStreamC (fun x => (E.data.toFun ω x : ℂ))
      (fun x => ∫ θ, tiledPotentialComplex G U ν hν P (ω, θ) x ∂offsetLaw U) -
    rawDiagonalStreamC (fun x => (G.data.toFun ω x : ℂ))
      (fun x => ∫ θ, tiledPotentialComplex G U ν hν P (ω, θ) x ∂offsetLaw U)) = _
  rw [show B.trial = (environmentMarginalBridge D G U ν hν P).trial from rfl]
  simp only [rawDiagonalStreamC]
  rw [ht0, ht1, htn0, htn1]


/-- The old compound omitted remainder is exactly the actual full-height
operator minus the cell-cutoff operator, with the datum forcing retained. -/
theorem environmentMarginal_tiledStrongOmittedStream_eq_actual_sub_cutoff
    (D : StationaryModel) (G E : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (xi : Axis → ℝ) :
    let B := environmentMarginalBridge D G U ν hν P
    B.tiledStrongOmittedStream E xi =
      (D.fullStream B.trial - streamOperator D (cutoffFace D G) B.trial) +
        (D.fullForcing xi -
          cutoffForcing D G (fun i => (WithLp.fst P).ofLp i)) := by
  let B := environmentMarginalBridge D G U ν hν P
  dsimp only
  unfold TiledResidualArrowBridge.tiledStrongOmittedStream
  rw [environmentMarginal_omittedStream_eq D G E U ν hν P,
    environmentMarginal_correctorStream_eq_streamOperator D G E U ν hν P,
    environmentMarginal_datumStream_eq_cutoffForcing D G E U ν hν P]
  change ((streamOperator D (cutoffFace D E)
      (environmentMarginalBridge D G U ν hν P).trial -
    streamOperator D (cutoffFace D G)
      (environmentMarginalBridge D G U ν hν P).trial) + _) + _ = _
  abel

/-- **Exact actual-minus-cutoff scaled corrector equation.**  The omitted
remainder is no longer a definition containing an unidentified dictionary
defect: it is the explicit full-minus-cutoff stream plus full-minus-cutoff
forcing.  In particular the constant datum has its own forcing term; it is not
silently absorbed into a `streamOperator` on a constant potential. -/
theorem environmentMarginalBridge_scaledStreamResidual_actual_cutoff
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (m : ℝ) (xi : Axis → ℝ) :
    D.scaledStreamResidual m ν xi (environmentMarginalBridge D G U ν hν P).trial =
      (m : ℂ) • (environmentMarginalBridge D G U ν hν P).trial +
        ((ν : ℂ) • forwardDivergence D
          (environmentMarginalBridge D G U ν hν P).residualZero
          (environmentMarginalBridge D G U ν hν P).residualOne +
        ((D.fullStream (environmentMarginalBridge D G U ν hν P).trial -
            streamOperator D (cutoffFace D G)
              (environmentMarginalBridge D G U ν hν P).trial) +
          (D.fullForcing xi -
            cutoffForcing D G (fun i => (WithLp.fst P).ofLp i)))) := by
  rw [environmentMarginalBridge_scaledStreamResidual_hdecomp D G U ν hν P G m xi,
    environmentMarginal_tiledStrongOmittedStream_eq_actual_sub_cutoff
      D G G U ν hν P xi]


/-- The actual-minus-cutoff tail as an explicit pointwise raw-height
observable.  The normalized full height is used only locally in this formula;
no bounded or stationary `L²` face representative is claimed for it. -/
def rawActualCutoffTail (D : StationaryModel) (G : FiniteRangeFaceField) (P : Datum2)
    (xi : Axis → ℝ) (v : D.H) (ω : Environment) : ℂ :=
  (rawDiagonalStreamC (fun x => (normalizedHeight ω x : ℂ))
      (fun x => v (translate x ω)) -
    rawDiagonalStreamC (fun x => (G.data.toFun ω x : ℂ))
      (fun x => v (translate x ω))) +
  (rawHeightForcingC (fun x => (normalizedHeight ω x : ℂ)) xi -
    rawHeightForcingC (fun x => (G.data.toFun ω x : ℂ))
      (fun i => (WithLp.fst P).ofLp i))

/-- AE form of the remaining actual-minus-cutoff tail. -/
theorem actual_sub_cutoff_ae_eq_rawActualCutoffTail
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (xi : Axis → ℝ)
    (v : D.H) :
    ((D.fullStream v - streamOperator D (cutoffFace D G) v) +
      (D.fullForcing xi - cutoffForcing D G (fun i => (WithLp.fst P).ofLp i))) =ᵐ[D.π]
      rawActualCutoffTail D G P xi v := by
  filter_upwards [coeFn_fullStream_eq_rawDiagonalStreamC D v,
    coeFn_streamOperator_cutoffFace D G v, coeFn_fullForcing_eq_rawHeightForcingC D xi,
    coeFn_cutoffForcing D G (fun i => (WithLp.fst P).ofLp i),
    Lp.coeFn_add (D.fullStream v - streamOperator D (cutoffFace D G) v)
      (D.fullForcing xi - cutoffForcing D G (fun i => (WithLp.fst P).ofLp i)),
    Lp.coeFn_sub (D.fullStream v) (streamOperator D (cutoffFace D G) v),
    Lp.coeFn_sub (D.fullForcing xi)
      (cutoffForcing D G (fun i => (WithLp.fst P).ofLp i))]
    with ω hfull hcut hforce hfc hadd hs hf
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hs, hf]
  simp only [Pi.sub_apply, hfull, hcut, hforce, hfc]
  rfl

/-- The exact decomposition at the `2 * lambda` mass required by
`ScaledResponseGate`. -/
theorem environmentMarginalBridge_scaledStreamResidual_actual_cutoff_two_lambda
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (lambda : ℝ) (xi : Axis → ℝ) :
    D.scaledStreamResidual (2 * lambda) ν xi
        (environmentMarginalBridge D G U ν hν P).trial =
      ((2 * lambda : ℝ) : ℂ) • (environmentMarginalBridge D G U ν hν P).trial +
        ((ν : ℂ) • forwardDivergence D
          (environmentMarginalBridge D G U ν hν P).residualZero
          (environmentMarginalBridge D G U ν hν P).residualOne +
        ((D.fullStream (environmentMarginalBridge D G U ν hν P).trial -
            streamOperator D (cutoffFace D G)
              (environmentMarginalBridge D G U ν hν P).trial) +
          (D.fullForcing xi -
            cutoffForcing D G (fun i => (WithLp.fst P).ofLp i)))) := by
  exact environmentMarginalBridge_scaledStreamResidual_actual_cutoff
    D G U ν hν P (2 * lambda) xi

#print axioms coeFn_environmentMarginalBridge_trial_translate
#print axioms environmentMarginal_correctorStream_eq_streamOperator
#print axioms environmentMarginal_datumStream_eq_cutoffForcing
#print axioms environmentMarginal_omittedStream_eq
#print axioms environmentMarginal_tiledStrongOmittedStream_eq_actual_sub_cutoff
#print axioms environmentMarginalBridge_scaledStreamResidual_actual_cutoff
#print axioms actual_sub_cutoff_ae_eq_rawActualCutoffTail
#print axioms environmentMarginalBridge_scaledStreamResidual_actual_cutoff_two_lambda


end
end SquareIce.InfiniteVolume.StationaryCellTrial
