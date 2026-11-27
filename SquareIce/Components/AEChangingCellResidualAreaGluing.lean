/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualDictionary
import SquareIce.Components.SaturatedActualPhaseReconstruction
import SquareIce.InfiniteVolume.TiledResidualAreaUniform
import SquareIce.InfiniteVolume.PhaseZeroScalarCoefficientBridge

set_option maxHeartbeats 800000

/-!
# Two-phase changing-cell residual gluing

The fixed phase of an actual marked band is not stationary on its own: an odd
cell-anchor translation changes its checkerboard phase.  This file therefore
keeps the canonical fair phase coordinate throughout offset averaging.  The
local inputs remain the literal minimizing gradients and physical residuals;
no whole-field finite-range representative or `celiso` identity is assumed.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoDuality.AEFourfoldChangingCell
open SquareIce.CelisoReversal.AEPhaseResponse
open SquareIce.CelisoDuality.AEChangingCellResidual

noncomputable section

local instance areaGluingNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance areaGluingNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance areaGluingOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Restrict the canonical phase-dependent observable to the cell selected by
an augmented environment and an offset. -/
def augmentedPhaseCellFaceData {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (a : Ω × GridOffset U) (x : Lattice) : Rect.Face U → ℝ :=
  phaseCellFaceData B a.1.2 U a.2 x a.1.1

/-- Translate the phase-augmented environment and offset together. -/
def augmentedJointTranslate (U : Rect) (z : Lattice) :
    Ω × GridOffset U → Ω × GridOffset U :=
  fun a => ((augTranslate z a.1), a.2 - offsetCast U z)

/-- Exact cell covariance for one seed-saturated band.  Odd translations
change the phase rather than being discarded or asserted to fix it. -/
theorem augmentedPhaseCellFaceData_translate {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (U : Rect) (z x : Lattice) (a : Ω × GridOffset U) :
    augmentedPhaseCellFaceData B U (augmentedJointTranslate U z a) (x - z) =
      augmentedPhaseCellFaceData B U a x := by
  rcases a with ⟨⟨ω, σ⟩, θ⟩
  funext f
  change B.phaseValue (phaseIncrement z + σ)
      (cellAnchor U (θ - offsetCast U z) (x - z) +
        ((f.1.val : ℤ), (f.2.val : ℤ))) (translate z ω) = _
  rw [show phaseIncrement z + σ = σ + phaseIncrement z by abel,
    SaturatedActualPhase.Fields.phaseValue_translate_of_isSeedSaturated B hs]
  have ha := cellAnchor_translate U θ x z
  rw [add_right_comm, ha]
  rfl

/-- Fixed-offset phase-augmented cell data have finite range. -/
noncomputable def augmentedPhaseCellDataFixedMap {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (θ : GridOffset U) (x : Lattice) :
    FiniteRangeMap Ω (Rect.Face U → ℝ) where
  toFun := fun a => phaseCellFaceData B a.2 U θ x a.1
  measurable_toFun := by
    apply measurable_from_prod_countable_left
    intro σ
    exact (AEMeanCell.phaseCellDataFixedMap B σ U θ x).measurable_toFun
  finite_range := by
    let t : Phase → Set (Rect.Face U → ℝ) := fun σ =>
      Set.range (fun ω => phaseCellFaceData B σ U θ x ω)
    apply (Set.Finite.biUnion (s := Set.univ) Set.finite_univ (t := t)
      (fun σ _ => AEMeanCell.finite_range_phaseCellFaceData B σ U θ x)).subset
    rintro g ⟨⟨ω, σ⟩, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_univ, exists_const]
    exact ⟨σ, ω, rfl⟩

@[simp] lemma augmentedPhaseCellDataFixedMap_toFun {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (θ : GridOffset U) (x : Lattice) (a : Ω) :
    (augmentedPhaseCellDataFixedMap B U θ x).toFun a =
      phaseCellFaceData B a.2 U θ x a.1 := rfl

/-- Joint phase-augmented environment/offset cell-data map. -/
noncomputable def augmentedPhaseJointCellDataMap {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect) (x : Lattice) :
    FiniteRangeMap (Ω × GridOffset U) (Rect.Face U → ℝ) where
  toFun := fun a => augmentedPhaseCellFaceData B U a x
  measurable_toFun := by
    apply measurable_from_prod_countable_left
    intro θ
    exact (augmentedPhaseCellDataFixedMap B U θ x).measurable_toFun
  finite_range := by
    let t : GridOffset U → Set (Rect.Face U → ℝ) := fun θ =>
      Set.range (fun a : Ω => phaseCellFaceData B a.2 U θ x a.1)
    apply (Set.Finite.biUnion (s := Set.univ) Set.finite_univ (t := t)
      (fun θ _ => (augmentedPhaseCellDataFixedMap B U θ x).finite_range)).subset
    rintro g ⟨a, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_univ, exists_const]
    exact ⟨a.2, a.1, rfl⟩

@[simp] lemma augmentedPhaseJointCellDataMap_toFun {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (x : Lattice) (a : Ω × GridOffset U) :
    (augmentedPhaseJointCellDataMap B U x).toFun a =
      augmentedPhaseCellFaceData B U a x := rfl

/-- At each fixed offset, every finite-range observable of the selected cell
has the same expectation at every anchor.  Stationarity acts on the literal
phase-augmented law, including the phase increment of the cell anchor. -/
theorem integral_augmentedPhaseCellObservable_fixedOffset {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (U : Rect) (Φ : (Rect.Face U → ℝ) → ℝ) (θ : GridOffset U) (x : Lattice) :
    (∫ a, Φ (phaseCellFaceData B a.2 U θ x a.1) ∂law D) =
      ∫ a, Φ (phaseCellFaceData B a.2 U 0 0 a.1) ∂law D := by
  let z : Lattice := cellAnchor U θ x
  have hz : offsetCast U z = θ := offsetCast_cellAnchor U θ x
  have hz1 : localCoordinate θ.1 z.1 = 0 := by
    have h := congrArg Prod.fst hz
    change localCoordinate θ.1 z.1 = 0
    unfold localCoordinate
    rw [show (z.1 : ZMod U.m) = θ.1 from h]
    simp
  have hz2 : localCoordinate θ.2 z.2 = 0 := by
    have h := congrArg Prod.snd hz
    change localCoordinate θ.2 z.2 = 0
    unfold localCoordinate
    rw [show (z.2 : ZMod U.n) = θ.2 from h]
    simp
  have hzz : cellAnchor U θ z = z := by
    apply Prod.ext <;> simp [cellAnchor, hz1, hz2]
  have hanchor : cellAnchor U θ x = cellAnchor U θ z := hzz.symm
  have hcell (a : Ω) :
      phaseCellFaceData B a.2 U θ x a.1 =
        phaseCellFaceData B a.2 U θ z a.1 := by
    exact cellFaceData_of_anchor_eq U θ x z
      (fun y => B.phaseValue a.2 y a.1) hanchor
  have htrans (a : Ω) :
      phaseCellFaceData B a.2 U θ z a.1 =
        phaseCellFaceData B (augTranslate z a).2 U 0 0 (augTranslate z a).1 := by
    have h := augmentedPhaseCellFaceData_translate B hs U z z (a, θ)
    simp only [sub_self] at h
    change augmentedPhaseCellFaceData B U (augTranslate z a, θ - offsetCast U z) 0 = _
      at h
    rw [hz] at h
    simpa [augmentedPhaseCellFaceData, augmentedJointTranslate] using h.symm
  calc
    (∫ a, Φ (phaseCellFaceData B a.2 U θ x a.1) ∂law D) =
        ∫ a, Φ (phaseCellFaceData B a.2 U θ z a.1) ∂law D := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => congrArg Φ (hcell a))
    _ = ∫ a, Φ (phaseCellFaceData B (augTranslate z a).2 U 0 0
        (augTranslate z a).1) ∂law D := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => congrArg Φ (htrans a))
    _ = ∫ a, Φ (phaseCellFaceData B a.2 U 0 0 a.1) ∂law D := by
      exact MeasurePreserving.integral_comp' (G := ℝ) (f := augTranslateEquiv z)
        (measurePreserving_augTranslate D z)
        (fun a => Φ (phaseCellFaceData B a.2 U 0 0 a.1))

end
end SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

namespace SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoDuality.AEFourfoldChangingCell
open SquareIce.CelisoReversal.AEPhaseResponse
open SquareIce.CelisoDuality.AEChangingCellResidual

noncomputable section

local instance incidenceNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance incidenceNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance incidenceOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Exact horizontal incidence expectation on the phase-augmented law. -/
theorem integral_augmented_horizontalCellIncidence {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (U : Rect) (Φ : (Rect.Face U → ℝ) → Rect.HEdge U → ℝ) (x : Lattice)
    (hi : Integrable (fun a : Ω × GridOffset U =>
      Rect.coordWeight U.n (gridHEdge U a.2 x).2 *
          Φ (phaseCellFaceData B a.1.2 U a.2 x a.1.1) (gridHEdge U a.2 x) +
        (if localCoordinate (N := U.n) a.2.2 x.2 = 0 then
          Rect.coordWeight U.n (cellTopHEdge U a.2 x).2 *
            Φ (phaseCellFaceData B a.1.2 U a.2 (x - step 1) a.1.1)
              (cellTopHEdge U a.2 x)
        else 0)) ((law D).prod (offsetLaw U))) :
    (∫ a, (Rect.coordWeight U.n (gridHEdge U a.2 x).2 *
          Φ (phaseCellFaceData B a.1.2 U a.2 x a.1.1) (gridHEdge U a.2 x) +
        (if localCoordinate (N := U.n) a.2.2 x.2 = 0 then
          Rect.coordWeight U.n (cellTopHEdge U a.2 x).2 *
            Φ (phaseCellFaceData B a.1.2 U a.2 (x - step 1) a.1.1)
              (cellTopHEdge U a.2 x)
        else 0)) ∂(law D).prod (offsetLaw U)) =
      (Rect.area U)⁻¹ * ∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 *
        (∫ a, Φ (phaseCellFaceData B a.2 U 0 0 a.1) e ∂law D) := by
  let Ψ : Rect.HEdge U → ℝ := fun e =>
    ∫ a, Φ (phaseCellFaceData B a.2 U 0 0 a.1) e ∂law D
  have hθ (θ : GridOffset U) :
      (∫ a, (Rect.coordWeight U.n (gridHEdge U θ x).2 *
          Φ (phaseCellFaceData B a.2 U θ x a.1) (gridHEdge U θ x) +
        (if localCoordinate (N := U.n) θ.2 x.2 = 0 then
          Rect.coordWeight U.n (cellTopHEdge U θ x).2 *
            Φ (phaseCellFaceData B a.2 U θ (x - step 1) a.1)
              (cellTopHEdge U θ x)
        else 0)) ∂law D) =
      Rect.coordWeight U.n (gridHEdge U θ x).2 * Ψ (gridHEdge U θ x) +
        (if localCoordinate (N := U.n) θ.2 x.2 = 0 then
          Rect.coordWeight U.n (cellTopHEdge U θ x).2 * Ψ (cellTopHEdge U θ x)
        else 0) := by
    have hiC : Integrable (fun a : Ω => Φ (phaseCellFaceData B a.2 U θ x a.1)
        (gridHEdge U θ x)) (law D) :=
      (augmentedPhaseCellDataFixedMap B U θ x).integrable_comp
        (fun g => Φ g (gridHEdge U θ x))
    have hiP : Integrable (fun a : Ω =>
        Φ (phaseCellFaceData B a.2 U θ (x - step 1) a.1)
          (cellTopHEdge U θ x)) (law D) :=
      (augmentedPhaseCellDataFixedMap B U θ (x - step 1)).integrable_comp
        (fun g => Φ g (cellTopHEdge U θ x))
    by_cases hb : localCoordinate (N := U.n) θ.2 x.2 = 0
    · simp only [hb, if_pos]
      rw [integral_add (hiC.const_mul _) (hiP.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_augmentedPhaseCellObservable_fixedOffset B hs U
          (fun g => Φ g (gridHEdge U θ x)) θ x,
        integral_augmentedPhaseCellObservable_fixedOffset B hs U
          (fun g => Φ g (cellTopHEdge U θ x)) θ (x - step 1)]
    · simp only [hb, if_false, add_zero]
      rw [integral_const_mul,
        integral_augmentedPhaseCellObservable_fixedOffset B hs U
          (fun g => Φ g (gridHEdge U θ x)) θ x]
  rw [integral_prod_symm _ hi, integral_offset_eq_area_inv_sum]
  simp_rw [hθ]
  congr 1
  simpa only [Fintype.sum_prod_type] using
    AreaUniformBookkeeping.sum_horizontal_incidence U x Ψ

/-- Exact vertical incidence expectation on the phase-augmented law. -/
theorem integral_augmented_verticalCellIncidence {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (U : Rect) (Φ : (Rect.Face U → ℝ) → Rect.VEdge U → ℝ) (x : Lattice)
    (hi : Integrable (fun a : Ω × GridOffset U =>
      Rect.coordWeight U.m (gridVEdge U a.2 x).1 *
          Φ (phaseCellFaceData B a.1.2 U a.2 x a.1.1) (gridVEdge U a.2 x) +
        (if localCoordinate (N := U.m) a.2.1 x.1 = 0 then
          Rect.coordWeight U.m (cellRightVEdge U a.2 x).1 *
            Φ (phaseCellFaceData B a.1.2 U a.2 (x - step 0) a.1.1)
              (cellRightVEdge U a.2 x)
        else 0)) ((law D).prod (offsetLaw U))) :
    (∫ a, (Rect.coordWeight U.m (gridVEdge U a.2 x).1 *
          Φ (phaseCellFaceData B a.1.2 U a.2 x a.1.1) (gridVEdge U a.2 x) +
        (if localCoordinate (N := U.m) a.2.1 x.1 = 0 then
          Rect.coordWeight U.m (cellRightVEdge U a.2 x).1 *
            Φ (phaseCellFaceData B a.1.2 U a.2 (x - step 0) a.1.1)
              (cellRightVEdge U a.2 x)
        else 0)) ∂(law D).prod (offsetLaw U)) =
      (Rect.area U)⁻¹ * ∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 *
        (∫ a, Φ (phaseCellFaceData B a.2 U 0 0 a.1) e ∂law D) := by
  let Ψ : Rect.VEdge U → ℝ := fun e =>
    ∫ a, Φ (phaseCellFaceData B a.2 U 0 0 a.1) e ∂law D
  have hθ (θ : GridOffset U) :
      (∫ a, (Rect.coordWeight U.m (gridVEdge U θ x).1 *
          Φ (phaseCellFaceData B a.2 U θ x a.1) (gridVEdge U θ x) +
        (if localCoordinate (N := U.m) θ.1 x.1 = 0 then
          Rect.coordWeight U.m (cellRightVEdge U θ x).1 *
            Φ (phaseCellFaceData B a.2 U θ (x - step 0) a.1)
              (cellRightVEdge U θ x)
        else 0)) ∂law D) =
      Rect.coordWeight U.m (gridVEdge U θ x).1 * Ψ (gridVEdge U θ x) +
        (if localCoordinate (N := U.m) θ.1 x.1 = 0 then
          Rect.coordWeight U.m (cellRightVEdge U θ x).1 * Ψ (cellRightVEdge U θ x)
        else 0) := by
    have hiC : Integrable (fun a : Ω => Φ (phaseCellFaceData B a.2 U θ x a.1)
        (gridVEdge U θ x)) (law D) :=
      (augmentedPhaseCellDataFixedMap B U θ x).integrable_comp
        (fun g => Φ g (gridVEdge U θ x))
    have hiP : Integrable (fun a : Ω =>
        Φ (phaseCellFaceData B a.2 U θ (x - step 0) a.1)
          (cellRightVEdge U θ x)) (law D) :=
      (augmentedPhaseCellDataFixedMap B U θ (x - step 0)).integrable_comp
        (fun g => Φ g (cellRightVEdge U θ x))
    by_cases hb : localCoordinate (N := U.m) θ.1 x.1 = 0
    · simp only [hb, if_pos]
      rw [integral_add (hiC.const_mul _) (hiP.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_augmentedPhaseCellObservable_fixedOffset B hs U
          (fun g => Φ g (gridVEdge U θ x)) θ x,
        integral_augmentedPhaseCellObservable_fixedOffset B hs U
          (fun g => Φ g (cellRightVEdge U θ x)) θ (x - step 0)]
    · simp only [hb, if_false, add_zero]
      rw [integral_const_mul,
        integral_augmentedPhaseCellObservable_fixedOffset B hs U
          (fun g => Φ g (gridVEdge U θ x)) θ x]
  rw [integral_prod_symm _ hi, integral_offset_eq_area_inv_sum]
  simp_rw [hθ]
  congr 1
  simpa only [Fintype.sum_prod_type] using
    AreaUniformBookkeeping.sum_vertical_incidence U x Ψ

/-- A zero-anchor local observable on the joint law is its zero-offset section
on the phase-augmented law. -/
theorem integral_augmentedPhaseCellObservable_atZero_eq_fixedOffset
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) (U : Rect) (Φ : (Rect.Face U → ℝ) → ℝ) :
    (∫ a, Φ (augmentedPhaseCellFaceData B U a 0) ∂(law D).prod (offsetLaw U)) =
      ∫ a, Φ (phaseCellFaceData B a.2 U 0 0 a.1) ∂law D := by
  have hi : Integrable (fun a => Φ (augmentedPhaseCellFaceData B U a 0))
      ((law D).prod (offsetLaw U)) :=
    (augmentedPhaseJointCellDataMap B U 0).integrable_comp Φ
  rw [integral_prod_symm _ hi]
  change (∫ θ, ∫ a, Φ (phaseCellFaceData B a.2 U θ 0 a.1)
    ∂law D ∂offsetLaw U) = _
  simp_rw [integral_augmentedPhaseCellObservable_fixedOffset B hs U Φ]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul]

/-- Literal physical phase-dependent tiled residual. -/
def augmentedResidualZValue {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) (x : Lattice) : ℝ :=
  tiledResidualZData U ν hν P (fun y => B.phaseValue a.1.2 y a.1.1) i a.2 x

/-- The exact two-incident-cell horizontal expression for that residual. -/
def augmentedIncidentZeroSqData {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Ω × GridOffset U) (x : Lattice) : ℝ :=
  tiledIncidentZeroSqData U ν hν P (fun y => B.phaseValue a.1.2 y a.1.1) a.2 x

/-- Vertical counterpart with the original right-boundary term. -/
def augmentedIncidentOneSqData {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Ω × GridOffset U) (x : Lattice) : ℝ :=
  tiledIncidentOneSqData U ν hν P (fun y => B.phaseValue a.1.2 y a.1.1) a.2 x

/-- The residual square is controlled by the two actual incident cells. -/
theorem augmentedResidualZValue_zero_sq_le_incident {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Ω × GridOffset U) (x : Lattice) :
    (augmentedResidualZValue B U ν hν P 0 a x) ^ 2 ≤
      augmentedIncidentZeroSqData B U ν hν P a x :=
  tiledResidualZData_zero_sq_le_incident U ν hν P _ a.2 x

/-- Vertical two-cell bound, with no seam term deleted. -/
theorem augmentedResidualZValue_one_sq_le_incident {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Ω × GridOffset U) (x : Lattice) :
    (augmentedResidualZValue B U ν hν P 1 a x) ^ 2 ≤
      augmentedIncidentOneSqData B U ν hν P a x :=
  tiledResidualZData_one_sq_le_incident U ν hν P _ a.2 x

end
end SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

namespace SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoDuality.AEFourfoldChangingCell
open SquareIce.CelisoReversal.AEPhaseResponse
open SquareIce.CelisoDuality.AEChangingCellResidual

noncomputable section

local instance incidentIntegralNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance incidentIntegralNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance incidentIntegralOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Finite-range integrability of the horizontal two-cell expression. -/
lemma integrable_augmentedIncidentZeroSqData {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    Integrable (fun a : Ω × GridOffset U =>
      augmentedIncidentZeroSqData B U ν hν P a x)
      ((law D).prod (offsetLaw U)) := by
  have hiC := ((augmentedPhaseJointCellDataMap B U x).prodSnd).integrable_comp
    (μ := (law D).prod (offsetLaw U)) (fun gθ =>
      Rect.coordWeight U.n (gridHEdge U gθ.2 x).2 *
        (localDifference U ν hν gθ.1 P
          (Sum.inl (gridHEdge U gθ.2 x))) ^ 2)
  have hiP := ((augmentedPhaseJointCellDataMap B U (x - step 1)).prodSnd).integrable_comp
    (μ := (law D).prod (offsetLaw U)) (fun gθ =>
      if localCoordinate gθ.2.2 x.2 = 0 then
        Rect.coordWeight U.n (cellTopHEdge U gθ.2 x).2 *
          (localDifference U ν hν gθ.1 P
            (Sum.inl (cellTopHEdge U gθ.2 x))) ^ 2
      else 0)
  exact hiC.add hiP

/-- Finite-range integrability of the vertical two-cell expression. -/
lemma integrable_augmentedIncidentOneSqData {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    Integrable (fun a : Ω × GridOffset U =>
      augmentedIncidentOneSqData B U ν hν P a x)
      ((law D).prod (offsetLaw U)) := by
  have hiC := ((augmentedPhaseJointCellDataMap B U x).prodSnd).integrable_comp
    (μ := (law D).prod (offsetLaw U)) (fun gθ =>
      Rect.coordWeight U.m (gridVEdge U gθ.2 x).1 *
        (localDifference U ν hν gθ.1 P
          (Sum.inr (gridVEdge U gθ.2 x))) ^ 2)
  have hiP := ((augmentedPhaseJointCellDataMap B U (x - step 0)).prodSnd).integrable_comp
    (μ := (law D).prod (offsetLaw U)) (fun gθ =>
      if localCoordinate gθ.2.1 x.1 = 0 then
        Rect.coordWeight U.m (cellRightVEdge U gθ.2 x).1 *
          (localDifference U ν hν gθ.1 P
            (Sum.inr (cellRightVEdge U gθ.2 x))) ^ 2
      else 0)
  exact hiC.add hiP

/-- Exact expectation of the horizontal two-cell expression. -/
theorem integral_augmentedIncidentZeroSqData {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    (∫ a, augmentedIncidentZeroSqData B U ν hν P a x
      ∂(law D).prod (offsetLaw U)) =
      (Rect.area U)⁻¹ * ∫ a, Rect.horizontalEnergy U
        (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P) ∂law D := by
  have hinc := integral_augmented_horizontalCellIncidence B hs U
    (fun g e => (localDifference U ν hν g P (Sum.inl e)) ^ 2) x
    (integrable_augmentedIncidentZeroSqData B U ν hν P x)
  change (∫ a, augmentedIncidentZeroSqData B U ν hν P a x
    ∂(law D).prod (offsetLaw U)) = _ at hinc
  rw [hinc]
  congr 1
  calc
    (∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 *
        (∫ a, (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P
          (Sum.inl e)) ^ 2 ∂law D)) =
        ∫ a, ∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 *
          (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P
            (Sum.inl e)) ^ 2 ∂law D := by
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
      · intro e _
        exact ((augmentedPhaseCellDataFixedMap B U 0 0).integrable_comp
          (fun g => (localDifference U ν hν g P (Sum.inl e)) ^ 2)).const_mul _
    _ = ∫ a, Rect.horizontalEnergy U
        (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P) ∂law D := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => by
        simp only [Rect.horizontalEnergy, pow_two, mul_assoc])

/-- Exact expectation of the vertical two-cell expression. -/
theorem integral_augmentedIncidentOneSqData {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    (∫ a, augmentedIncidentOneSqData B U ν hν P a x
      ∂(law D).prod (offsetLaw U)) =
      (Rect.area U)⁻¹ * ∫ a, Rect.verticalEnergy U
        (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P) ∂law D := by
  have hinc := integral_augmented_verticalCellIncidence B hs U
    (fun g e => (localDifference U ν hν g P (Sum.inr e)) ^ 2) x
    (integrable_augmentedIncidentOneSqData B U ν hν P x)
  change (∫ a, augmentedIncidentOneSqData B U ν hν P a x
    ∂(law D).prod (offsetLaw U)) = _ at hinc
  rw [hinc]
  congr 1
  calc
    (∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 *
        (∫ a, (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P
          (Sum.inr e)) ^ 2 ∂law D)) =
        ∫ a, ∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 *
          (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P
            (Sum.inr e)) ^ 2 ∂law D := by
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
      · intro e _
        exact ((augmentedPhaseCellDataFixedMap B U 0 0).integrable_comp
          (fun g => (localDifference U ν hν g P (Sum.inr e)) ^ 2)).const_mul _
    _ = ∫ a, Rect.verticalEnergy U
        (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P) ∂law D := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => by
        simp only [Rect.verticalEnergy, pow_two, mul_assoc])

end
end SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

namespace SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoDuality.AEFourfoldChangingCell
open SquareIce.CelisoReversal.AEPhaseResponse
open SquareIce.CelisoDuality.AEChangingCellResidual

noncomputable section

local instance residualMapNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance residualMapNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance residualMapOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The predecessor cell incident across the transverse seam of an axis. -/
def transversePredecessor (i : Axis) (x : Lattice) : Lattice :=
  match i with
  | 0 => x - step 1
  | 1 => x - step 0

/-- Two local cell configurations at arbitrary anchors, with no lattice-wide
finite-range assertion. -/
noncomputable def augmentedCellPairMap {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect) (y x : Lattice) :
    FiniteRangeMap (Ω × GridOffset U)
      ((Rect.Face U → ℝ) × (Rect.Face U → ℝ)) where
  toFun := fun a => (augmentedPhaseCellFaceData B U a x,
    augmentedPhaseCellFaceData B U a y)
  measurable_toFun :=
    (augmentedPhaseJointCellDataMap B U x).measurable_toFun.prodMk
      (augmentedPhaseJointCellDataMap B U y).measurable_toFun
  finite_range := ((augmentedPhaseJointCellDataMap B U x).finite_range.prod
    (augmentedPhaseJointCellDataMap B U y).finite_range).subset (by
      rintro g ⟨a, rfl⟩
      exact ⟨⟨a, rfl⟩, ⟨a, rfl⟩⟩)

/-- The boundary-weighted glued residual, expressed solely using the selected
and predecessor cell configurations. -/
def incidentGluedResidualData (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (θ : GridOffset U) (x : Lattice)
    (g : (Rect.Face U → ℝ) × (Rect.Face U → ℝ)) : ℝ :=
  match i with
  | 0 =>
      Rect.coordWeight U.n (gridHEdge U θ x).2 *
          localDifference U ν hν g.1 P (Sum.inl (gridHEdge U θ x)) +
        if localCoordinate θ.2 x.2 = 0 then
          Rect.coordWeight U.n (cellTopHEdge U θ x).2 *
            localDifference U ν hν g.2 P (Sum.inl (cellTopHEdge U θ x))
        else 0
  | 1 =>
      Rect.coordWeight U.m (gridVEdge U θ x).1 *
          localDifference U ν hν g.1 P (Sum.inr (gridVEdge U θ x)) +
        if localCoordinate θ.1 x.1 = 0 then
          Rect.coordWeight U.m (cellRightVEdge U θ x).1 *
            localDifference U ν hν g.2 P (Sum.inr (cellRightVEdge U θ x))
        else 0

/-- The physical residual is a finite-range function of the two incident cell
configurations. -/
noncomputable def augmentedResidualZFiniteMap {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    FiniteRangeMap (Ω × GridOffset U) ℝ :=
  (augmentedCellPairMap B U (transversePredecessor i x) x).prodSnd.map
    (fun gθ => incidentGluedResidualData U ν hν P i gθ.2 x gθ.1)

/-- This finite-range representative is literally the defect-free physical
residual.  In particular the unspecified-current term is not replaced by a
local stream. -/
theorem augmentedResidualZFiniteMap_toFun {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) (x : Lattice) :
    (augmentedResidualZFiniteMap B U ν hν P i x).toFun a =
      augmentedResidualZValue B U ν hν P i a x := by
  fin_cases i <;>
    dsimp only [augmentedResidualZFiniteMap, transversePredecessor,
      FiniteRangeMap.map, FiniteRangeMap.prodSnd, augmentedCellPairMap,
      incidentGluedResidualData] <;>
    unfold augmentedResidualZValue <;>
    rw [tiledResidualZData_eq_gluedCellData] <;>
    rfl

/-- Checked finite-range integrability of the physical residual square. -/
lemma integrable_augmentedResidualZValue_sq {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    Integrable (fun a => (augmentedResidualZValue B U ν hν P i a x) ^ 2)
      ((law D).prod (offsetLaw U)) := by
  have hi := (augmentedResidualZFiniteMap B U ν hν P i x).integrable_comp
    (μ := (law D).prod (offsetLaw U)) (fun z : ℝ => z ^ 2)
  simpa only [augmentedResidualZFiniteMap_toFun] using hi

end
end SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

namespace SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoDuality.AEFourfoldChangingCell
open SquareIce.CelisoReversal.AEPhaseResponse
open SquareIce.CelisoDuality.AEChangingCellResidual

noncomputable section

open SquareIce.CelisoReflection.GridTranspose SquareIce.CelisoTranspose.DihedralObservable

local instance areaBoundNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance areaBoundNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance areaBoundOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Horizontal area-uniform residual estimate, ending at the genuine
zero-anchor phase-augmented local difference moment. -/
theorem integral_augmentedResidualZ_zero_sq_le_localDifference_energy
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (x : Lattice) :
    (∫ a, (augmentedResidualZValue B U ν hν P 0 a x) ^ 2
      ∂(law D).prod (offsetLaw U)) ≤
      ∫ a, ‖localDifference U ν hν (augmentedPhaseCellFaceData B U a 0) P‖ ^ 2
        ∂(law D).prod (offsetLaw U) := by
  have hiZ := integrable_augmentedResidualZValue_sq B U ν hν P 0 x
  have hiI := integrable_augmentedIncidentZeroSqData B U ν hν P x
  have hInt : (∫ a, (augmentedResidualZValue B U ν hν P 0 a x) ^ 2
      ∂(law D).prod (offsetLaw U)) ≤
      ∫ a, augmentedIncidentZeroSqData B U ν hν P a x
        ∂(law D).prod (offsetLaw U) := by
    apply integral_mono hiZ hiI
    intro a
    exact augmentedResidualZValue_zero_sq_le_incident B U ν hν P a x
  calc
    (∫ a, (augmentedResidualZValue B U ν hν P 0 a x) ^ 2
        ∂(law D).prod (offsetLaw U)) ≤
        ∫ a, augmentedIncidentZeroSqData B U ν hν P a x
          ∂(law D).prod (offsetLaw U) := hInt
    _ = (Rect.area U)⁻¹ * ∫ a, Rect.horizontalEnergy U
        (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P) ∂law D :=
      integral_augmentedIncidentZeroSqData B hs U ν hν P x
    _ ≤ ∫ a, ‖localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P‖ ^ 2
        ∂law D := by
      rw [← integral_const_mul]
      apply integral_mono
      · exact ((augmentedPhaseCellDataFixedMap B U 0 0).integrable_comp
          (fun g => Rect.horizontalEnergy U (localDifference U ν hν g P))).const_mul _
      · exact (augmentedPhaseCellDataFixedMap B U 0 0).integrable_comp
          (fun g => ‖localDifference U ν hν g P‖ ^ 2)
      · intro a
        exact area_inv_mul_horizontalEnergy_le_norm_sq U
          (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P)
    _ = ∫ a, ‖localDifference U ν hν (augmentedPhaseCellFaceData B U a 0) P‖ ^ 2
        ∂(law D).prod (offsetLaw U) :=
      (integral_augmentedPhaseCellObservable_atZero_eq_fixedOffset B hs U
        (fun g => ‖localDifference U ν hν g P‖ ^ 2)).symm

/-- Vertical area-uniform residual estimate with the same physical local
boundary convention. -/
theorem integral_augmentedResidualZ_one_sq_le_localDifference_energy
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (x : Lattice) :
    (∫ a, (augmentedResidualZValue B U ν hν P 1 a x) ^ 2
      ∂(law D).prod (offsetLaw U)) ≤
      ∫ a, ‖localDifference U ν hν (augmentedPhaseCellFaceData B U a 0) P‖ ^ 2
        ∂(law D).prod (offsetLaw U) := by
  have hiZ := integrable_augmentedResidualZValue_sq B U ν hν P 1 x
  have hiI := integrable_augmentedIncidentOneSqData B U ν hν P x
  have hInt : (∫ a, (augmentedResidualZValue B U ν hν P 1 a x) ^ 2
      ∂(law D).prod (offsetLaw U)) ≤
      ∫ a, augmentedIncidentOneSqData B U ν hν P a x
        ∂(law D).prod (offsetLaw U) := by
    apply integral_mono hiZ hiI
    intro a
    exact augmentedResidualZValue_one_sq_le_incident B U ν hν P a x
  calc
    (∫ a, (augmentedResidualZValue B U ν hν P 1 a x) ^ 2
        ∂(law D).prod (offsetLaw U)) ≤
        ∫ a, augmentedIncidentOneSqData B U ν hν P a x
          ∂(law D).prod (offsetLaw U) := hInt
    _ = (Rect.area U)⁻¹ * ∫ a, Rect.verticalEnergy U
        (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P) ∂law D :=
      integral_augmentedIncidentOneSqData B hs U ν hν P x
    _ ≤ ∫ a, ‖localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P‖ ^ 2
        ∂law D := by
      rw [← integral_const_mul]
      apply integral_mono
      · exact ((augmentedPhaseCellDataFixedMap B U 0 0).integrable_comp
          (fun g => Rect.verticalEnergy U (localDifference U ν hν g P))).const_mul _
      · exact (augmentedPhaseCellDataFixedMap B U 0 0).integrable_comp
          (fun g => ‖localDifference U ν hν g P‖ ^ 2)
      · intro a
        exact area_inv_mul_verticalEnergy_le_norm_sq U
          (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P)
    _ = ∫ a, ‖localDifference U ν hν (augmentedPhaseCellFaceData B U a 0) P‖ ^ 2
        ∂(law D).prod (offsetLaw U) :=
      (integral_augmentedPhaseCellObservable_atZero_eq_fixedOffset B hs U
        (fun g => ‖localDifference U ν hν g P‖ ^ 2)).symm

/-- The zero-anchor augmented local difference moment is the fair-phase
integral of the literal one-cell moments used by the residual dictionary. -/
theorem integral_augmentedLocalDifference_eq_phase_integral
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, ‖localDifference U ν hν (augmentedPhaseCellFaceData B U a 0) P‖ ^ 2
      ∂(law D).prod (offsetLaw U)) =
      ∫ σ, localDifferenceMoment U (phaseJointCellDataMap B σ U 0)
        (D.π.prod (offsetLaw U)) ν hν P ∂phaseLaw := by
  let f : Ω × GridOffset U → ℝ := fun a =>
    ‖localDifference U ν hν (augmentedPhaseCellFaceData B U a 0) P‖ ^ 2
  have hi : Integrable f ((law D).prod (offsetLaw U)) :=
    (augmentedPhaseJointCellDataMap B U 0).integrable_comp
      (fun g => ‖localDifference U ν hν g P‖ ^ 2)
  change (∫ a, f a ∂(law D).prod (offsetLaw U)) = _
  rw [integral_prod f hi, integral_prod_symm _ hi.integral_prod_left]
  apply integral_congr_ae
  exact ae_of_all _ (fun σ =>
    (integral_prod _ ((phaseJointCellDataMap B σ U 0).integrable_comp
      (fun g => ‖localGradient U ν hν g P - localResidual U ν hν g P‖ ^ 2))).symm)

/-- Integrate the changing-cell transport bound over the fair phase.  The
subtraction `2 <p,q>` occurs once after phase averaging, not once per sector. -/
theorem augmentedLocalDifference_le_phaseOrbitMean {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) {η : Measure Environment}
    [IsFiniteMeasure η] (hmeasure : (16 : ℝ≥0∞)⁻¹ • D.π ≤ η)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ν * (∫ a, ‖localDifference (squareRect N hN) ν hν
        (augmentedPhaseCellFaceData B (squareRect N hN) a 0) P‖ ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) ≤
      64 * (∫ σ, observableOrbitMean η (phaseObservable B σ) hN ν hν P P
        ∂phaseLaw) - 2 * inner ℝ (WithLp.fst P) (WithLp.snd P) := by
  let U := squareRect N hN
  let L : Phase → ℝ := fun σ => localDifferenceMoment U
    (phaseJointCellDataMap B σ U 0) (D.π.prod (offsetLaw U)) ν hν P
  let f : Ω × GridOffset U → ℝ := fun a =>
    ‖localDifference U ν hν (augmentedPhaseCellFaceData B U a 0) P‖ ^ 2
  have hi : Integrable f ((law D).prod (offsetLaw U)) :=
    (augmentedPhaseJointCellDataMap B U 0).integrable_comp
      (fun g => ‖localDifference U ν hν g P‖ ^ 2)
  have hL : Integrable L phaseLaw := by
    have h := hi.integral_prod_left.integral_prod_right
    apply h.congr
    exact ae_of_all _ (fun σ =>
      (integral_prod _ ((phaseJointCellDataMap B σ U 0).integrable_comp
        (fun g => ‖localGradient U ν hν g P - localResidual U ν hν g P‖ ^ 2))).symm)
  have hbind (σ : Phase) : ν * L σ ≤
      64 * observableOrbitMean η (phaseObservable B σ) hN ν hν P P -
        2 * inner ℝ (WithLp.fst P) (WithLp.snd P) :=
    legacy_phase_localDifference_le_sixtyfour_orbitMean B hmeasure σ hN ν hν P
  calc
    ν * (∫ a, ‖localDifference (squareRect N hN) ν hν
        (augmentedPhaseCellFaceData B (squareRect N hN) a 0) P‖ ^ 2
        ∂(law D).prod (offsetLaw (squareRect N hN))) =
        ∫ σ, ν * L σ ∂phaseLaw := by
      change ν * (∫ a, f a ∂(law D).prod (offsetLaw U)) = _
      rw [integral_const_mul]
      congr 1
      change (∫ a, f a ∂(law D).prod (offsetLaw U)) =
        ∫ σ, localDifferenceMoment U (phaseJointCellDataMap B σ U 0)
          (D.π.prod (offsetLaw U)) ν hν P ∂phaseLaw
      exact integral_augmentedLocalDifference_eq_phase_integral B U ν hν P
    _ ≤ ∫ σ, (64 * observableOrbitMean η (phaseObservable B σ) hN ν hν P P -
        2 * inner ℝ (WithLp.fst P) (WithLp.snd P)) ∂phaseLaw := by
      exact integral_mono (hL.const_mul ν) Integrable.of_finite hbind
    _ = 64 * (∫ σ, observableOrbitMean η (phaseObservable B σ) hN ν hν P P
        ∂phaseLaw) - 2 * inner ℝ (WithLp.fst P) (WithLp.snd P) := by
      rw [integral_sub Integrable.of_finite (integrable_const _),
        integral_const_mul, integral_const]
      simp

/-- **Cell-glued phase residual bound without `celiso`.**  The literal physical
residual at either axis is controlled through its two incident cells by the
fourfold orbit mean and the exact datum subtraction. -/
theorem augmentedResidualZ_sq_le_phaseOrbitMean {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    {η : Measure Environment} [IsFiniteMeasure η]
    (hmeasure : (16 : ℝ≥0∞)⁻¹ • D.π ≤ η)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (x : Lattice) :
    ν * (∫ a, (augmentedResidualZValue B (squareRect N hN) ν hν P i a x) ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) ≤
      64 * (∫ σ, observableOrbitMean η (phaseObservable B σ) hN ν hν P P
        ∂phaseLaw) - 2 * inner ℝ (WithLp.fst P) (WithLp.snd P) := by
  have harea : (∫ a, (augmentedResidualZValue B (squareRect N hN) ν hν P i a x) ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) ≤
      ∫ a, ‖localDifference (squareRect N hN) ν hν
        (augmentedPhaseCellFaceData B (squareRect N hN) a 0) P‖ ^ 2
        ∂(law D).prod (offsetLaw (squareRect N hN)) := by
    fin_cases i
    · exact integral_augmentedResidualZ_zero_sq_le_localDifference_energy B hs _ ν hν P x
    · exact integral_augmentedResidualZ_one_sq_le_localDifference_energy B hs _ ν hν P x
  calc
    ν * (∫ a, (augmentedResidualZValue B (squareRect N hN) ν hν P i a x) ^ 2
        ∂(law D).prod (offsetLaw (squareRect N hN))) ≤
        ν * (∫ a, ‖localDifference (squareRect N hN) ν hν
          (augmentedPhaseCellFaceData B (squareRect N hN) a 0) P‖ ^ 2
          ∂(law D).prod (offsetLaw (squareRect N hN))) :=
      mul_le_mul_of_nonneg_left harea hν.le
    _ ≤ _ := augmentedLocalDifference_le_phaseOrbitMean B hmeasure hN ν hν P

end
end SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
