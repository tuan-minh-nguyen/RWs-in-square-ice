/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeFairBaseResponse

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option autoImplicit false

/-!
# The actual base corrector equation on the fair augmented carrier

The finite-cell minimizer identity is marginalized by the adjoint of the
arrow-only inclusion. The omitted term is the actual base full stream and
forcing minus the marginal of the literal cutoff stream divergence. No
phase-dependent product is factored into marginals.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace InnerProduct ComplexConjugate Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.CumulativeFairBaseCorrector

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open ComponentNormalized RawCumulativePhysicalComparison RawCumulativeMeanCellCorrection
open RawCumulativeMeanCellDihedral CumulativeSameField CumulativeFixedPhaseCeliso
open SquareIce.CelisoDuality.AESaturatedSameField
open SquareIce.TorusLimit InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction
open InfiniteVolume.StationaryModel
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AEMeanCell
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.CumulativeFairBaseResponse
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

noncomputable section

local instance fairCorrectorNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance fairCorrectorNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance fairCorrectorOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance fairCorrectorJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- Forward gradient of the literal augmented tiled potential. -/
def fairTiledGradientValue (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) (x : Lattice) : ℝ :=
  augmentedTiledPotentialValue G U ν hν P a (x + step i) -
    augmentedTiledPotentialValue G U ν hν P a x

/-- The full minimizing field, retaining its constant datum. -/
def fairTiledMinimizingValue (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) (x : Lattice) : ℝ :=
  tiledGradientData U ν hν P (G.toFun a.1) i a.2 x

/-- The literal finite-cutoff stream of the full minimizing field. -/
def fairTiledStreamCurrentValue (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) (x : Lattice) : ℝ :=
  fullStreamData (G.toFun a.1)
    (fun j y => tiledGradientData U ν hν P (G.toFun a.1) j a.2 y) i x

/-- The literal glued flux on the augmented carrier. -/
def fairTiledFluxValue (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) (x : Lattice) : ℝ :=
  tiledFluxData U ν hν P i (G.toFun a.1) a.2 x

/-- Backward divergence of a two-current on the fair phase/offset carrier. -/
def fairCurrentDivergenceValue {U : Rect}
    (F : Axis → (Ω × GridOffset U) → Lattice → ℝ)
    (a : Ω × GridOffset U) (x : Lattice) : ℝ :=
  currentDivergenceData (fun i => F i a) x

lemma fairTiledGradientValue_translate
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (z x : Lattice) (a : Ω × GridOffset U) :
    fairTiledGradientValue G U ν hν P i (augmentedJointTranslate U z a) (x - z) =
      fairTiledGradientValue G U ν hν P i a x := by
  have hi := augmentedTiledPotentialValue_translate G U ν hν P z (x + step i) a
  have hx := augmentedTiledPotentialValue_translate G U ν hν P z x a
  have hp : x - z + step i = x + step i - z := by abel
  exact congrArg₂ (· - ·) (by simpa only [hp] using hi) hx

lemma fairTiledMinimizingValue_translate
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (z x : Lattice) (a : Ω × GridOffset U) :
    fairTiledMinimizingValue G U ν hν P i (augmentedJointTranslate U z a) (x - z) =
      fairTiledMinimizingValue G U ν hν P i a x := by
  have hoffset : (augmentedJointTranslate U z a).2 = a.2 - offsetCast U z := rfl
  have hdata : cellFaceData U (a.2 - offsetCast U z) (x - z)
      (G.toFun (augTranslate z a.1)) = cellFaceData U a.2 x (G.toFun a.1) :=
    augmentedCellFaceData_translate G U z x a
  unfold fairTiledMinimizingValue
  rw [show (augmentedJointTranslate U z a).1 = augTranslate z a.1 from rfl, hoffset]
  fin_cases i
  · change tiledGradientData U ν hν P (G.toFun (augTranslate z a.1)) 0
      (a.2 - offsetCast U z) (x - z) =
      tiledGradientData U ν hν P (G.toFun a.1) 0 a.2 x
    rw [tiledGradientData_horizontal_current,
      tiledGradientData_horizontal_current, gridHEdge_translate]
    exact congrArg (fun g => localGradient U ν hν g P
      (Sum.inl (gridHEdge U a.2 x))) hdata
  · change tiledGradientData U ν hν P (G.toFun (augTranslate z a.1)) 1
      (a.2 - offsetCast U z) (x - z) =
      tiledGradientData U ν hν P (G.toFun a.1) 1 a.2 x
    rw [tiledGradientData_vertical_current,
      tiledGradientData_vertical_current, gridVEdge_translate]
    exact congrArg (fun g => localGradient U ν hν g P
      (Sum.inr (gridVEdge U a.2 x))) hdata

lemma augmentedResidualZValue_translate
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (z x : Lattice) (a : Ω × GridOffset U) :
    augmentedResidualZValue G U ν hν P i (augmentedJointTranslate U z a) (x - z) =
      augmentedResidualZValue G U ν hν P i a x := by
  have hoffset : (augmentedJointTranslate U z a).2 = a.2 - offsetCast U z := rfl
  have hdata (y : Lattice) :
      cellFaceData U (a.2 - offsetCast U z) (y - z)
          (G.toFun (augTranslate z a.1)) = cellFaceData U a.2 y (G.toFun a.1) :=
    augmentedCellFaceData_translate G U z y a
  let S : CellIndexedField U := fun θ y =>
    cellGradientData U ν hν P (G.toFun (augTranslate z a.1)) θ y -
      cellResidualData U ν hν P (G.toFun (augTranslate z a.1)) θ y
  let T : CellIndexedField U := fun θ y =>
    cellGradientData U ν hν P (G.toFun a.1) θ y -
      cellResidualData U ν hν P (G.toFun a.1) θ y
  have hST (y : Lattice) : S (a.2 - offsetCast U z) (y - z) = T a.2 y := by
    funext e
    exact congrArg₂ (· - ·)
      (congrArg (fun g => localGradient U ν hν g P e) (hdata y))
      (congrArg (fun g => localResidual U ν hν g P e) (hdata y))
  rw [augmentedResidualZValue_eq_glued, augmentedResidualZValue_eq_glued,
    show (augmentedJointTranslate U z a).1 = augTranslate z a.1 from rfl, hoffset]
  change gluedCellData U S i (a.2 - offsetCast U z) (x - z) =
    gluedCellData U T i a.2 x
  fin_cases i
  · exact gluedCellHorizontalData_translate_of_eq U S T z x (a.1.1, a.2) hST
  · exact gluedCellVerticalData_translate_of_eq U S T z x (a.1.1, a.2) hST

lemma fairTiledStreamCurrentValue_translate
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (z x : Lattice) (a : Ω × GridOffset U) :
    fairTiledStreamCurrentValue G U ν hν P i (augmentedJointTranslate U z a) (x - z) =
      fairTiledStreamCurrentValue G U ν hν P i a x := by
  have hG : G.toFun (augTranslate z a.1) =
      (fun y => G.toFun a.1 (y + z)) := by
    funext y
    exact G.covariant z a.1 y
  have hF : (fun j y => tiledGradientData U ν hν P
      (G.toFun (augTranslate z a.1)) j (a.2 - offsetCast U z) y) =
      (fun j y => fairTiledMinimizingValue G U ν hν P j a (y + z)) := by
    funext j y
    have h := fairTiledMinimizingValue_translate G U ν hν P j z (y + z) a
    change tiledGradientData U ν hν P (G.toFun (augTranslate z a.1)) j
      (a.2 - offsetCast U z) (y + z - z) =
      tiledGradientData U ν hν P (G.toFun a.1) j a.2 (y + z) at h
    rw [add_sub_cancel_right] at h
    exact h
  unfold fairTiledStreamCurrentValue
  change fullStreamData (G.toFun (augTranslate z a.1))
    (fun j y => tiledGradientData U ν hν P (G.toFun (augTranslate z a.1)) j
      (a.2 - offsetCast U z) y) i (x - z) = _
  rw [hF, hG]
  exact fullStreamData_translate (G.toFun a.1)
    (fun j y => fairTiledMinimizingValue G U ν hν P j a y) i z x

lemma fairTiledGradient_cellHEdgePoint
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Ω × GridOffset U) (e : Rect.HEdge U) :
    fairTiledGradientValue G U ν hν P 0 a (cellHEdgePoint U a.2 e) =
      Rect.gradient U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) P).1 (Sum.inl e) := by
  change augmentedTiledPotentialValue G U ν hν P a
      (cellHEdgePoint U a.2 e + step 0) -
    augmentedTiledPotentialValue G U ν hν P a (cellHEdgePoint U a.2 e) = _
  rw [cellHEdgePoint_add_step]
  unfold cellHEdgePoint
  rw [augmentedTiledPotentialValue_cellVertexPoint,
    augmentedTiledPotentialValue_cellVertexPoint]
  rfl

lemma fairTiledGradient_cellVEdgePoint
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Ω × GridOffset U) (e : Rect.VEdge U) :
    fairTiledGradientValue G U ν hν P 1 a (cellVEdgePoint U a.2 e) =
      Rect.gradient U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) P).1 (Sum.inr e) := by
  change augmentedTiledPotentialValue G U ν hν P a
      (cellVEdgePoint U a.2 e + step 1) -
    augmentedTiledPotentialValue G U ν hν P a (cellVEdgePoint U a.2 e) = _
  rw [cellVEdgePoint_add_step]
  unfold cellVEdgePoint
  rw [augmentedTiledPotentialValue_cellVertexPoint,
    augmentedTiledPotentialValue_cellVertexPoint]
  rfl

lemma fairTiledMinimizingValue_zero_eq_datum_add_gradient
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) :
    fairTiledMinimizingValue G U ν hν P i a 0 =
      (WithLp.fst P).ofLp i + fairTiledGradientValue G U ν hν P i a 0 := by
  fin_cases i
  · change tiledGradientData U ν hν P (G.toFun a.1) 0 a.2 0 = _
    rw [tiledGradientData_horizontal_current]
    let e := gridHEdge U a.2 0
    have hpot := fairTiledGradient_cellHEdgePoint G U ν hν P a e
    have he : cellHEdgePoint U a.2 e = 0 := cellHEdgePoint_gridHEdge_zero U a.2
    rw [he] at hpot
    change cellGradientData U ν hν P (G.toFun a.1) a.2 0 (Sum.inl e) =
      (WithLp.fst P).ofLp 0 + fairTiledGradientValue G U ν hν P 0 a 0
    rw [hpot]
    exact congrFun (gradient_localPotential U ν hν
      (augmentedCellFaceData G U a 0) P) (Sum.inl e)
  · change tiledGradientData U ν hν P (G.toFun a.1) 1 a.2 0 = _
    rw [tiledGradientData_vertical_current]
    let e := gridVEdge U a.2 0
    have hpot := fairTiledGradient_cellVEdgePoint G U ν hν P a e
    have he : cellVEdgePoint U a.2 e = 0 := cellVEdgePoint_gridVEdge_zero U a.2
    rw [he] at hpot
    change cellGradientData U ν hν P (G.toFun a.1) a.2 0 (Sum.inr e) =
      (WithLp.fst P).ofLp 1 + fairTiledGradientValue G U ν hν P 1 a 0
    rw [hpot]
    exact congrFun (gradient_localPotential U ν hν
      (augmentedCellFaceData G U a 0) P) (Sum.inr e)

lemma fairTiledMinimizingValue_eq_datum_add_gradient
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) (x : Lattice) :
    fairTiledMinimizingValue G U ν hν P i a x =
      (WithLp.fst P).ofLp i + fairTiledGradientValue G U ν hν P i a x := by
  have h := fairTiledMinimizingValue_zero_eq_datum_add_gradient G U ν hν P i
    (augmentedJointTranslate U x a)
  have hF := fairTiledMinimizingValue_translate G U ν hν P i x x a
  have hg := fairTiledGradientValue_translate G U ν hν P i x x a
  simp only [sub_self] at hF hg
  rw [hF, hg] at h
  exact h

lemma fairTiledMinimizing_divergence
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Ω × GridOffset U) (x : Lattice) :
    fairCurrentDivergenceValue (fairTiledMinimizingValue G U ν hν P) a x =
      fairCurrentDivergenceValue (fairTiledGradientValue G U ν hν P) a x := by
  unfold fairCurrentDivergenceValue currentDivergenceData
  dsimp only
  rw [fairTiledMinimizingValue_eq_datum_add_gradient,
    fairTiledMinimizingValue_eq_datum_add_gradient,
    fairTiledMinimizingValue_eq_datum_add_gradient,
    fairTiledMinimizingValue_eq_datum_add_gradient]
  ring

lemma fair_tiled_residual_divergence
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Ω × GridOffset U) (x : Lattice) :
    ν * fairCurrentDivergenceValue (augmentedResidualZValue G U ν hν P) a x =
      ν * fairCurrentDivergenceValue (fairTiledMinimizingValue G U ν hν P) a x +
        fairCurrentDivergenceValue (fairTiledStreamCurrentValue G U ν hν P) a x -
        fairCurrentDivergenceValue (fairTiledFluxValue G U ν hν P) a x := by
  have h0 := tiled_fullStream_residual U ν hν P (G.toFun a.1) 0 a.2 x
  have h0' := tiled_fullStream_residual U ν hν P (G.toFun a.1) 0 a.2 (x - step 0)
  have h1 := tiled_fullStream_residual U ν hν P (G.toFun a.1) 1 a.2 x
  have h1' := tiled_fullStream_residual U ν hν P (G.toFun a.1) 1 a.2 (x - step 1)
  rw [← tiledResidualZData_eq] at h0 h0' h1 h1'
  change ν * fairTiledMinimizingValue G U ν hν P 0 a x +
      fairTiledStreamCurrentValue G U ν hν P 0 a x -
      fairTiledFluxValue G U ν hν P 0 a x =
    ν * augmentedResidualZValue G U ν hν P 0 a x at h0
  change ν * fairTiledMinimizingValue G U ν hν P 0 a (x - step 0) +
      fairTiledStreamCurrentValue G U ν hν P 0 a (x - step 0) -
      fairTiledFluxValue G U ν hν P 0 a (x - step 0) =
    ν * augmentedResidualZValue G U ν hν P 0 a (x - step 0) at h0'
  change ν * fairTiledMinimizingValue G U ν hν P 1 a x +
      fairTiledStreamCurrentValue G U ν hν P 1 a x -
      fairTiledFluxValue G U ν hν P 1 a x =
    ν * augmentedResidualZValue G U ν hν P 1 a x at h1
  change ν * fairTiledMinimizingValue G U ν hν P 1 a (x - step 1) +
      fairTiledStreamCurrentValue G U ν hν P 1 a (x - step 1) -
      fairTiledFluxValue G U ν hν P 1 a (x - step 1) =
    ν * augmentedResidualZValue G U ν hν P 1 a (x - step 1) at h1'
  unfold fairCurrentDivergenceValue currentDivergenceData
  linear_combination h0 - h0' + h1 - h1'

lemma fairTiledFlux_divergence
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Ω × GridOffset U) (x : Lattice) :
    fairCurrentDivergenceValue (fairTiledFluxValue G U ν hν P) a x = 0 := by
  exact tiledFluxData_divergence U ν hν P (G.toFun a.1) a.2 x

/-- The defect-free finite-cell corrector identity on the original augmented
phase and independent-offset carrier. -/
theorem fair_tiled_truncatedScaledCorrector_eq
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (m ν : ℝ)
    (hν : 0 < ν) (P : Datum2) (a : Ω × GridOffset U) (x : Lattice) :
    m * augmentedTiledPotentialValue G U ν hν P a x +
        ν * fairCurrentDivergenceValue (fairTiledGradientValue G U ν hν P) a x +
        fairCurrentDivergenceValue (fairTiledStreamCurrentValue G U ν hν P) a x =
      m * augmentedTiledPotentialValue G U ν hν P a x +
        ν * fairCurrentDivergenceValue (augmentedResidualZValue G U ν hν P) a x := by
  have h := fair_tiled_residual_divergence G U ν hν P a x
  rw [fairTiledMinimizing_divergence, fairTiledFlux_divergence, sub_zero] at h
  linear_combination -h

/-- Complex `L²` inclusion of a measurable real observable with a uniform bound. -/
noncomputable def fairRealL2OfBound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ a, ‖f a‖ ≤ C) : Lp ℂ 2 μ := by
  have hf' : MemLp (fun a => (f a : ℂ)) 2 μ :=
    MemLp.of_bound (Complex.measurable_ofReal.comp hf).aestronglyMeasurable C
      (ae_of_all _ (fun a => by
        rw [Complex.norm_real]
        exact hC a))
  exact hf'.toLp _

lemma coeFn_fairRealL2OfBound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ a, ‖f a‖ ≤ C) :
    fairRealL2OfBound (μ := μ) f hf C hC =ᵐ[μ] fun a => (f a : ℂ) := by
  unfold fairRealL2OfBound
  exact MemLp.coeFn_toLp _

/-- A common bound for the full minimizing field, including its datum. -/
noncomputable def fairTiledMinimizingBound
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (ν : ℝ) (P : Datum2) : ℝ :=
  ‖P‖ + 2 * augmentedLocalPotentialBound G U ν P

/-- The corresponding bound for either component of the cutoff stream. -/
noncomputable def fairTiledStreamCurrentBound
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (ν : ℝ) (P : Datum2) : ℝ :=
  2 * G.bound * fairTiledMinimizingBound G U ν P

lemma abs_fairTiledGradientValue_le
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) (x : Lattice) :
    |fairTiledGradientValue G U ν hν P i a x| ≤
      2 * augmentedLocalPotentialBound G U ν P := by
  calc
    |fairTiledGradientValue G U ν hν P i a x| ≤
        |augmentedTiledPotentialValue G U ν hν P a (x + step i)| +
          |augmentedTiledPotentialValue G U ν hν P a x| := abs_sub _ _
    _ ≤ augmentedLocalPotentialBound G U ν P +
        augmentedLocalPotentialBound G U ν P := add_le_add
      (by simpa only [Real.norm_eq_abs] using
        norm_augmentedTiledPotentialValue_le G U ν hν P a (x + step i))
      (by simpa only [Real.norm_eq_abs] using
        norm_augmentedTiledPotentialValue_le G U ν hν P a x)
    _ = 2 * augmentedLocalPotentialBound G U ν P := by ring

lemma abs_fairTiledMinimizingValue_le
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) (x : Lattice) :
    |fairTiledMinimizingValue G U ν hν P i a x| ≤
      fairTiledMinimizingBound G U ν P := by
  rw [fairTiledMinimizingValue_eq_datum_add_gradient]
  have hd : |(WithLp.fst P).ofLp i| ≤ ‖P‖ := by
    calc
      |(WithLp.fst P).ofLp i| = ‖(WithLp.fst P).ofLp i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖WithLp.fst P‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖P‖ := WithLp.norm_fst_le _ P
  calc
    |(WithLp.fst P).ofLp i + fairTiledGradientValue G U ν hν P i a x| ≤
        |(WithLp.fst P).ofLp i| + |fairTiledGradientValue G U ν hν P i a x| :=
      abs_add_le _ _
    _ ≤ ‖P‖ + 2 * augmentedLocalPotentialBound G U ν P :=
      add_le_add hd (abs_fairTiledGradientValue_le G U ν hν P i a x)

lemma measurable_fairTiledMinimizingValue
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    Measurable (fun a : Ω × GridOffset U => fairTiledMinimizingValue G U ν hν P i a x) := by
  have heq : (fun a : Ω × GridOffset U => fairTiledMinimizingValue G U ν hν P i a x) =
      (fun a => (WithLp.fst P).ofLp i +
        (augmentedTiledPotentialValue G U ν hν P a (x + step i) -
          augmentedTiledPotentialValue G U ν hν P a x)) := by
    funext a
    exact fairTiledMinimizingValue_eq_datum_add_gradient G U ν hν P i a x
  rw [heq]
  exact measurable_const.add ((measurable_augmentedTiledPotentialValue G U ν hν P
    (x + step i)).sub (measurable_augmentedTiledPotentialValue G U ν hν P x))

lemma measurable_fairTiledStreamCurrentValue_aux
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (j k : Axis) (x : Lattice) :
    Measurable (fun a : Ω × GridOffset U => G.toFun a.1 x *
      ((fairTiledMinimizingValue G U ν hν P j a x +
        fairTiledMinimizingValue G U ν hν P j a (x + step k)) / 2)) := by
  exact ((G.measurable_toFun x).comp measurable_fst).mul
    (((measurable_fairTiledMinimizingValue G U ν hν P j x).add
      (measurable_fairTiledMinimizingValue G U ν hν P j (x + step k))).div_const 2)

lemma measurable_fairTiledStreamCurrentValue
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    Measurable (fun a : Ω × GridOffset U => fairTiledStreamCurrentValue G U ν hν P i a x) := by
  fin_cases i
  · change Measurable (fun a : Ω × GridOffset U =>
      -(G.toFun a.1 x *
          ((fairTiledMinimizingValue G U ν hν P 1 a x +
            fairTiledMinimizingValue G U ν hν P 1 a (x + step 0)) / 2) +
        G.toFun a.1 (x - step 1) *
          ((fairTiledMinimizingValue G U ν hν P 1 a (x - step 1) +
            fairTiledMinimizingValue G U ν hν P 1 a (x - step 1 + step 0)) / 2)))
    exact ((measurable_fairTiledStreamCurrentValue_aux G U ν hν P 1 0 x).add
      (measurable_fairTiledStreamCurrentValue_aux G U ν hν P 1 0 (x - step 1))).neg
  · change Measurable (fun a : Ω × GridOffset U =>
      G.toFun a.1 (x - step 0) *
          ((fairTiledMinimizingValue G U ν hν P 0 a (x - step 0) +
            fairTiledMinimizingValue G U ν hν P 0 a (x - step 0 + step 1)) / 2) +
        G.toFun a.1 x *
          ((fairTiledMinimizingValue G U ν hν P 0 a x +
            fairTiledMinimizingValue G U ν hν P 0 a (x + step 1)) / 2))
    exact (measurable_fairTiledStreamCurrentValue_aux G U ν hν P 0 1 (x - step 0)).add
      (measurable_fairTiledStreamCurrentValue_aux G U ν hν P 0 1 x)

lemma abs_fairTiledStreamCurrentValue_le
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) (x : Lattice) :
    ‖fairTiledStreamCurrentValue G U ν hν P i a x‖ ≤
      fairTiledStreamCurrentBound G U ν P := by
  let K := fairTiledMinimizingBound G U ν P
  let F : Axis → Lattice → ℝ := fun j y =>
    fairTiledMinimizingValue G U ν hν P j a y
  have hF (j : Axis) (y : Lattice) : |F j y| ≤ K :=
    abs_fairTiledMinimizingValue_le G U ν hν P j a y
  have hA (y : Lattice) : |fullFaceA F y| ≤ K := by
    have htri := abs_add_le (F 0 y) (F 0 (y + step 1))
    have hsum : |F 0 y + F 0 (y + step 1)| ≤ K + K :=
      htri.trans (add_le_add (hF 0 y) (hF 0 (y + step 1)))
    unfold fullFaceA
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    nlinarith [hsum]
  have hB (y : Lattice) : |fullFaceB F y| ≤ K := by
    have htri := abs_add_le (F 1 y) (F 1 (y + step 0))
    have hsum : |F 1 y + F 1 (y + step 0)| ≤ K + K :=
      htri.trans (add_le_add (hF 1 y) (hF 1 (y + step 0)))
    unfold fullFaceB
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    nlinarith [hsum]
  have hG : 0 ≤ G.bound :=
    (norm_nonneg (G.toFun a.1 0)).trans (G.norm_le a.1 0)
  have hH (y : Lattice) : |G.toFun a.1 y| ≤ G.bound := by
    simpa only [Real.norm_eq_abs] using G.norm_le a.1 y
  have hmulA (y z : Lattice) : |G.toFun a.1 y * fullFaceA F z| ≤ G.bound * K := by
    rw [abs_mul]
    exact mul_le_mul (hH y) (hA z) (abs_nonneg _) hG
  have hmulB (y z : Lattice) : |G.toFun a.1 y * fullFaceB F z| ≤ G.bound * K := by
    rw [abs_mul]
    exact mul_le_mul (hH y) (hB z) (abs_nonneg _) hG
  change |fairTiledStreamCurrentValue G U ν hν P i a x| ≤ _
  fin_cases i
  · change |-(G.toFun a.1 x * fullFaceB F x +
      G.toFun a.1 (x - step 1) * fullFaceB F (x - step 1))| ≤ _
    rw [abs_neg]
    calc
      |G.toFun a.1 x * fullFaceB F x +
          G.toFun a.1 (x - step 1) * fullFaceB F (x - step 1)| ≤
          |G.toFun a.1 x * fullFaceB F x| +
            |G.toFun a.1 (x - step 1) * fullFaceB F (x - step 1)| := abs_add_le _ _
      _ ≤ G.bound * K + G.bound * K :=
        add_le_add (hmulB x x) (hmulB (x - step 1) (x - step 1))
      _ = fairTiledStreamCurrentBound G U ν P := by
        unfold fairTiledStreamCurrentBound K
        ring
  · change |G.toFun a.1 (x - step 0) * fullFaceA F (x - step 0) +
      G.toFun a.1 x * fullFaceA F x| ≤ _
    calc
      |G.toFun a.1 (x - step 0) * fullFaceA F (x - step 0) +
          G.toFun a.1 x * fullFaceA F x| ≤
          |G.toFun a.1 (x - step 0) * fullFaceA F (x - step 0)| +
            |G.toFun a.1 x * fullFaceA F x| := abs_add_le _ _
      _ ≤ G.bound * K + G.bound * K :=
        add_le_add (hmulA (x - step 0) (x - step 0)) (hmulA x x)
      _ = fairTiledStreamCurrentBound G U ν P := by
        unfold fairTiledStreamCurrentBound K
        ring

/-- The actual finite-cutoff stream current as a bounded joint `L²` vector. -/
noncomputable def fairTiledStreamCurrentL2
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    Lp ℂ 2 ((law D).prod (offsetLaw U)) :=
  fairRealL2OfBound
    (fun a => fairTiledStreamCurrentValue G U ν hν P i a x)
    (measurable_fairTiledStreamCurrentValue G U ν hν P i x)
    (fairTiledStreamCurrentBound G U ν P)
    (fun a => abs_fairTiledStreamCurrentValue_le G U ν hν P i a x)

lemma coeFn_fairTiledStreamCurrentL2
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    fairTiledStreamCurrentL2 G D U ν hν P i x =ᵐ[(law D).prod (offsetLaw U)]
      fun a => (fairTiledStreamCurrentValue G U ν hν P i a x : ℂ) := by
  exact coeFn_fairRealL2OfBound _ _ _ _

lemma fairJointTranslateL_fairTiledStreamCurrentL2
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (z x : Lattice) :
    fairJointTranslateL D U z (fairTiledStreamCurrentL2 G D U ν hν P i x) =
      fairTiledStreamCurrentL2 G D U ν hν P i (x + z) := by
  apply Lp.ext
  filter_upwards [coeFn_fairJointTranslateL D U z
      (fairTiledStreamCurrentL2 G D U ν hν P i x),
    coeFn_fairTiledStreamCurrentL2 G D U ν hν P i (x + z),
    (measurePreserving_augmentedCellJointTranslate D U z).quasiMeasurePreserving.ae
      (coeFn_fairTiledStreamCurrentL2 G D U ν hν P i x)] with a htrans hright hleft
  rw [htrans, hleft, hright]
  exact congrArg (fun r : ℝ => (r : ℂ)) (by
    simpa only [add_sub_cancel_right] using
      fairTiledStreamCurrentValue_translate G U ν hν P i z (x + z) a)

/-- Forward gradient of the tiled potential as a joint `L²` vector. -/
noncomputable def fairTiledGradientL2
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    Lp ℂ 2 ((law D).prod (offsetLaw U)) :=
  augmentedTiledPotentialL2 G U ν hν P (x + step i) -
    augmentedTiledPotentialL2 G U ν hν P x

lemma coeFn_fairTiledGradientL2
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    fairTiledGradientL2 G D U ν hν P i x =ᵐ[(law D).prod (offsetLaw U)]
      fun a => (fairTiledGradientValue G U ν hν P i a x : ℂ) := by
  unfold fairTiledGradientL2
  filter_upwards [Lp.coeFn_sub (augmentedTiledPotentialL2 G U ν hν P (x + step i))
      (augmentedTiledPotentialL2 G U ν hν P x),
    coeFn_augmentedTiledPotentialL2 G U ν hν P (x + step i),
    coeFn_augmentedTiledPotentialL2 G U ν hν P x] with a hsub hi hx
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hi, hx]
  simp only [fairTiledGradientValue, Complex.ofReal_sub]

lemma fairJointTranslateL_fairTiledGradientL2
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (z x : Lattice) :
    fairJointTranslateL D U z (fairTiledGradientL2 G D U ν hν P i x) =
      fairTiledGradientL2 G D U ν hν P i (x + z) := by
  unfold fairTiledGradientL2
  rw [map_sub, fairJointTranslateL_augmentedTiledPotentialL2,
    fairJointTranslateL_augmentedTiledPotentialL2]
  congr 2
  abel

lemma fairJointTranslateL_augmentedResidualZL2OfFiniteRange
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (D : StationaryModel) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (z x : Lattice) :
    fairJointTranslateL D U z (augmentedResidualZL2OfFiniteRange G hrange D U ν hν P i x) =
      augmentedResidualZL2OfFiniteRange G hrange D U ν hν P i (x + z) := by
  apply Lp.ext
  filter_upwards [coeFn_fairJointTranslateL D U z
      (augmentedResidualZL2OfFiniteRange G hrange D U ν hν P i x),
    coeFn_augmentedResidualZL2OfFiniteRange G hrange D U ν hν P i (x + z),
    (measurePreserving_augmentedCellJointTranslate D U z).quasiMeasurePreserving.ae
      (coeFn_augmentedResidualZL2OfFiniteRange G hrange D U ν hν P i x)]
    with a htrans hright hleft
  rw [htrans, hleft, hright]
  exact congrArg (fun r : ℝ => (r : ℂ)) (by
    simpa only [add_sub_cancel_right] using
      augmentedResidualZValue_translate G U ν hν P i z (x + z) a)

/-- Backward divergence on the fair augmented joint `L²` space. -/
noncomputable def fairJointBackwardDivergence (D : StationaryModel) (U : Rect)
    (Z0 Z1 : Lp ℂ 2 ((law D).prod (offsetLaw U))) :
    Lp ℂ 2 ((law D).prod (offsetLaw U)) :=
  (fairJointTranslateL D U (-step 0) Z0 - Z0) +
    (fairJointTranslateL D U (-step 1) Z1 - Z1)

lemma coeFn_fairJointBackwardDivergence
    (D : StationaryModel) {U : Rect}
    (Z0 Z1 : Lp ℂ 2 ((law D).prod (offsetLaw U)))
    (F0 F1 : (Ω × GridOffset U) → Lattice → ℝ)
    (hZ0 : Z0 =ᵐ[(law D).prod (offsetLaw U)] fun a => (F0 a 0 : ℂ))
    (hZ1 : Z1 =ᵐ[(law D).prod (offsetLaw U)] fun a => (F1 a 0 : ℂ))
    (hF0 : ∀ z x a, F0 (augmentedJointTranslate U z a) (x - z) = F0 a x)
    (hF1 : ∀ z x a, F1 (augmentedJointTranslate U z a) (x - z) = F1 a x) :
    fairJointBackwardDivergence D U Z0 Z1 =ᵐ[(law D).prod (offsetLaw U)]
      fun a => ((F0 a (0 - step 0) - F0 a 0 +
        (F1 a (0 - step 1) - F1 a 0) : ℝ) : ℂ) := by
  unfold fairJointBackwardDivergence
  filter_upwards [
    Lp.coeFn_add (fairJointTranslateL D U (-step 0) Z0 - Z0)
      (fairJointTranslateL D U (-step 1) Z1 - Z1),
    Lp.coeFn_sub (fairJointTranslateL D U (-step 0) Z0) Z0,
    Lp.coeFn_sub (fairJointTranslateL D U (-step 1) Z1) Z1,
    coeFn_fairJointTranslateL D U (-step 0) Z0,
    coeFn_fairJointTranslateL D U (-step 1) Z1,
    (measurePreserving_augmentedCellJointTranslate D U (-step 0)).quasiMeasurePreserving.ae hZ0,
    (measurePreserving_augmentedCellJointTranslate D U (-step 1)).quasiMeasurePreserving.ae hZ1,
    hZ0, hZ1] with a hadd hsub0 hsub1 ht0 ht1 hback0 hback1 hzero0 hzero1
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hsub0, hsub1]
  simp only [Pi.sub_apply]
  rw [ht0, ht1, hback0, hback1, hzero0, hzero1]
  have hc0 := hF0 (-step 0) (-step 0) a
  have hc1 := hF1 (-step 1) (-step 1) a
  simp only [sub_self] at hc0 hc1
  rw [hc0, hc1]
  push_cast
  ring

/-- Joint `L²` form of the augmented truncated corrector equation. -/
theorem joint_fair_tiled_truncatedScaledCorrector_eq
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (D : StationaryModel) (U : Rect) (m ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (m : ℂ) • augmentedTiledPotentialL2 G U ν hν P 0 +
        (ν : ℂ) • fairJointBackwardDivergence D U
          (fairTiledGradientL2 G D U ν hν P 0 0)
          (fairTiledGradientL2 G D U ν hν P 1 0) +
        fairJointBackwardDivergence D U
          (fairTiledStreamCurrentL2 G D U ν hν P 0 0)
          (fairTiledStreamCurrentL2 G D U ν hν P 1 0) =
      (m : ℂ) • augmentedTiledPotentialL2 G U ν hν P 0 +
        (ν : ℂ) • fairJointBackwardDivergence D U
          (augmentedResidualZL2OfFiniteRange G hrange D U ν hν P 0 0)
          (augmentedResidualZL2OfFiniteRange G hrange D U ν hν P 1 0) := by
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_add
      ((m : ℂ) • augmentedTiledPotentialL2 G U ν hν P 0 +
        (ν : ℂ) • fairJointBackwardDivergence D U
          (fairTiledGradientL2 G D U ν hν P 0 0)
          (fairTiledGradientL2 G D U ν hν P 1 0))
      (fairJointBackwardDivergence D U
        (fairTiledStreamCurrentL2 G D U ν hν P 0 0)
        (fairTiledStreamCurrentL2 G D U ν hν P 1 0)),
    Lp.coeFn_add ((m : ℂ) • augmentedTiledPotentialL2 G U ν hν P 0)
      ((ν : ℂ) • fairJointBackwardDivergence D U
        (fairTiledGradientL2 G D U ν hν P 0 0)
        (fairTiledGradientL2 G D U ν hν P 1 0)),
    Lp.coeFn_add ((m : ℂ) • augmentedTiledPotentialL2 G U ν hν P 0)
      ((ν : ℂ) • fairJointBackwardDivergence D U
        (augmentedResidualZL2OfFiniteRange G hrange D U ν hν P 0 0)
        (augmentedResidualZL2OfFiniteRange G hrange D U ν hν P 1 0)),
    Lp.coeFn_smul (m : ℂ) (augmentedTiledPotentialL2 G U ν hν P 0),
    Lp.coeFn_smul (ν : ℂ) (fairJointBackwardDivergence D U
      (fairTiledGradientL2 G D U ν hν P 0 0) (fairTiledGradientL2 G D U ν hν P 1 0)),
    Lp.coeFn_smul (ν : ℂ) (fairJointBackwardDivergence D U
      (augmentedResidualZL2OfFiniteRange G hrange D U ν hν P 0 0)
      (augmentedResidualZL2OfFiniteRange G hrange D U ν hν P 1 0)),
    coeFn_augmentedTiledPotentialL2 G U ν hν P 0,
    coeFn_fairJointBackwardDivergence D _ _
      (fairTiledGradientValue G U ν hν P 0) (fairTiledGradientValue G U ν hν P 1)
      (coeFn_fairTiledGradientL2 G D U ν hν P 0 0)
      (coeFn_fairTiledGradientL2 G D U ν hν P 1 0)
      (fairTiledGradientValue_translate G U ν hν P 0)
      (fairTiledGradientValue_translate G U ν hν P 1),
    coeFn_fairJointBackwardDivergence D _ _
      (fairTiledStreamCurrentValue G U ν hν P 0)
      (fairTiledStreamCurrentValue G U ν hν P 1)
      (coeFn_fairTiledStreamCurrentL2 G D U ν hν P 0 0)
      (coeFn_fairTiledStreamCurrentL2 G D U ν hν P 1 0)
      (fairTiledStreamCurrentValue_translate G U ν hν P 0)
      (fairTiledStreamCurrentValue_translate G U ν hν P 1),
    coeFn_fairJointBackwardDivergence D _ _
      (augmentedResidualZValue G U ν hν P 0) (augmentedResidualZValue G U ν hν P 1)
      (coeFn_augmentedResidualZL2OfFiniteRange G hrange D U ν hν P 0 0)
      (coeFn_augmentedResidualZL2OfFiniteRange G hrange D U ν hν P 1 0)
      (augmentedResidualZValue_translate G U ν hν P 0)
      (augmentedResidualZValue_translate G U ν hν P 1)]
    with a hadd hleft hright hm hnG hnR hu hgrad hstream hres
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hleft, hright]
  simp only [Pi.add_apply]
  rw [hm, hnG, hnR]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hu, hgrad, hstream, hres]
  have h := congrArg (fun r : ℝ => (r : ℂ))
    (fair_tiled_truncatedScaledCorrector_eq G U m ν hν P a 0)
  unfold fairCurrentDivergenceValue currentDivergenceData at h
  push_cast at h ⊢
  exact h

/-- The fair adjoint marginal converts backward joint divergence to the exact
base forward divergence, with the original phases and signs. -/
theorem fairEnvironmentMarginal_backwardDivergence
    (D : StationaryModel) (U : Rect)
    (Z0 Z1 : Lp ℂ 2 ((law D).prod (offsetLaw U))) :
    fairEnvironmentMarginal D U (fairJointBackwardDivergence D U Z0 Z1) =
      D.forwardDivergence (fairEnvironmentMarginal D U Z0)
        (fairEnvironmentMarginal D U Z1) := by
  rw [forwardDivergence_eq]
  simp [fairJointBackwardDivergence, StationaryModel.difference,
    fairEnvironmentMarginal_commute_translate]

lemma fairEnvironmentMarginal_fairTiledGradientL2
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) :
    fairEnvironmentMarginal D U (fairTiledGradientL2 G D U ν hν P i 0) =
      D.difference (step i) (fairTiledTrial G D U ν hν P) := by
  simp only [fairTiledGradientL2, zero_add]
  have htrans := fairJointTranslateL_augmentedTiledPotentialL2 G D U ν hν P (step i) 0
  simp only [zero_add] at htrans
  rw [map_sub, ← htrans, fairEnvironmentMarginal_commute_translate]
  rfl

/-- Exact marginalized finite-cell equation before adding the actual stream. -/
theorem fairEnvironmentMarginal_tiled_truncatedScaledCorrector_eq
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (D : StationaryModel) (U : Rect) (m ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (m : ℂ) • fairTiledTrial G D U ν hν P +
        (ν : ℂ) • D.forwardDivergence
          (D.difference (step 0) (fairTiledTrial G D U ν hν P))
          (D.difference (step 1) (fairTiledTrial G D U ν hν P)) +
        fairEnvironmentMarginal D U (fairJointBackwardDivergence D U
          (fairTiledStreamCurrentL2 G D U ν hν P 0 0)
          (fairTiledStreamCurrentL2 G D U ν hν P 1 0)) =
      (m : ℂ) • fairTiledTrial G D U ν hν P +
        (ν : ℂ) • D.forwardDivergence
          (fairTiledResidualZero G hrange D U ν hν P)
          (fairTiledResidualOne G hrange D U ν hν P) := by
  have h := congrArg (fun v : Lp ℂ 2 ((law D).prod (offsetLaw U)) =>
    fairEnvironmentMarginal D U v)
    (joint_fair_tiled_truncatedScaledCorrector_eq G hrange D U m ν hν P)
  simp only [map_add, map_smul, fairEnvironmentMarginal_backwardDivergence,
    fairEnvironmentMarginal_fairTiledGradientL2] at h
  rw [fairEnvironmentMarginal_backwardDivergence]
  exact h

/-- Actual full base stream and forcing minus the marginalized literal cutoff
stream.  The base full stream is not represented by an unanchored height. -/
noncomputable def fairActualMinusCutoffResidual
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (xi : Axis → ℝ) : D.H :=
  D.fullStream (fairTiledTrial G D U ν hν P) + D.fullForcing xi -
    fairEnvironmentMarginal D U (fairJointBackwardDivergence D U
      (fairTiledStreamCurrentL2 G D U ν hν P 0 0)
      (fairTiledStreamCurrentL2 G D U ν hν P 1 0))

/-- The real base-corrector decomposition on the fair augmented carrier. -/
theorem fairTiledScaledStreamResidual_hdecomp
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (D : StationaryModel) (U : Rect) (m ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (xi : Axis → ℝ) :
    D.scaledStreamResidual m ν xi (fairTiledTrial G D U ν hν P) =
      (m : ℂ) • fairTiledTrial G D U ν hν P +
        ((ν : ℂ) • D.forwardDivergence
          (fairTiledResidualZero G hrange D U ν hν P)
          (fairTiledResidualOne G hrange D U ν hν P) +
          fairActualMinusCutoffResidual G D U ν hν P xi) := by
  have h := fairEnvironmentMarginal_tiled_truncatedScaledCorrector_eq
    G hrange D U m ν hν P
  rw [forwardDivergence_forward_differences] at h
  simp only [ContinuousLinearMap.comp_apply] at h
  unfold StationaryModel.scaledStreamResidual StationaryModel.scaledStreamMassiveOperator
    fairActualMinusCutoffResidual
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply]
  linear_combination (norm := module) h

/-- The same decomposition at the augmented mass `2 * lambda`. -/
theorem fairTiledScaledStreamResidual_hdecomp_two_lambda
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (D : StationaryModel) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (lambda : ℝ) :
    D.scaledStreamResidual (2 * lambda) ν (fun i => (WithLp.fst P).ofLp i)
        (fairTiledTrial G D U ν hν P) =
      ((2 * lambda : ℝ) : ℂ) • fairTiledTrial G D U ν hν P +
        ((ν : ℂ) • D.forwardDivergence
          (fairTiledResidualZero G hrange D U ν hν P)
          (fairTiledResidualOne G hrange D U ν hν P) +
          fairActualMinusCutoffResidual G D U ν hν P
            (fun i => (WithLp.fst P).ofLp i)) := by
  exact fairTiledScaledStreamResidual_hdecomp G hrange D U (2 * lambda) ν hν P _

/-- The omitted residual specialized to the actual cumulative fair cutoff. -/
noncomputable def cumulativeFairActualMinusCutoffResidual
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell) (ν : ℝ) (hν : 0 < ν)
    (p : EuclideanSpace ℝ (Fin 2)) : D.H :=
  fairActualMinusCutoffResidual (cumulativeAugmentedFaceField D hfinite Ncut) D
    (squareRect Ncell hNcell) ν hν (cumulativeFairDatum D hfinite Ncut hNcell ν hν p)
    (fun i => (WithLp.fst (cumulativeFairDatum D hfinite Ncut hNcell ν hν p)).ofLp i)

/-- The exact cumulative-fair base residual equation used by the common-scale
client, now with an explicit actual-minus-cutoff omitted residual. -/
theorem cumulativeFairScaledStreamResidual_hdecomp_two_lambda
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell) (ν : ℝ) (hν : 0 < ν)
    (p : EuclideanSpace ℝ (Fin 2)) (lambda : ℝ) :
    D.scaledStreamResidual (2 * lambda) ν
        (fun i => (WithLp.fst (cumulativeFairDatum D hfinite Ncut hNcell ν hν p)).ofLp i)
        (cumulativeFairTrial D hfinite Ncut hNcell ν hν p) =
      ((2 * lambda : ℝ) : ℂ) • cumulativeFairTrial D hfinite Ncut hNcell ν hν p +
        ((ν : ℂ) • D.forwardDivergence
          (cumulativeFairResidualZero D hfinite Ncut hNcell ν hν p)
          (cumulativeFairResidualOne D hfinite Ncut hNcell ν hν p) +
          cumulativeFairActualMinusCutoffResidual D hfinite Ncut hNcell ν hν p) := by
  exact fairTiledScaledStreamResidual_hdecomp_two_lambda
    (cumulativeAugmentedFaceField D hfinite Ncut)
    (cumulativeNormalized_finiteRange D hfinite Ncut) D (squareRect Ncell hNcell)
    ν hν (cumulativeFairDatum D hfinite Ncut hNcell ν hν p) lambda

end
end SquareIce.ComponentBandBridge.CumulativeFairBaseCorrector
