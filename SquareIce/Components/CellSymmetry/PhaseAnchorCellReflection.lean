import SquareIce.Components.CellSymmetry.BandCoarseReflection

set_option maxHeartbeats 400000

/-!
# Checkerboard-phase anchors under oriented cell reflection

Horizontal reflection sends the odd anchor `e=(1,0)` to `-e`.  The difference
`dσ = R(aσ)-aσ` is even: it is zero in phase zero and `(-2,0)` in phase one.
The resulting phase-value and cell identities below keep both the spatial and
grid-offset translations.  In particular, no fixed-cell scalarity or equality
in law between a marked band and its reflected seeds is asserted.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace SquareIce.CelisoReflection.PhaseResponse

open InfiniteVolume _root_.SquareIce.ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open BandResponse

noncomputable section

local instance phaseResponseNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance phaseResponseNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

/-- The even displacement of the checkerboard anchor under reflection. -/
def reflectionAnchorDisplacement (σ : InfiniteVolume.PhaseAugmented.Phase) : Lattice :=
  reflectPoint (phaseAnchor σ) - phaseAnchor σ

@[simp] lemma reflectionAnchorDisplacement_zero :
    reflectionAnchorDisplacement 0 = 0 := by
  simp [reflectionAnchorDisplacement]

lemma reflectionAnchorDisplacement_one :
    reflectionAnchorDisplacement 1 = (-2, 0) := by
  norm_num [reflectionAnchorDisplacement, phaseAnchor_one, phaseOneAnchor,
    reflectPoint]

lemma evenFace_reflectionAnchorDisplacement
    (σ : InfiniteVolume.PhaseAugmented.Phase) :
    EvenFace (reflectionAnchorDisplacement σ) := by
  rcases phase_anchor_eq_zero_or_one σ with rfl | rfl
  · simp [EvenFace]
  · rw [reflectionAnchorDisplacement_one]
    norm_num [EvenFace, Int.even_iff]

/-- The exact phase-value comparison.  Phase one requires the displayed
spatial shift as well as the translated reflected environment; environment
stationarity alone does not erase the spatial shift for arbitrary marked data. -/
theorem phaseValue_reflect_reanchor {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (x : Lattice) (ω : Environment) :
    (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B).phaseValue σ x ω =
      B.phaseValue σ (reflectPoint x - reflectionAnchorDisplacement σ)
        (translate (reflectionAnchorDisplacement σ) (reflectEnvironment ω)) := by
  rw [BandResponse.phaseValue_reflect]
  unfold ComponentBandBridge.ActualBandData.phaseValue
  rw [translate_translate]
  have hpoint : reflectPoint x - reflectionAnchorDisplacement σ - phaseAnchor σ =
      reflectPoint (x - phaseAnchor σ) := by
    apply Prod.ext <;> simp [reflectionAnchorDisplacement, reflectPoint]
    abel
  have henv : phaseAnchor σ + reflectionAnchorDisplacement σ =
      reflectPoint (phaseAnchor σ) := by
    dsimp [reflectionAnchorDisplacement]
    abel
  rw [hpoint, henv]

/-- Translation of a face restriction, with the offset moved by the same
lattice displacement. -/
lemma cellFaceData_sub_translate (U : Rect) (θ : GridOffset U) (x d : Lattice)
    (H : Lattice → ℝ) :
    cellFaceData U θ x (fun y => H (y - d)) =
      cellFaceData U (θ - offsetCast U d) (x - d) H := by
  funext f
  change H (cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ)) - d) =
    H (cellAnchor U (θ - offsetCast U d) (x - d) +
      ((f.1.val : ℤ), (f.2.val : ℤ)))
  congr 1
  have ha := cellAnchor_translate U θ x d
  rw [← ha]
  abel

/-- Literal phase-dependent face data on the actual offset cell. -/
def phaseCellFaceData {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (θ : GridOffset U) (x : Lattice) (ω : Environment) : Rect.Face U → ℝ :=
  cellFaceData U θ x (fun y => B.phaseValue σ y ω)

/-- Exact reflection of the literal phase cell.  All three compensating
translations are visible on the right: environment, offset and cell centre. -/
theorem phaseCellFaceData_reflect {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (θ : GridOffset U) (x : Lattice) (ω : Environment) :
    phaseCellFaceData (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B)
        σ U (reflectOffset U θ) (reflectPoint x) ω =
      reflectFaceHeight U
        (phaseCellFaceData B σ U
          (θ - offsetCast U (reflectionAnchorDisplacement σ))
          (x - reflectionAnchorDisplacement σ)
          (translate (reflectionAnchorDisplacement σ) (reflectEnvironment ω))) := by
  unfold phaseCellFaceData
  let d := reflectionAnchorDisplacement σ
  let ζ := translate d (reflectEnvironment ω)
  have hfun : (fun y =>
      (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B).phaseValue σ y ω) =
      (fun y => B.phaseValue σ (reflectPoint y - d) ζ) := by
    funext y
    exact phaseValue_reflect_reanchor B σ y ω
  rw [hfun]
  have hface := cellFaceData_reflect U θ x (fun z => B.phaseValue σ (z - d) ζ)
  refine hface.trans ?_
  exact congrArg (reflectFaceHeight U)
    (cellFaceData_sub_translate U θ x d (fun y => B.phaseValue σ y ζ))

/-- Translation as a measurable equivalence of a finite grid-offset torus. -/
def offsetTranslateEquiv (U : Rect) (d : Lattice) : GridOffset U ≃ᵐ GridOffset U where
  toFun θ := θ - offsetCast U d
  invFun θ := θ + offsetCast U d
  left_inv θ := by dsimp; abel
  right_inv θ := by dsimp; abel
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

@[simp] lemma offsetTranslateEquiv_apply (U : Rect) (d : Lattice) (θ : GridOffset U) :
    offsetTranslateEquiv U d θ = θ - offsetCast U d := rfl

/-- The actual uniform offset law is invariant under every lattice translation. -/
lemma measurePreserving_offsetTranslate (U : Rect) (d : Lattice) :
    MeasurePreserving (offsetTranslateEquiv U d) (offsetLaw U) (offsetLaw U) := by
  exact measurePreserving_uniform_measurableEquiv (offsetTranslateEquiv U d)

end
end SquareIce.CelisoReflection.PhaseResponse

namespace SquareIce.CelisoReflection.PhaseResponse

open InfiniteVolume _root_.SquareIce.ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open BandResponse

noncomputable section

/-- The literal normalized coarse response for one checkerboard phase. -/
def phaseBandCoarse {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice) (ω : Environment) :
    Datum2 →ₗ[ℝ] Datum2 :=
  coarseOperator ν hν
    (Rect.streamOperator U (phaseCellFaceData B σ U θ x ω))
    (datumConstant U) (Rect.potZero U) (Rect.solZero U)

/-- The negative-stream version required by oriented reflection. -/
def negPhaseBandCoarse {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice) (ω : Environment) :
    Datum2 →ₗ[ℝ] Datum2 :=
  coarseOperator ν hν
    (Rect.streamOperator U (-phaseCellFaceData B σ U θ x ω))
    (datumConstant U) (Rect.potZero U) (Rect.solZero U)

/-- Every phase-cell entry has exact oriented reflection covariance. -/
theorem negPhaseBandCoarse_reflect_inner {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (P Q : Datum2) :
    inner ℝ (pairEquiv GridReflection.reflectDatumAxis P)
      (negPhaseBandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B)
        σ U ν hν (reflectOffset U θ) (reflectPoint x) ω
        (pairEquiv GridReflection.reflectDatumAxis Q)) =
    inner ℝ P
      (phaseBandCoarse B σ U ν hν
        (θ - offsetCast U (reflectionAnchorDisplacement σ))
        (x - reflectionAnchorDisplacement σ)
        (translate (reflectionAnchorDisplacement σ) (reflectEnvironment ω)) Q) := by
  unfold negPhaseBandCoarse phaseBandCoarse
  rw [phaseCellFaceData_reflect]
  exact GridReflection.coarseOperator_reflect_inner U ν hν
    (phaseCellFaceData B σ U
      (θ - offsetCast U (reflectionAnchorDisplacement σ))
      (x - reflectionAnchorDisplacement σ)
      (translate (reflectionAnchorDisplacement σ) (reflectEnvironment ω))) P Q

lemma phaseBandCoarse_neg_pp {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair p 0) (phaseBandCoarse B σ U ν hν θ x ω (pair q 0)) =
      inner ℝ (pair p 0) (negPhaseBandCoarse B σ U ν hν θ x ω (pair q 0)) := by
  unfold phaseBandCoarse negPhaseBandCoarse
  rw [FiniteCell.SignSymmetry.Grid.streamOperator_neg]
  exact (FiniteCell.SignSymmetry.coarseOperator_neg_pp ν hν
    (Rect.streamOperator U (phaseCellFaceData B σ U θ x ω))
    (datumConstant U) (Rect.potZero U) (Rect.solZero U) p q).symm

lemma phaseBandCoarse_neg_qq {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair 0 p) (phaseBandCoarse B σ U ν hν θ x ω (pair 0 q)) =
      inner ℝ (pair 0 p) (negPhaseBandCoarse B σ U ν hν θ x ω (pair 0 q)) := by
  unfold phaseBandCoarse negPhaseBandCoarse
  rw [FiniteCell.SignSymmetry.Grid.streamOperator_neg]
  exact (FiniteCell.SignSymmetry.coarseOperator_neg_qq ν hν
    (Rect.streamOperator U (phaseCellFaceData B σ U θ x ω))
    (datumConstant U) (Rect.potZero U) (Rect.solZero U) p q).symm

/-- Phase-conditional potential/potential covariance on the positive literal
stream.  The compensated offset and centre remain explicit. -/
theorem phaseBandCoarse_reflect_pp {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (phaseBandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B)
        σ U ν hν (reflectOffset U θ) (reflectPoint x) ω
        (pair (GridReflection.reflectDatumAxis q) 0)) =
    inner ℝ (pair p 0)
      (phaseBandCoarse B σ U ν hν
        (θ - offsetCast U (reflectionAnchorDisplacement σ))
        (x - reflectionAnchorDisplacement σ)
        (translate (reflectionAnchorDisplacement σ) (reflectEnvironment ω))
        (pair q 0)) := by
  have hneg := negPhaseBandCoarse_reflect_inner B σ U ν hν θ x ω (pair p 0) (pair q 0)
  simp only [pairEquiv_reflectDatumAxis_pair_zero] at hneg
  exact (phaseBandCoarse_neg_pp
    (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B)
    σ U ν hν (reflectOffset U θ) (reflectPoint x) ω
    (GridReflection.reflectDatumAxis p) (GridReflection.reflectDatumAxis q)).trans hneg

/-- Phase-conditional flux/flux covariance on the positive literal stream. -/
theorem phaseBandCoarse_reflect_qq {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
      (phaseBandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B)
        σ U ν hν (reflectOffset U θ) (reflectPoint x) ω
        (pair 0 (GridReflection.reflectDatumAxis q))) =
    inner ℝ (pair 0 p)
      (phaseBandCoarse B σ U ν hν
        (θ - offsetCast U (reflectionAnchorDisplacement σ))
        (x - reflectionAnchorDisplacement σ)
        (translate (reflectionAnchorDisplacement σ) (reflectEnvironment ω))
        (pair 0 q)) := by
  have hneg := negPhaseBandCoarse_reflect_inner B σ U ν hν θ x ω (pair 0 p) (pair 0 q)
  simp only [pairEquiv_reflectDatumAxis_zero_pair] at hneg
  exact (phaseBandCoarse_neg_qq
    (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B)
    σ U ν hν (reflectOffset U θ) (reflectPoint x) ω
    (GridReflection.reflectDatumAxis p) (GridReflection.reflectDatumAxis q)).trans hneg

/-- Change variables by reflection followed by one fixed translation.  No
integrability hypothesis is needed for this equality of Bochner integrals. -/
lemma integral_translate_reflect {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ) (d : Lattice)
    (htrans : MeasurePreserving (translate d) μ μ) (f : Environment → ℝ) :
    (∫ ω, f (translate d (reflectEnvironment ω)) ∂μ) = ∫ ω, f ω ∂μ := by
  have hr := MeasurePreserving.integral_comp'
    (f := reflectMeasurableEquiv) hreflect (fun ω => f (translate d ω))
  have ht := MeasurePreserving.integral_comp'
    (f := InfiniteVolume.translateEquiv d) htrans f
  exact hr.trans ht

/-- Uniform-offset change of variables for a lattice shift. -/
lemma integral_offsetTranslate (U : Rect) (d : Lattice) (f : GridOffset U → ℝ) :
    (∫ θ, f (θ - offsetCast U d) ∂offsetLaw U) = ∫ θ, f θ ∂offsetLaw U := by
  exact MeasurePreserving.integral_comp'
    (f := offsetTranslateEquiv U d) (measurePreserving_offsetTranslate U d) f

/-- Expected phase-conditional pp covariance at a fixed offset. -/
theorem integral_phaseBandCoarse_reflect_pp {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (hstat : ∀ z : Lattice, MeasurePreserving (translate z) μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (phaseBandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B)
        σ U ν hν (reflectOffset U θ) (reflectPoint x) ω
        (pair (GridReflection.reflectDatumAxis q) 0)) ∂μ) =
    ∫ ω, inner ℝ (pair p 0)
      (phaseBandCoarse B σ U ν hν
        (θ - offsetCast U (reflectionAnchorDisplacement σ))
        (x - reflectionAnchorDisplacement σ) ω (pair q 0)) ∂μ := by
  let d := reflectionAnchorDisplacement σ
  let f : Environment → ℝ := fun ζ => inner ℝ (pair p 0)
    (phaseBandCoarse B σ U ν hν (θ - offsetCast U d) (x - d) ζ (pair q 0))
  calc
    _ = ∫ ω, f (translate d (reflectEnvironment ω)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => phaseBandCoarse_reflect_pp B σ U ν hν θ x ω p q)
    _ = _ := integral_translate_reflect hreflect d (hstat d) f

/-- Expected phase-conditional qq covariance at a fixed offset. -/
theorem integral_phaseBandCoarse_reflect_qq {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (hstat : ∀ z : Lattice, MeasurePreserving (translate z) μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
      (phaseBandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B)
        σ U ν hν (reflectOffset U θ) (reflectPoint x) ω
        (pair 0 (GridReflection.reflectDatumAxis q))) ∂μ) =
    ∫ ω, inner ℝ (pair 0 p)
      (phaseBandCoarse B σ U ν hν
        (θ - offsetCast U (reflectionAnchorDisplacement σ))
        (x - reflectionAnchorDisplacement σ) ω (pair 0 q)) ∂μ := by
  let d := reflectionAnchorDisplacement σ
  let f : Environment → ℝ := fun ζ => inner ℝ (pair 0 p)
    (phaseBandCoarse B σ U ν hν (θ - offsetCast U d) (x - d) ζ (pair 0 q))
  calc
    _ = ∫ ω, f (translate d (reflectEnvironment ω)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => phaseBandCoarse_reflect_qq B σ U ν hν θ x ω p q)
    _ = _ := integral_translate_reflect hreflect d (hstat d) f

end
end SquareIce.CelisoReflection.PhaseResponse

namespace SquareIce.CelisoReflection.PhaseResponse

open InfiniteVolume _root_.SquareIce.ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open BandResponse

noncomputable section

/-- After the actual uniform-offset average, only the even spatial displacement
of the odd anchor remains.  This is a separate theorem for each phase `σ`, so
it is also valid after conditioning on the fair checkerboard coordinate. -/
theorem integral_offset_phaseBandCoarse_reflect_pp {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (hstat : ∀ z : Lattice, MeasurePreserving (translate z) μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (x : Lattice) (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ θ, ∫ ω, inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (phaseBandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B)
        σ U ν hν θ (reflectPoint x) ω
        (pair (GridReflection.reflectDatumAxis q) 0)) ∂μ ∂offsetLaw U) =
    ∫ θ, ∫ ω, inner ℝ (pair p 0)
      (phaseBandCoarse B σ U ν hν θ
        (x - reflectionAnchorDisplacement σ) ω (pair q 0)) ∂μ ∂offsetLaw U := by
  let d := reflectionAnchorDisplacement σ
  let L : GridOffset U → ℝ := fun η => ∫ ω,
    inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (phaseBandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B)
        σ U ν hν η (reflectPoint x) ω
        (pair (GridReflection.reflectDatumAxis q) 0)) ∂μ
  let F : GridOffset U → ℝ := fun η => ∫ ω, inner ℝ (pair p 0)
    (phaseBandCoarse B σ U ν hν η (x - d) ω (pair q 0)) ∂μ
  have hcomp := MeasurePreserving.integral_comp'
    (f := reflectOffsetEquiv U) (measurePreserving_reflectOffset U) L
  change (∫ η, L (reflectOffset U η) ∂offsetLaw U) = ∫ η, L η ∂offsetLaw U at hcomp
  calc
    ∫ η, L η ∂offsetLaw U = ∫ η, L (reflectOffset U η) ∂offsetLaw U := hcomp.symm
    _ = ∫ η, F (η - offsetCast U d) ∂offsetLaw U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun η => integral_phaseBandCoarse_reflect_pp B hreflect hstat
        σ U ν hν η x p q)
    _ = ∫ η, F η ∂offsetLaw U := integral_offsetTranslate U d F

/-- Flux/flux form of the phase-conditional uniform-offset covariance. -/
theorem integral_offset_phaseBandCoarse_reflect_qq {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (hstat : ∀ z : Lattice, MeasurePreserving (translate z) μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (x : Lattice) (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ θ, ∫ ω, inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
      (phaseBandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B)
        σ U ν hν θ (reflectPoint x) ω
        (pair 0 (GridReflection.reflectDatumAxis q))) ∂μ ∂offsetLaw U) =
    ∫ θ, ∫ ω, inner ℝ (pair 0 p)
      (phaseBandCoarse B σ U ν hν θ
        (x - reflectionAnchorDisplacement σ) ω (pair 0 q)) ∂μ ∂offsetLaw U := by
  let d := reflectionAnchorDisplacement σ
  let L : GridOffset U → ℝ := fun η => ∫ ω,
    inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
      (phaseBandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B)
        σ U ν hν η (reflectPoint x) ω
        (pair 0 (GridReflection.reflectDatumAxis q))) ∂μ
  let F : GridOffset U → ℝ := fun η => ∫ ω, inner ℝ (pair 0 p)
    (phaseBandCoarse B σ U ν hν η (x - d) ω (pair 0 q)) ∂μ
  have hcomp := MeasurePreserving.integral_comp'
    (f := reflectOffsetEquiv U) (measurePreserving_reflectOffset U) L
  change (∫ η, L (reflectOffset U η) ∂offsetLaw U) = ∫ η, L η ∂offsetLaw U at hcomp
  calc
    ∫ η, L η ∂offsetLaw U = ∫ η, L (reflectOffset U η) ∂offsetLaw U := hcomp.symm
    _ = ∫ η, F (η - offsetCast U d) ∂offsetLaw U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun η => integral_phaseBandCoarse_reflect_qq B hreflect hstat
        σ U ν hν η x p q)
    _ = ∫ η, F η ∂offsetLaw U := integral_offsetTranslate U d F

/-- Actual finite-torus, uniform-offset pp specialization. -/
theorem integral_offset_phaseBandCoarse_reflect_pp_finiteVolume {ι : Type*}
    (B : ActualBandData ι) (n : ℕ) [NeZero n]
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (x : Lattice) (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ θ, ∫ ω, inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (phaseBandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B)
        σ U ν hν θ (reflectPoint x) ω
        (pair (GridReflection.reflectDatumAxis q) 0))
      ∂TorusLimit.finiteVolumeMeasure n ∂offsetLaw U) =
    ∫ θ, ∫ ω, inner ℝ (pair p 0)
      (phaseBandCoarse B σ U ν hν θ
        (x - reflectionAnchorDisplacement σ) ω (pair q 0))
      ∂TorusLimit.finiteVolumeMeasure n ∂offsetLaw U := by
  exact integral_offset_phaseBandCoarse_reflect_pp B
    (measurePreserving_reflect_finiteVolume n)
    (CelisoSymmetry.measurePreserving_translate_finiteVolume n)
    σ U ν hν x p q

end
end SquareIce.CelisoReflection.PhaseResponse

namespace SquareIce.CelisoReflection.PhaseResponse

open InfiniteVolume _root_.SquareIce.ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open BandResponse

noncomputable section

/-- Reflection does not change the checkerboard input phase. -/
lemma phaseIncrement_reflectionAnchorDisplacement
    (σ : InfiniteVolume.PhaseAugmented.Phase) :
    InfiniteVolume.PhaseAugmented.phaseIncrement (reflectionAnchorDisplacement σ) = 0 := by
  exact phaseIncrement_eq_zero_of_even (evenFace_reflectionAnchorDisplacement σ)

/-- Explicit odd-anchor formula: the residual even shift is `(-2,0)` in both
the face coordinate and the translated reflected environment. -/
theorem phaseValue_reflect_one {ι : Type*} (B : ActualBandData ι)
    (x : Lattice) (ω : Environment) :
    (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B).phaseValue 1 x ω =
      B.phaseValue 1 (reflectPoint x - (-2, 0))
        (translate (-2, 0) (reflectEnvironment ω)) := by
  simpa only [reflectionAnchorDisplacement_one] using
    phaseValue_reflect_reanchor B 1 x ω

/-- Actual finite-torus, uniform-offset qq specialization. -/
theorem integral_offset_phaseBandCoarse_reflect_qq_finiteVolume {ι : Type*}
    (B : ActualBandData ι) (n : ℕ) [NeZero n]
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (x : Lattice) (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ θ, ∫ ω, inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
      (phaseBandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B)
        σ U ν hν θ (reflectPoint x) ω
        (pair 0 (GridReflection.reflectDatumAxis q)))
      ∂TorusLimit.finiteVolumeMeasure n ∂offsetLaw U) =
    ∫ θ, ∫ ω, inner ℝ (pair 0 p)
      (phaseBandCoarse B σ U ν hν θ
        (x - reflectionAnchorDisplacement σ) ω (pair 0 q))
      ∂TorusLimit.finiteVolumeMeasure n ∂offsetLaw U := by
  exact integral_offset_phaseBandCoarse_reflect_qq B
    (measurePreserving_reflect_finiteVolume n)
    (CelisoSymmetry.measurePreserving_translate_finiteVolume n)
    σ U ν hν x p q

/-- Every supplied weak torus-cluster law has the same phase-conditional pp
uniform-offset covariance. -/
theorem integral_offset_phaseBandCoarse_reflect_pp_of_torus_cluster {ι : Type*}
    (B : ActualBandData ι) {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Filter.Tendsto (TorusLimit.torusProbability ∘ φ)
      Filter.atTop (nhds π))
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (x : Lattice) (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ θ, ∫ ω, inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (phaseBandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B)
        σ U ν hν θ (reflectPoint x) ω
        (pair (GridReflection.reflectDatumAxis q) 0))
      ∂(π : Measure Environment) ∂offsetLaw U) =
    ∫ θ, ∫ ω, inner ℝ (pair p 0)
      (phaseBandCoarse B σ U ν hν θ
        (x - reflectionAnchorDisplacement σ) ω (pair q 0))
      ∂(π : Measure Environment) ∂offsetLaw U := by
  exact integral_offset_phaseBandCoarse_reflect_pp B
    (measurePreserving_reflect_of_torus_cluster hlim)
    (TorusLimit.measurePreserving_translate_of_torus_cluster hlim)
    σ U ν hν x p q

/-- Weak torus-cluster form of the phase-conditional qq covariance. -/
theorem integral_offset_phaseBandCoarse_reflect_qq_of_torus_cluster {ι : Type*}
    (B : ActualBandData ι) {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Filter.Tendsto (TorusLimit.torusProbability ∘ φ)
      Filter.atTop (nhds π))
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (x : Lattice) (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ θ, ∫ ω, inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
      (phaseBandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B)
        σ U ν hν θ (reflectPoint x) ω
        (pair 0 (GridReflection.reflectDatumAxis q)))
      ∂(π : Measure Environment) ∂offsetLaw U) =
    ∫ θ, ∫ ω, inner ℝ (pair 0 p)
      (phaseBandCoarse B σ U ν hν θ
        (x - reflectionAnchorDisplacement σ) ω (pair 0 q))
      ∂(π : Measure Environment) ∂offsetLaw U := by
  exact integral_offset_phaseBandCoarse_reflect_qq B
    (measurePreserving_reflect_of_torus_cluster hlim)
    (TorusLimit.measurePreserving_translate_of_torus_cluster hlim)
    σ U ν hν x p q

end
end SquareIce.CelisoReflection.PhaseResponse
