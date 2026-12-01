import SquareIce.InfiniteVolume.NativeO3EdgeExtension
import Lean.Util.CollectAxioms

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.InfiniteVolume.NativeO3EdgeExtension.augmentedLocalEdgeValue
#print axioms SquareIce.InfiniteVolume.NativeO3EdgeExtension.augmentedLocalEdgeValue

#check @SquareIce.InfiniteVolume.NativeO3EdgeExtension.augmentedLocalEdgeValue_horizontal_sq_le
#print axioms SquareIce.InfiniteVolume.NativeO3EdgeExtension.augmentedLocalEdgeValue_horizontal_sq_le

#check @SquareIce.InfiniteVolume.NativeO3EdgeExtension.integral_augmentedLocalEdgeValue_horizontal_sq_le
#print axioms SquareIce.InfiniteVolume.NativeO3EdgeExtension.integral_augmentedLocalEdgeValue_horizontal_sq_le

#check @SquareIce.InfiniteVolume.NativeO3EdgeExtension.augmentedLocalEdgeValue_vertical_sq_le
#print axioms SquareIce.InfiniteVolume.NativeO3EdgeExtension.augmentedLocalEdgeValue_vertical_sq_le

#check @SquareIce.InfiniteVolume.NativeO3EdgeExtension.integral_augmentedLocalEdgeValue_vertical_sq_le
#print axioms SquareIce.InfiniteVolume.NativeO3EdgeExtension.integral_augmentedLocalEdgeValue_vertical_sq_le

#check @SquareIce.InfiniteVolume.NativeO3EdgeExtension.integral_augmentedLocalEdgeValue_sq_sum_le
#print axioms SquareIce.InfiniteVolume.NativeO3EdgeExtension.integral_augmentedLocalEdgeValue_sq_sum_le

#check @SquareIce.InfiniteVolume.NativeO3EdgeExtension.augmentedLocalEdgeValue_translate
#print axioms SquareIce.InfiniteVolume.NativeO3EdgeExtension.augmentedLocalEdgeValue_translate

#check @SquareIce.InfiniteVolume.NativeO3EdgeExtension.canonicalEnergyCurrent
#print axioms SquareIce.InfiniteVolume.NativeO3EdgeExtension.canonicalEnergyCurrent

#check @SquareIce.InfiniteVolume.NativeO3EdgeExtension.canonicalResidualCurrent
#print axioms SquareIce.InfiniteVolume.NativeO3EdgeExtension.canonicalResidualCurrent

#check @SquareIce.InfiniteVolume.NativeO3EdgeExtension.exists_nativeExtendedCurrentSq_bound
#print axioms SquareIce.InfiniteVolume.NativeO3EdgeExtension.exists_nativeExtendedCurrentSq_bound

-- Meaning-bearing definitions are printed in full, not merely name-checked.
#print SquareIce.InfiniteVolume.NativeO3EdgeExtension.augmentedLocalEdgeValue
#print SquareIce.InfiniteVolume.NativeO3EdgeExtension.canonicalEnergyCurrent
#print SquareIce.InfiniteVolume.NativeO3EdgeExtension.canonicalResidualCurrent

open Lean Elab Command

-- Discover authored, compiler-generated and compiler-private declarations.
-- Both guards are deliberately nonempty on Lean 4.33.1: the local instances
-- generate canonical private declarations in addition to the public tag.
elab "audit_smx463c85_m3_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let isCompilerPrivate := fun (name : Name) => name.toString.startsWith "_private."
  let visibleDecls := declarations.filter (fun name => !isCompilerPrivate name)
  let privateDecls := declarations.filter isCompilerPrivate
  if visibleDecls.isEmpty then
    throwError "Module has no public/generated declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    if isCompilerPrivate declaration &&
        !declaration.toString.startsWith "_private.SquareIce." then
      throwError "Noncanonical private declaration name: {declaration}"
    let some info := (env.setExporting false).find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    logInfo m!"@{declaration} : {info.type}"
    match info with
    | .defnInfo value => logInfo m!"@{declaration} value: {value.value}"
    | _ => pure ()
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
    logInfo m!"{declaration} axioms: {axioms.toList}"
  logInfo m!"AUDIT_MODULE_OK module={mod.getId} declarations={declarations.size} publicGenerated={visibleDecls.size} private={privateDecls.size}"

audit_smx463c85_m3_module SquareIce.InfiniteVolume.NativeO3EdgeExtension

-- Reports above are fully explicit. Keep later client diagnostics readable.
set_option pp.fullNames false
set_option pp.universes false
set_option pp.explicit false

-- The native current observable is definitionally the two actual canonical
-- current norms on a nonzero finite-cell field (no empty token client).
namespace SquareIce.InfiniteVolume.NativeO3EdgeExtension

open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce SquareIce.Environment
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.NativeO3PotentialMoments
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

local instance edgeAuditNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance edgeAuditNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

private def edgeAuditCell : Rect := ⟨1, 1, by decide, by decide⟩

private def edgeAuditSign (σ : Phase) : ℝ := if σ = 0 then 1 else -1

/-- A bounded covariant nonzero test witness. It is deliberately not
identified with the cumulative native field used by the moment theorems. -/
private def edgeAuditAlternatingField : AugmentedBoundedCovariantFaceField where
  toFun a x := edgeAuditSign (a.2 + phaseIncrement x)
  measurable_toFun x := by
    exact (measurable_of_finite edgeAuditSign).comp
      ((measurable_of_finite (fun σ : Phase => σ + phaseIncrement x)).comp measurable_snd)
  bound := 1
  norm_le a x := by
    rcases phase_eq_zero_or_one (a.2 + phaseIncrement x) with h | h <;>
      simp [edgeAuditSign, h]
  covariant z a x := by
    apply congrArg edgeAuditSign
    change (phaseIncrement z + a.2) + phaseIncrement x =
      a.2 + phaseIncrement (x + z)
    rw [phaseIncrement_add]
    abel

#print axioms edgeAuditAlternatingField

private def edgeAuditOriginFace : Face edgeAuditCell := (0, 0)

private def edgeAuditFaceObservable (g : Face edgeAuditCell → ℝ) :
    EdgeField edgeAuditCell := fun _ => g edgeAuditOriginFace

/-- At a horizontal seam the two actual cell values are 1 and -1. The exact
half-weighted average therefore vanishes although neither input vanishes. -/
example (ω : Environment) :
    augmentedLocalEdgeValue edgeAuditAlternatingField edgeAuditCell
      edgeAuditFaceObservable 0 ((ω, 0), (0, 0)) 0 = 0 := by
  have hneg : (-1 : Phase) ≠ 0 := by decide
  norm_num [augmentedLocalEdgeValue, gluedCellData, gluedCellHorizontalData,
    edgeAuditFaceObservable, augmentedCellFaceData, cellFaceData, cellAnchor,
    gridHEdge, cellTopHEdge, localFaceCoordinate, localVertexCoordinate,
    localCoordinate, edgeAuditCell, edgeAuditOriginFace, coordWeight,
    edgeAuditAlternatingField, edgeAuditSign, phaseIncrement, ZMod.cast_neg_one, hneg]

/-- The vertical seam uses the same nonzero witness and its own predecessor
`x-step 0`, rather than reusing the horizontal coordinate or boundary map. -/
example (ω : Environment) :
    augmentedLocalEdgeValue edgeAuditAlternatingField edgeAuditCell
      edgeAuditFaceObservable 1 ((ω, 0), (0, 0)) 0 = 0 := by
  have hneg : (-1 : Phase) ≠ 0 := by decide
  norm_num [augmentedLocalEdgeValue, gluedCellData, gluedCellVerticalData,
    edgeAuditFaceObservable, augmentedCellFaceData, cellFaceData, cellAnchor,
    gridVEdge, cellRightVEdge, localFaceCoordinate, localVertexCoordinate,
    localCoordinate, edgeAuditCell, edgeAuditOriginFace, coordWeight,
    edgeAuditAlternatingField, edgeAuditSign, phaseIncrement, ZMod.cast_neg_one, hneg]

/-- Concrete odd translation: both checkerboard phase and offset are acted on. -/
example (ω : Environment) :
    augmentedLocalEdgeValue edgeAuditAlternatingField edgeAuditCell
        edgeAuditFaceObservable 0
        (augmentedJointTranslate edgeAuditCell (1, 0) ((ω, 0), (0, 0)))
        (0 - (1, 0)) =
      augmentedLocalEdgeValue edgeAuditAlternatingField edgeAuditCell
        edgeAuditFaceObservable 0 ((ω, 0), (0, 0)) 0 := by
  exact augmentedLocalEdgeValue_translate _ _ _ _ _ _ _

example :
    nativeCellCurrentSq edgeAuditCell (fun _ => (3 : ℝ)) 0 2 =
      ‖canonicalEnergyCurrent edgeAuditCell (fun _ => (3 : ℝ)) 0‖ ^ 2 +
        ‖canonicalResidualCurrent edgeAuditCell (fun _ => (3 : ℝ)) 0 2‖ ^ 2 := by
  rfl

end SquareIce.InfiniteVolume.NativeO3EdgeExtension
