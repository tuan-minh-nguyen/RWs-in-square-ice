import SquareIce.Analysis.O3PolynomialCutoff
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.cutoffBump
#print axioms SquareIce.CellGrid.Rect.cutoffBump

#check @SquareIce.CellGrid.Rect.cutoffMeanFactor
#print axioms SquareIce.CellGrid.Rect.cutoffMeanFactor

#check @SquareIce.CellGrid.Rect.cutoffBump_weighted_sum
#print axioms SquareIce.CellGrid.Rect.cutoffBump_weighted_sum

#check @SquareIce.CellGrid.Rect.cutoffMeanFactor_ge
#print axioms SquareIce.CellGrid.Rect.cutoffMeanFactor_ge

#check @SquareIce.CellGrid.Rect.cutoffBump_bounds
#print axioms SquareIce.CellGrid.Rect.cutoffBump_bounds

#check @SquareIce.CellGrid.Rect.cutoffSlope
#print axioms SquareIce.CellGrid.Rect.cutoffSlope

#check @SquareIce.CellGrid.Rect.cutoffBump_succ_sub
#print axioms SquareIce.CellGrid.Rect.cutoffBump_succ_sub

#check @SquareIce.CellGrid.Rect.abs_cutoffSlope_le
#print axioms SquareIce.CellGrid.Rect.abs_cutoffSlope_le

#check @SquareIce.CellGrid.Rect.abs_cutoffBump_sub_le
#print axioms SquareIce.CellGrid.Rect.abs_cutoffBump_sub_le

#check @SquareIce.CellGrid.Rect.abs_cutoffSlope_sub_le
#print axioms SquareIce.CellGrid.Rect.abs_cutoffSlope_sub_le

#check @SquareIce.CellGrid.Rect.squareCutoff
#print axioms SquareIce.CellGrid.Rect.squareCutoff

#check @SquareIce.CellGrid.Rect.squareCutoff_boundary
#print axioms SquareIce.CellGrid.Rect.squareCutoff_boundary

#check @SquareIce.CellGrid.Rect.squareCutoff_mean
#print axioms SquareIce.CellGrid.Rect.squareCutoff_mean

#check @SquareIce.CellGrid.Rect.squareCutoff_bounds
#print axioms SquareIce.CellGrid.Rect.squareCutoff_bounds

#check @SquareIce.CellGrid.Rect.squareCutoff_gradient_horizontal
#print axioms SquareIce.CellGrid.Rect.squareCutoff_gradient_horizontal

#check @SquareIce.CellGrid.Rect.squareCutoff_gradient_vertical
#print axioms SquareIce.CellGrid.Rect.squareCutoff_gradient_vertical

#check @SquareIce.CellGrid.Rect.abs_squareCutoff_gradient_le
#print axioms SquareIce.CellGrid.Rect.abs_squareCutoff_gradient_le

#check @SquareIce.CellGrid.Rect.abs_cutoff_product_slope_sub_le
#print axioms SquareIce.CellGrid.Rect.abs_cutoff_product_slope_sub_le

#check @SquareIce.CellGrid.Rect.abs_cutoff_product_sub_le
#print axioms SquareIce.CellGrid.Rect.abs_cutoff_product_sub_le

#check @SquareIce.CellGrid.Rect.tileCutoffDatum
#print axioms SquareIce.CellGrid.Rect.tileCutoffDatum

#check @SquareIce.CellGrid.Rect.abs_restrictTile_cutoffGradient_sub_le
#print axioms SquareIce.CellGrid.Rect.abs_restrictTile_cutoffGradient_sub_le

#check @SquareIce.CellGrid.Rect.tileCutoffValue
#print axioms SquareIce.CellGrid.Rect.tileCutoffValue

#check @SquareIce.CellGrid.Rect.abs_restrictTile_cutoff_sub_le
#print axioms SquareIce.CellGrid.Rect.abs_restrictTile_cutoff_sub_le

#check @SquareIce.CellGrid.Rect.abs_tileCutoff_edgeAverage_sub_le
#print axioms SquareIce.CellGrid.Rect.abs_tileCutoff_edgeAverage_sub_le

open Lean Elab Command

/- Enumerate the exact imported module, including generated and canonical
compiler-private declarations. Every full signature and axiom set is checked. -/
run_cmd do
  let env ← getEnv
  let modName := `SquareIce.Analysis.O3PolynomialCutoff
  let some index := env.getModuleIdx? modName
    | throwError "Module is not imported: {modName}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index && fullEnv.constants.contains name then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Module has no declarations: {modName}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let requiredPublic := #[
    `SquareIce.CellGrid.Rect.cutoffBump,
    `SquareIce.CellGrid.Rect.cutoffMeanFactor,
    `SquareIce.CellGrid.Rect.cutoffBump_weighted_sum,
    `SquareIce.CellGrid.Rect.cutoffMeanFactor_ge,
    `SquareIce.CellGrid.Rect.cutoffBump_bounds,
    `SquareIce.CellGrid.Rect.cutoffSlope,
    `SquareIce.CellGrid.Rect.cutoffBump_succ_sub,
    `SquareIce.CellGrid.Rect.abs_cutoffSlope_le,
    `SquareIce.CellGrid.Rect.abs_cutoffBump_sub_le,
    `SquareIce.CellGrid.Rect.abs_cutoffSlope_sub_le,
    `SquareIce.CellGrid.Rect.squareCutoff,
    `SquareIce.CellGrid.Rect.squareCutoff_boundary,
    `SquareIce.CellGrid.Rect.squareCutoff_mean,
    `SquareIce.CellGrid.Rect.squareCutoff_bounds,
    `SquareIce.CellGrid.Rect.squareCutoff_gradient_horizontal,
    `SquareIce.CellGrid.Rect.squareCutoff_gradient_vertical,
    `SquareIce.CellGrid.Rect.abs_squareCutoff_gradient_le,
    `SquareIce.CellGrid.Rect.abs_cutoff_product_slope_sub_le,
    `SquareIce.CellGrid.Rect.abs_cutoff_product_sub_le,
    `SquareIce.CellGrid.Rect.tileCutoffDatum,
    `SquareIce.CellGrid.Rect.abs_restrictTile_cutoffGradient_sub_le,
    `SquareIce.CellGrid.Rect.tileCutoffValue,
    `SquareIce.CellGrid.Rect.abs_restrictTile_cutoff_sub_le,
    `SquareIce.CellGrid.Rect.abs_tileCutoff_edgeAverage_sub_le]
  for declaration in requiredPublic do
    unless declarations.contains declaration do
      throwError "Missing required public declaration {declaration}"
  let isCompilerPrivate := fun (name : Name) => name.toString.startsWith "_private."
  let publicDeclarations := declarations.filter (fun name => !isCompilerPrivate name)
  let privateDeclarations := declarations.filter isCompilerPrivate
  let expectedPublic := #[
    `SquareIce.CellGrid.Rect.abs_cutoffBump_sub_le,
    `SquareIce.CellGrid.Rect.abs_cutoffBump_sub_le._simp_1_1,
    `SquareIce.CellGrid.Rect.abs_cutoffBump_sub_le._simp_1_2,
    `SquareIce.CellGrid.Rect.abs_cutoffBump_sub_le._simp_1_3,
    `SquareIce.CellGrid.Rect.abs_cutoffBump_sub_le._simp_1_4,
    `SquareIce.CellGrid.Rect.abs_cutoffBump_sub_le._simp_1_5,
    `SquareIce.CellGrid.Rect.abs_cutoffBump_sub_le._simp_1_6,
    `SquareIce.CellGrid.Rect.abs_cutoffBump_sub_le._simp_1_7,
    `SquareIce.CellGrid.Rect.abs_cutoffSlope_le,
    `SquareIce.CellGrid.Rect.abs_cutoffSlope_sub_le,
    `SquareIce.CellGrid.Rect.abs_cutoff_product_slope_sub_le,
    `SquareIce.CellGrid.Rect.abs_cutoff_product_sub_le,
    `SquareIce.CellGrid.Rect.abs_restrictTile_cutoffGradient_sub_le,
    `SquareIce.CellGrid.Rect.abs_restrictTile_cutoffGradient_sub_le._proof_1_1,
    `SquareIce.CellGrid.Rect.abs_restrictTile_cutoffGradient_sub_le._proof_1_2,
    `SquareIce.CellGrid.Rect.abs_restrictTile_cutoff_sub_le,
    `SquareIce.CellGrid.Rect.abs_restrictTile_cutoff_sub_le._proof_1_1,
    `SquareIce.CellGrid.Rect.abs_restrictTile_cutoff_sub_le._proof_1_2,
    `SquareIce.CellGrid.Rect.abs_squareCutoff_gradient_le,
    `SquareIce.CellGrid.Rect.abs_tileCutoff_edgeAverage_sub_le,
    `SquareIce.CellGrid.Rect.cutoffBump,
    `SquareIce.CellGrid.Rect.cutoffBump.eq_1,
    `SquareIce.CellGrid.Rect.cutoffBump_bounds,
    `SquareIce.CellGrid.Rect.cutoffBump_succ_sub,
    `SquareIce.CellGrid.Rect.cutoffBump_weighted_sum,
    `SquareIce.CellGrid.Rect.cutoffMeanFactor,
    `SquareIce.CellGrid.Rect.cutoffMeanFactor._proof_1,
    `SquareIce.CellGrid.Rect.cutoffMeanFactor_ge,
    `SquareIce.CellGrid.Rect.cutoffSlope,
    `SquareIce.CellGrid.Rect.cutoffSlope._proof_1,
    `SquareIce.CellGrid.Rect.partitionSquare.congr_simp,
    `SquareIce.CellGrid.Rect.squareCutoff,
    `SquareIce.CellGrid.Rect.squareCutoff.eq_1,
    `SquareIce.CellGrid.Rect.squareCutoff_boundary,
    `SquareIce.CellGrid.Rect.squareCutoff_bounds,
    `SquareIce.CellGrid.Rect.squareCutoff_gradient_horizontal,
    `SquareIce.CellGrid.Rect.squareCutoff_gradient_vertical,
    `SquareIce.CellGrid.Rect.squareCutoff_mean,
    `SquareIce.CellGrid.Rect.tileCutoffDatum,
    `SquareIce.CellGrid.Rect.tileCutoffDatum._proof_1,
    `SquareIce.CellGrid.Rect.tileCutoffValue].qsort
      (fun a b => a.toString < b.toString)
  let privateNames := (privateDeclarations.map fun name => name.toString).qsort
    (fun a b => a < b)
  let expectedPrivate := #[
    "_private.SquareIce.Analysis.O3PolynomialCutoff.0.SquareIce.CellGrid.Rect.abs_tileIndex_sub_anchor",
    "_private.SquareIce.Analysis.O3PolynomialCutoff.0.SquareIce.CellGrid.Rect.abs_tileVertexIndex_sub_anchor",
    "_private.SquareIce.Analysis.O3PolynomialCutoff.0.SquareIce.CellGrid.Rect.cutoff_product_slope_le",
    "_private.SquareIce.Analysis.O3PolynomialCutoff.0.SquareIce.CellGrid.Rect.sum_range_real_linear",
    "_private.SquareIce.Analysis.O3PolynomialCutoff.0.SquareIce.CellGrid.Rect.sum_range_real_square",
    "_private.SquareIce.Analysis.O3PolynomialCutoff.0.SquareIce.CellGrid.Rect.tile_anchor_add_one_le",
    "_private.SquareIce.Analysis.O3PolynomialCutoff.0.SquareIce.CellGrid.Rect.tile_anchor_add_one_le._proof_1_1"]
  unless publicDeclarations == expectedPublic do
    throwError "Unexpected public/generated declaration inventory: {publicDeclarations}"
  unless privateNames == expectedPrivate do
    throwError "Unexpected canonical-private declaration inventory: {privateNames}"
  for declaration in declarations do
    let some info := fullEnv.find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    let kind := if isCompilerPrivate declaration then "AUDITED_PRIVATE" else "AUDITED_PUBLIC"
    logInfo m!"{kind} @{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
    logInfo m!"{kind}_AXIOMS @{declaration}: {axioms.toList}"
  logInfo m!"AUDIT_COUNTS declarations={declarations.size} public={publicDeclarations.size} requiredPublic={requiredPublic.size} private={privateDeclarations.size}"
