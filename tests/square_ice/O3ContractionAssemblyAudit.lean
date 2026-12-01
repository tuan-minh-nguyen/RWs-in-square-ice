import SquareIce.Analysis.O3ContractionAssembly
import Lean.Util.CollectAxioms

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.improvedPoincare_of_projection
#print axioms SquareIce.CellGrid.Rect.improvedPoincare_of_projection

#check @SquareIce.FiniteCell.Grid.adjointHarmonic_flux_comparison
#print axioms SquareIce.FiniteCell.Grid.adjointHarmonic_flux_comparison

#check @SquareIce.O3Contraction.scalar_contraction
#print axioms SquareIce.O3Contraction.scalar_contraction

#check @SquareIce.O3Contraction.scalar_contraction_factor
#print axioms SquareIce.O3Contraction.scalar_contraction_factor

open Lean Elab Command

/- Guard the complete imported module inventory, including compiler-private
lemmas and generated declarations. Every declaration is printed with its
fully explicit type and checked transitively for nonstandard axioms. -/
run_cmd do
  let env ← getEnv
  let modName := `SquareIce.Analysis.O3ContractionAssembly
  let some index := env.getModuleIdx? modName
    | throwError "Module is not imported: {modName}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index && fullEnv.constants.contains name then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Module has no declarations: {modName}"
  let isCompilerPrivate := fun (name : Name) => name.toString.startsWith "_private."
  let visibleDeclarations := declarations.filter (fun name => !isCompilerPrivate name)
  let privateDeclarations := declarations.filter isCompilerPrivate
  let expectedVisible := #[
    `SquareIce.CellGrid.Rect.improvedPoincare_of_projection,
    `SquareIce.FiniteCell.Grid.adjointHarmonic_flux_comparison,
    `SquareIce.O3Contraction.scalar_contraction,
    `SquareIce.O3Contraction.scalar_contraction_factor].qsort
      (fun a b => a.toString < b.toString)
  let privateNames := privateDeclarations.map (fun name => name.toString)
  let expectedPrivate := #[
    "_private.SquareIce.Analysis.O3ContractionAssembly.0.SquareIce.CellGrid.Rect.gradient_centering",
    "_private.SquareIce.Analysis.O3ContractionAssembly.0.SquareIce.CellGrid.Rect.vertexInner_centering"].qsort
      (fun a b => a < b)
  unless visibleDeclarations == expectedVisible do
    throwError "Unexpected public/generated inventory: {visibleDeclarations}"
  unless privateNames == expectedPrivate do
    throwError "Unexpected private inventory: {privateDeclarations}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    let some info := fullEnv.find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    logInfo m!"MODULE DECLARATION @{declaration} : {info.type}"
    match info with
    | .defnInfo value => logInfo m!"DEFINITION BODY @{declaration} : {value.value}"
    | _ => pure ()
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
    logInfo m!"MODULE AXIOMS @{declaration}: {axioms.toList}"
  logInfo m!"O3_CONTRACTION_ASSEMBLY_AUDIT_OK declarations={declarations.size} publicGenerated={visibleDeclarations.size} private={privateDeclarations.size}"
