import SquareIce.Components.O3QuantitativeBandMoments
import Lean.Util.CollectAxioms

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.ComponentBandBridge.O3QuantitativeBandMoments.exists_sourceDyadicEnergy_factorial_bound
#print axioms SquareIce.ComponentBandBridge.O3QuantitativeBandMoments.exists_sourceDyadicEnergy_factorial_bound

#check @SquareIce.ComponentBandBridge.O3QuantitativeBandMoments.exists_normalizedBandBetween_factorial_bound
#print axioms SquareIce.ComponentBandBridge.O3QuantitativeBandMoments.exists_normalizedBandBetween_factorial_bound

#check @SquareIce.ComponentBandBridge.O3QuantitativeBandMoments.exists_cumulativeOriginalNormalizedValue_factorial_bound
#print axioms SquareIce.ComponentBandBridge.O3QuantitativeBandMoments.exists_cumulativeOriginalNormalizedValue_factorial_bound

open Lean Elab Command

/- Audit the exact imported module inventory, including compiler-private and
all generated declarations.  The private guard is intentionally nonempty:
this repair adds one abstract `ComponentCountData` normalization lemma. -/
run_cmd do
  let env ← getEnv
  let modName := `SquareIce.Components.O3QuantitativeBandMoments
  let some index := env.getModuleIdx? modName
    | throwError "Module is not imported: {modName}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Module has no declarations: {modName}"
  let required := #[
    `SquareIce.ComponentBandBridge.O3QuantitativeBandMoments.exists_sourceDyadicEnergy_factorial_bound,
    `SquareIce.ComponentBandBridge.O3QuantitativeBandMoments.exists_normalizedBandBetween_factorial_bound,
    `SquareIce.ComponentBandBridge.O3QuantitativeBandMoments.exists_cumulativeOriginalNormalizedValue_factorial_bound]
  for name in required do
    unless declarations.contains name do
      throwError "Missing required declaration {name}"
  let privateDeclarations := declarations.filter
    (fun name => name.toString.startsWith "_private.SquareIce.Components.O3QuantitativeBandMoments.")
  if privateDeclarations.isEmpty then
    throwError "No canonical compiler-private normalization helper found"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"MODULE DECLARATION @{declaration} : {info.type}"
      match info with
      | .defnInfo value => logInfo m!"DEFINITION BODY {declaration} : {value.value}"
      | .thmInfo value =>
          if privateDeclarations.contains declaration then
            logInfo m!"PRIVATE THEOREM BODY {declaration} : {value.value}"
      | _ => pure ()
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
    logInfo m!"MODULE AXIOMS {declaration}: {axioms.toList}"
  logInfo m!"O3_QUANTITATIVE_AUDIT_OK declarations={declarations.size} private={privateDeclarations.size}"
