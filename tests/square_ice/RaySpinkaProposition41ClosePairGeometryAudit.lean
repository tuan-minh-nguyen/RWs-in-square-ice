import SquareIce.Probability.RaySpinkaProposition41ClosePairGeometry
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed audit of the close-pair geometry module,
including private/generated entries and metadata without `ConstantInfo`. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let target := `SquareIce.Probability.RaySpinkaProposition41ClosePairGeometry
  let ns := `SquareIce.RaySpinka.Proposition41ClosePairGeometry
  let some index := env.getModuleIdx? target
    | throwError "new module is not imported: {target}"
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "no compiler-attributed entries: {target}"
  let expected : Array Name := #[
    ns ++ `closePairBaseRadius,
    ns ++ `closePairBaseRadius_pos_scale_nonneg,
    ns ++ `one_hundred_le_closePairBaseRadius,
    ns ++ `two_pow_mul_closePairBaseRadius_le_real,
    ns ++ `two_pow_mul_closePairBaseRadius_le,
    ns ++ `nat_sub_le_closePairBaseRadius,
    ns ++ `sourceSimple_closePair_tentacleCrossing,
    ns ++ `sourceSimple_closePair_mem_tentacleIntersection,
    ns ++ `outsideCount_eq_annulusIntersectionCount_of_loopwise,
    ns ++ `outsideCount_eq_iff_annulusIntersectionCount_eq_of_loopwise]
  unless expected.all indexed.contains do
    let missing := expected.filter (fun name => !indexed.contains name)
    throwError "required declarations missing: {missing.toList}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let privatePrefix := "_private." ++ target.toString ++ "."
  let sourcePrivatePrefix := "_private.src." ++ target.toString ++ "."
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  let mut signatures : Nat := 0
  for name in indexed do
    let isPrivate := name.toString.startsWith "_private."
    if isPrivate then
      privateCount := privateCount + 1
      unless name.toString.startsWith privatePrefix ||
          name.toString.startsWith sourcePrivatePrefix do
        throwError "unexpected private declaration: {name}"
    else
      publicGenerated := publicGenerated + 1
    match fullEnv.find? name with
    | some info =>
        signatures := signatures + 1
        logInfo m!"CP-SIGNATURE|{target}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
        match info with
        | .axiomInfo _ => throwError "custom axiom in new module: {name}"
        | _ => pure ()
    | none =>
        artifacts := artifacts + 1
        logInfo m!"CP-METADATA-NO-CONSTANT-INFO|{target}|{name}|signatureUnavailable=true"
    let axioms ←
      try Lean.collectAxioms name
      catch err =>
        throwError "unavailable compiler-attributed axiom data for {name}: {err.toMessageData}"
    unless axioms.all allowed.contains do
      throwError "forbidden axioms for {name}: {axioms.toList}"
    if (fullEnv.find? name).isNone then
      logInfo m!"CP-METADATA-ACTUAL-AXIOMS|{target}|{name}|{axioms.toList}"
    else
      logInfo m!"CP-AXIOMS|{target}|{name}|{axioms.toList}"
  logInfo m!"CP-AUDIT-OK|module={target}|total={indexed.size}|signatures={signatures}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}|expected={expected.size}"
