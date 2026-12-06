import SquareIce.Analysis.CumulativeNonperiodicQhcompClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed dynamic audit for the nonperiodic finite-cutoff
production module.  Every module-index entry is checked recursively. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let target := `SquareIce.Analysis.CumulativeNonperiodicQhcomp
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "candidate module has no declarations: {target}"
  let expected : Array Name := #[
    `SquareIce.Analysis.CumulativeNonperiodicQhcomp.norm_translate_neg_step_sub_cumulative_sq,
    `SquareIce.Analysis.CumulativeNonperiodicQhcomp.translate_cumulative_neg_step_sub_norm_sq_le_one,
    `SquareIce.Analysis.CumulativeNonperiodicQhcomp.integral_lambda_cumulative_le_two,
    `SquareIce.Analysis.CumulativeNonperiodicQhcomp.exists_cumulative_nonperiodic_spectralSandwich,
    `SquareIce.Analysis.CumulativeNonperiodicQhcomp.exists_cumulative_nonperiodic_qhcomp,
    `SquareIce.Analysis.CumulativeNonperiodicQhcomp.exists_cumulative_nonperiodic_qhcomp_uniform]
  unless expected.all declarations.contains do
    let missing := expected.filter (fun name => !declarations.contains name)
    throwError "required declarations are missing: {missing.toList}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let privatePrefix := "_private." ++ target.toString ++ "."
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  let mut signatures : Nat := 0
  for name in declarations do
    if name.toString.startsWith "_private." then
      privateCount := privateCount + 1
      unless name.toString.startsWith privatePrefix do
        throwError "noncanonical private declaration: {name}"
    else
      publicGenerated := publicGenerated + 1
    match fullEnv.find? name with
    | some info =>
      signatures := signatures + 1
      logInfo m!"NQ-SIGNATURE|{name}|{info.type}"
      let stx := mkIdent name
      elabCommand (← `(command| #check @$stx))
      elabCommand (← `(command| #print axioms $stx))
    | none =>
      artifacts := artifacts + 1
      logInfo m!"NQ-METADATA-NO-CONSTANT-INFO|{name}|signatureUnavailable=true"
    let axioms ←
      try Lean.collectAxioms name
      catch err =>
        throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
    unless axioms.all allowed.contains do
      throwError "forbidden axioms for {name}: {axioms}"
    logInfo m!"NQ-AXIOMS|{name}|{axioms.toList}"
  logInfo m!"NQ-DYNAMIC-AUDIT-OK|module={target}|total={declarations.size}|signatures={signatures}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"

run_cmd do
  let env ← getEnv
  let target := `SquareIce.Analysis.CumulativeNonperiodicQhcompClient
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "candidate module has no declarations: {target}"
  let expected : Array Name := #[
    `SquareIce.Analysis.CumulativeNonperiodicQhcompClient.commonLimit_exists_cumulative_nonperiodic_spectralSandwich,
    `SquareIce.Analysis.CumulativeNonperiodicQhcompClient.commonLimit_exists_cumulative_nonperiodic_qhcomp]
  unless expected.all declarations.contains do
    let missing := expected.filter (fun name => !declarations.contains name)
    throwError "required declarations are missing: {missing.toList}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let privatePrefix := "_private." ++ target.toString ++ "."
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  let mut signatures : Nat := 0
  for name in declarations do
    if name.toString.startsWith "_private." then
      privateCount := privateCount + 1
      unless name.toString.startsWith privatePrefix do
        throwError "noncanonical private declaration: {name}"
    else
      publicGenerated := publicGenerated + 1
    match fullEnv.find? name with
    | some info =>
      signatures := signatures + 1
      logInfo m!"NQC-SIGNATURE|{name}|{info.type}"
      let stx := mkIdent name
      elabCommand (← `(command| #check @$stx))
      elabCommand (← `(command| #print axioms $stx))
    | none =>
      artifacts := artifacts + 1
      logInfo m!"NQC-METADATA-NO-CONSTANT-INFO|{name}|signatureUnavailable=true"
    let axioms ←
      try Lean.collectAxioms name
      catch err =>
        throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
    unless axioms.all allowed.contains do
      throwError "forbidden axioms for {name}: {axioms}"
    logInfo m!"NQC-AXIOMS|{name}|{axioms.toList}"
  logInfo m!"NQC-DYNAMIC-AUDIT-OK|module={target}|total={declarations.size}|signatures={signatures}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
