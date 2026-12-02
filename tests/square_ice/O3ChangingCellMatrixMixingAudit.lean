/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ChangingCellMatrixMixingClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed signature and axiom census for the small-mixing
package. Public, generated, private and metadata-only entries are retained. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let source := `SquareIce.Analysis.O3ChangingCellMatrixMixing
  let client := `SquareIce.Analysis.O3ChangingCellMatrixMixingClient
  let required : Array Name := #[
    `SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixing.normalizedCellCoarse_periodicGridAverage,
    `SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixing.normalizedCellCoarse_periodicGridAverage_quadratic,
    `SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixing.normalizedCellCoarse_periodicGridAverage_sub_id_quadratic,
    `SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixing.integral_normalizedCellCoarse_periodicGridAverage_sub_id_quadratic,
    `SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixing.integral_normalizedCellCoarse_periodicGridAverage_sub_id_sq_le,
    `SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixing.coherent_native_normalizedCellQuadratic_centeredAtMean_uniform_unit_bound,
    `SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixing.coherent_native_normalizedCellCoarse_periodicGridAverage_smallMixing]
  let emptyRequired : Array Name := #[]
  let targets : Array (Name × Array Name) := #[(source, required), (client, emptyRequired)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (target, expected) in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, module) =>
      if module == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if target == source && indexed.isEmpty then
      throwError "source module has no attributed entries: {target}"
    unless expected.all indexed.contains do
      let missing := expected.filter (fun name => !indexed.contains name)
      throwError "required declarations missing from {target}: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    let mut artifactAxiomFailures : Nat := 0
    for name in indexed do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix do
          throwError "noncanonical private declaration: {name}"
      else
        publicGenerated := publicGenerated + 1
      let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
      match fullEnv.find? name with
      | some info =>
        logInfo m!"MATRIXMIXING-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"MATRIXMIXING-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms for {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        if (fullEnv.find? name).isSome then
          throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
        artifactAxiomFailures := artifactAxiomFailures + 1
        pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
      logInfo m!"MATRIXMIXING-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    logInfo m!"MATRIXMIXING-AUDIT-OK|{target}"
    logInfo m!"MATRIXMIXING-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={artifactAxiomFailures}"
