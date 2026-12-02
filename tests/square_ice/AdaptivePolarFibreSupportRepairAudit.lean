import SquareIce.TorusLimit.AdaptivePolarFibreSupportRepairClient
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and axiom inventory for the support-aware
protective numerator and its native client. Public, generated, private and
metadata-only compiler-attributed entries are all retained and checked. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name := #[
    `SquareIce.TorusLimit.AdaptivePolarFibreSupportRepair,
    `SquareIce.TorusLimit.AdaptivePolarFibreSupportRepairClient]
  let expectedSource : Array Name := #[
    `SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportRepair.measureReal_inter_support_eq,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportRepair.measureReal_eq_of_support_inter_eq,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportRepair.zeroWindingExterior_blocking_of_partialNegativeCircuit_support,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportRepair.raw_conditioning_ne_fibre_inter_lift_of_offSupport]
  let expectedClient : Array Name := #[
    `SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportRepair.FiniteApplicability.finite_fibre_inter_lift_univ_eq_support,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportRepair.FiniteApplicability.finite_measureReal_fibre_inter_lift_univ,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportRepair.FiniteApplicability.finite_raw_fibre_ne_lift_univ,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportRepair.FiniteApplicability.finite_support_repair_client]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut grandTotal : Nat := 0
  let mut grandPrivate : Nat := 0
  let mut grandMetadata : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    let expected := if target == targets[0]! then expectedSource else expectedClient
    unless expected.all indexed.contains do
      let missing := expected.filter (fun name => !indexed.contains name)
      throwError "required declarations missing from {target}: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    let mut artifactFailures : Nat := 0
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
          logInfo m!"SUPREPAIR-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"SUPREPAIR-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms for {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        if (fullEnv.find? name).isSome then
          throwError "collectAxioms failed for {name}: {err.toMessageData}"
        artifactFailures := artifactFailures + 1
        pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
      logInfo m!"SUPREPAIR-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    grandTotal := grandTotal + indexed.size
    grandPrivate := grandPrivate + privateCount
    grandMetadata := grandMetadata + artifacts
    logInfo m!"SUPREPAIR-AUDIT-OK|{target}"
    logInfo m!"SUPREPAIR-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|metadataAxiomInfoUnavailable={artifactFailures}"
  logInfo m!"SUPREPAIR-AUDIT-OK"
  logInfo m!"SUPREPAIR-AUDIT-COUNTS|total={grandTotal}|private={grandPrivate}|metadataOnly={grandMetadata}"
