/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ContiguousCellCenteredCouplingClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed inventory, full-signature and axiom audit of
 the centred whole-interior coupling and its protected/contiguous clients. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let source := `SquareIce.Probability.RaySpinkaCenteredWholeInteriorCoupling
  let protectedClient := `SquareIce.Probability.RaySpinkaCenteredWholeInteriorCouplingClient
  let contiguousClient := `SquareIce.Analysis.O3ContiguousCellCenteredCouplingClient
  let ns := `SquareIce.RaySpinka.CenteredWholeInteriorCoupling
  let cells := `SquareIce.ComponentBandBridge.O3ContiguousCellCenteredCouplingClient
  let required : Array (Name × Name) := #[
    (source, ns ++ `observationColorSupport),
    (source, ns ++ `nativeColorTranslate_neg_apply),
    (source, ns ++ `mem_colorCube_zero_sub_iff),
    (source, ns ++ `mem_colorCube_zero_add_iff),
    (source, ns ++ `exteriorIndexToZero),
    (source, ns ++ `measurable_exteriorIndexToZero_process),
    (source, ns ++ `measurable_exteriorColorProcess),
    (source, ns ++ `observationColorSupport_sub_mem_zero),
    (source, ns ++ `observationColorSupport_add_mem_center),
    (source, ns ++ `preimage_properInteriorDisagreement_translate),
    (source, ns ++ `ProperInteriorExteriorCoupling.translateZeroTo),
    (source, ns ++ `centeredFamily),
    (source, ns ++ `balancedCenteredFamily),
    (protectedClient, ns ++ `ProperInteriorExteriorCoupling.withTolerance),
    (protectedClient, ns ++ `cellProtectedRateConstant),
    (protectedClient, ns ++ `cellExteriorRadius),
    (protectedClient, ns ++ `cellExteriorRadius_spec),
    (protectedClient, ns ++ `protectedObservationRadius),
    (protectedClient, ns ++ `compatibleCellExteriorRadius),
    (protectedClient, ns ++ `compatibleCellExteriorRadius_spec),
    (protectedClient, ns ++ `protected_tolerance_le_cell),
    (protectedClient, ns ++ `nonempty_centeredFamily_of_protected_secondResampling),
    (contiguousClient, cells ++ `contiguousCell_hsep_of_cellExteriorRadius),
    (contiguousClient, cells ++ `contiguousCell_hsep_of_compatibleCellExteriorRadius),
    (contiguousClient, cells ++ `coherent_native_normalizedCellCoarse_contiguousGridAverage_sub_id_sq_of_origin_properInterior)]
  let targets : Array Name := #[source, protectedClient, contiguousClient]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, module) =>
      if module == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    for (module, name) in required do
      if module == target && !indexed.contains name then
        throwError "required declaration missing from {target}: {name}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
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
        logInfo m!"CENTERED-COUPLING-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
        match info with
        | .axiomInfo _ => throwError "custom axiom in candidate module: {name}"
        | _ => pure ()
      | none =>
        artifacts := artifacts + 1
        logInfo m!"CENTERED-COUPLING-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"CENTERED-COUPLING-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"CENTERED-COUPLING-MODULE-OK|{target}"
    logInfo m!"CENTERED-COUPLING-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}"
  logInfo m!"CENTERED-COUPLING-AUDIT-OK|all-modules"
  logInfo m!"CENTERED-COUPLING-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}"
