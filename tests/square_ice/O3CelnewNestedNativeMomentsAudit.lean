import SquareIce.Analysis.O3CelnewNestedNativeMomentsClient
import Lean.Util.CollectAxioms

/-! Complete dynamic compiler-attributed signature and axiom audit for the
nested native moments and their conditional residual client. Every public,
generated, canonical-private, and metadata-only entry is retained. Unavailable
axiom attribution is a hard failure. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `SquareIce.Analysis.O3CelnewNestedNativeMoments,
    `SquareIce.Analysis.O3CelnewNestedNativeMomentsClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.Analysis.O3CelnewNestedNativeMoments,
      `SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments.measurable_phaseRegularizedValueAt_augmented),
    (`SquareIce.Analysis.O3CelnewNestedNativeMoments,
      `SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments.finite_range_phaseRegularizedValueAt_augmented),
    (`SquareIce.Analysis.O3CelnewNestedNativeMoments,
      `SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments.phaseRegularizedValueMap),
    (`SquareIce.Analysis.O3CelnewNestedNativeMoments,
      `SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments.actualNestedAnchoredCentreMap),
    (`SquareIce.Analysis.O3CelnewNestedNativeMoments,
      `SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments.actualNestedOldNewMap),
    (`SquareIce.Analysis.O3CelnewNestedNativeMoments,
      `SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments.integrable_actualNestedAnchoredChangedCell_comp),
    (`SquareIce.Analysis.O3CelnewNestedNativeMoments,
      `SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments.actualNestedAnchored_cutoffHeight_pow_le),
    (`SquareIce.Analysis.O3CelnewNestedNativeMoments,
      `SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments.exists_actualNestedAnchored_cutoffHeight_pow_two_mul_bound),
    (`SquareIce.Analysis.O3CelnewNestedNativeMomentsClient,
      `SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments.Client.integral_actualNestedAnchoredChangedCell_residualError_sq_le_of_moment_caps),
    (`SquareIce.Analysis.O3CelnewNestedNativeMomentsClient,
      `SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments.Client.integrable_actualNestedAnchored_residualError_sq),
    (`SquareIce.Analysis.O3CelnewNestedNativeMomentsClient,
      `SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments.Client.integrable_actualNestedAnchored_cutoffHeight_sixteen),
]
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    for (module, name) in required do
      if module == target && !indexed.contains name then
        throwError "required declaration {name} is not attributed to {target}"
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
          logInfo m!"NESTED-NATIVE-MOMENTS-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"NESTED-NATIVE-MOMENTS-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"NESTED-NATIVE-MOMENTS-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"NESTED-NATIVE-MOMENTS-MODULE-OK|{target}"
    logInfo m!"NESTED-NATIVE-MOMENTS-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"NESTED-NATIVE-MOMENTS-AUDIT-OK|two modules"
  logInfo m!"NESTED-NATIVE-MOMENTS-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
