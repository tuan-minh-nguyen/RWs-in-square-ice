import SquareIce.Probability.RaySpinkaProtectedNativeInputsClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let source := `SquareIce.Probability.RaySpinkaProtectedNativeInputs
  let client := `SquareIce.Probability.RaySpinkaProtectedNativeInputsClient
  let targets : Array Name := #[source, client]
  let required : Array (Name × Name) := #[
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.stronglyMeasurable_stoppedDyadicLoss_of_discrete),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.stronglyAdapted_stoppedDyadicLoss_of_discrete),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.measurableSet_dyadicScaleGate_of_discrete),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.properColoringOfHeight),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.commonZeroProperColoringPair_spec),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.commonZeroProperColoringPair_agree),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.isHeight_of_sourceSimpleNext_eq),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.isHeight_of_pairedSourceSimpleStoppedIterate_eq),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.pairedProtectedIterate),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.pairedProtectedPrime),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.pairedProtectedScale),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.pairedProtectedPrime_zero),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.pairedProtectedInitial_enclosure),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.measurable_pairedProtectedPrime_of_discrete),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.pairedProtectedScale_spec),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.pairedProtectedScale_box),
    (client, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.Client.pairedHistoryPrefix),
    (client, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.Client.pairedHistoryRestrict),
    (client, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.Client.pairedHistoryFiltration),
    (client, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.Client.measurable_pairedProtectedIterate_prefix),
    (client, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.Client.stronglyAdapted_pairedProtectedLoss_on_prefix),
    (client, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.Client.measurableSet_pairedProtectedDyadicScaleGate_on_prefix),
    (client, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.Client.stronglyAdapted_pairedProtectedLoss),
    (client, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.Client.measurableSet_pairedProtectedDyadicScaleGate),
    (client, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.Client.recertifyEssentialLoopOfEqOnCircuit),
    (client, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.Client.exists_commonZeroProperColoring_output_of_exactZeroFirstInsideEnclosing),
    (client, `SquareIce.RaySpinka.ProtectedIteration.NativeInputs.Client.exists_nativeReturn_properColors_arrowSupportAgreement)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut metadataOnly : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
    if indexed.isEmpty then throwError "empty module inventory: {target}"
    for (module, name) in required do
      if module == target && !indexed.contains name then
        throwError "required declaration absent: {name}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    for name in indexed do
      total := total + 1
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
        logInfo m!"NATIVE-INPUT-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
        match info with
        | .axiomInfo _ => throwError "custom axiom in candidate module: {name}"
        | _ => pure ()
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms for {name}: {axioms.toList}"
        logInfo m!"NATIVE-INPUT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
      | none =>
        metadataOnly := metadataOnly + 1
        logInfo m!"NATIVE-INPUT-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
    logInfo m!"NATIVE-INPUT-MODULE-OK|{target}|declarations={indexed.size}"
  logInfo m!"NATIVE-INPUT-AUDIT-OK|declarations={total}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={metadataOnly}"
