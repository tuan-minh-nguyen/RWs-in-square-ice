import SquareIce.Probability.RaySpinkaProtectedNativeReturnClient
import Lean.Util.CollectAxioms

/-! Complete dynamic compiler-attributed inventory of the native-return source
and client. Every public, generated, canonical-private, and metadata-only entry
is reported. Available declarations receive a full signature, `#print axioms`,
and an independent `collectAxioms` check; unavailable attribution is fatal. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let source := `SquareIce.Probability.RaySpinkaProtectedNativeReturn
  let client := `SquareIce.Probability.RaySpinkaProtectedNativeReturnClient
  let targets : Array Name := #[source, client]
  let required : Array (Name × Name) := #[
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeReturn.NativeExactZeroReturnAt),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeReturn.nativeReturnPrime),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeReturn.exists_nativeExactZeroReturnAt_of_hasExactZeroFirstInsideOnInterior),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeReturn.nativeReturnPrime_eq_some_of_return),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeReturn.exists_commonZeroHeightLoop_of_nativeExactZeroReturnAt),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeReturn.protectedTau_le_of_hasExactZeroFirstInsideOnInterior),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeReturn.hasExactZeroFirstInsideOnInterior_of_protectedTau_le),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeReturn.protectedTau_le_iff_hasExactZeroFirstInsideOnInterior),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeReturn.protectedStop_nativeExactZero_commonZero_enclosure),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeReturn.protectedStop_nativeExactZero_commonZero_observationAgreement),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeReturn.probability_native_protectedTau_le_of_exactZero_lower),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeReturn.probability_native_protectedTau_eq_exactZero),
    (source, `SquareIce.RaySpinka.ProtectedIteration.NativeReturn.probability_protectedNonSuccess_le_of_native_tau_lower),
    (client, `SquareIce.RaySpinka.ProtectedIteration.NativeReturn.Client.probability_sourceDomain_native_protectedTau_returnDepth_lower),
    (client, `SquareIce.RaySpinka.ProtectedIteration.NativeReturn.Client.probability_sourceDomain_native_protectedNonSuccess_returnDepth_le),
    (client, `SquareIce.RaySpinka.ProtectedIteration.NativeReturn.Client.probability_sourceDomain_nativeTrace_protectedNonSuccess_returnDepth_le)]
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, sourceIndex) =>
      if sourceIndex == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    for (module, name) in required do
      if module == target && !indexed.contains name then
        throwError "required declaration {name} is not attributed to {target}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut metadataOnly : Nat := 0
    for name in indexed do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix do
          throwError "noncanonical private declaration: {name}"
      else
        publicGenerated := publicGenerated + 1
      let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
      logInfo m!"NATIVE-RETURN-INVENTORY|{target}|{visibility}|{name}"
      match fullEnv.find? name with
      | some info =>
          logInfo m!"NATIVE-RETURN-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
          match info with
          | .axiomInfo _ => throwError "custom axiom in candidate module: {name}"
          | _ => pure ()
      | none =>
          metadataOnly := metadataOnly + 1
          logInfo m!"NATIVE-RETURN-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"NATIVE-RETURN-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + metadataOnly
    logInfo m!"NATIVE-RETURN-MODULE-OK|{target}"
    logInfo m!"NATIVE-RETURN-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={metadataOnly}"
  logInfo m!"NATIVE-RETURN-AUDIT-OK|two modules"
  logInfo m!"NATIVE-RETURN-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
