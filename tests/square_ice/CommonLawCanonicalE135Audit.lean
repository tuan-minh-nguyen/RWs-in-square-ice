import SquareIce.TorusLimit.CommonLawCanonicalE135Client
import Lean.Util.CollectAxioms

/-! Complete dynamic compiler-attributed signature and axiom audit for the
canonical common E1/E3/E4/E5 source and client. Public, generated, private,
and metadata-only module-index entries are retained. Unavailable axiom
attribution is a hard failure. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `SquareIce.TorusLimit.CommonLawCanonicalE135,
    `SquareIce.TorusLimit.CommonLawCanonicalE135Client]
  let required : Array (Name × Name) := #[
    (`SquareIce.TorusLimit.CommonLawCanonicalE135,
      `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCanonicalE135.CanonicalE135Event),
    (`SquareIce.TorusLimit.CommonLawCanonicalE135,
      `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCanonicalE135.coherent_integral_originalSecondMoment_add_two_eq_sourceDyadicEnergy_succ),
    (`SquareIce.TorusLimit.CommonLawCanonicalE135,
      `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCanonicalE135.CanonicalE135Assembly),
    (`SquareIce.TorusLimit.CommonLawCanonicalE135,
      `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCanonicalE135.commonLimit_canonicalE135Assembly),
    (`SquareIce.TorusLimit.CommonLawCanonicalE135Client,
      `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCanonicalE135.Client.cumulative_log_to_linear),
    (`SquareIce.TorusLimit.CommonLawCanonicalE135Client,
      `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCanonicalE135.Client.band_add_two_source_identity_and_cap),
    (`SquareIce.TorusLimit.CommonLawCanonicalE135Client,
      `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCanonicalE135.Client.ae_native_interface_and_circuit)]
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
          logInfo m!"E135-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"E135-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"E135-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"E135-MODULE-OK|{target}"
    logInfo m!"E135-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"E135-AUDIT-OK|two modules"
  logInfo m!"E135-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
