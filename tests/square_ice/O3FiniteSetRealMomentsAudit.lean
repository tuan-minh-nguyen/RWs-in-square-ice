import SquareIce.Components.O3FiniteSetRealMomentsClient
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index audit for the real finite-set maximum
source and its native clients.  Public/generated, canonical-private, and
metadata-only entries are all retained; unavailable signatures are explicit. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `SquareIce.Components.O3FiniteSetRealMoments,
    `SquareIce.Components.O3FiniteSetRealMomentsClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.Components.O3FiniteSetRealMoments,
      `SquareIce.ComponentBandBridge.O3FiniteSetRealMoments.finiteSetMaxAbs),
    (`SquareIce.Components.O3FiniteSetRealMoments,
      `SquareIce.ComponentBandBridge.O3FiniteSetRealMoments.finiteSetMaxAbs_nonneg),
    (`SquareIce.Components.O3FiniteSetRealMoments,
      `SquareIce.ComponentBandBridge.O3FiniteSetRealMoments.finiteSetMaxAbs_sq),
    (`SquareIce.Components.O3FiniteSetRealMoments,
      `SquareIce.ComponentBandBridge.O3FiniteSetRealMoments.measurable_finiteSetMaxAbs),
    (`SquareIce.Components.O3FiniteSetRealMoments,
      `SquareIce.ComponentBandBridge.O3FiniteSetRealMoments.integrable_finiteSetMaxSq_pow),
    (`SquareIce.Components.O3FiniteSetRealMoments,
      `SquareIce.ComponentBandBridge.O3FiniteSetRealMoments.memLp_finiteSetMaxAbs_two_mul),
    (`SquareIce.Components.O3FiniteSetRealMoments,
      `SquareIce.ComponentBandBridge.O3FiniteSetRealMoments.lpNorm_finiteSetMaxAbs_two_mul),
    (`SquareIce.Components.O3FiniteSetRealMoments,
      `SquareIce.ComponentBandBridge.O3FiniteSetRealMoments.rpow_inv_two_mul_le_of_moment_bound),
    (`SquareIce.Components.O3FiniteSetRealMoments,
      `SquareIce.ComponentBandBridge.O3FiniteSetRealMoments.lpNorm_finiteSetMaxAbs_le_of_even_bound),
    (`SquareIce.Components.O3FiniteSetRealMoments,
      `SquareIce.ComponentBandBridge.O3FiniteSetRealMoments.exists_intervalFiniteSetMaxAbs_real_bound),
    (`SquareIce.Components.O3FiniteSetRealMomentsClient,
      `SquareIce.ComponentBandBridge.O3FiniteSetRealMomentsClient.exists_intervalFiniteSetMaxAbs_real_natural_log_bound),
    (`SquareIce.Components.O3FiniteSetRealMomentsClient,
      `SquareIce.ComponentBandBridge.O3FiniteSetRealMomentsClient.exists_intervalFiniteSetMaxAbs_real_singleton_two_eight),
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
          logInfo m!"REAL-MAX-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"REAL-MAX-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"REAL-MAX-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"REAL-MAX-MODULE-OK|{target}"
    logInfo m!"REAL-MAX-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"REAL-MAX-AUDIT-OK|source and native client"
  logInfo m!"REAL-MAX-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
