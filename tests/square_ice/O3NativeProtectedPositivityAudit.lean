import SquareIce.Analysis.O3NativeProtectedPositiveRecursion
import Lean.Util.CollectAxioms

/-! Complete dynamic inventory for the native protected-positivity package. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.Analysis.O3ProtectedCellEvent, #[
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.protectedPositiveCap,
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.oddDF_one_pos_real,
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.bandJ_pos_real,
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.protectedPositiveCap_chebyshevNumerator_pos,
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.protectedPositiveCap_pos,
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.protectedPositiveCap_sq,
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.protectedPositiveCap_div_sq
    ]),
    (`SquareIce.Analysis.O3NativeProtectedPositivity, #[
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.one_quarter_le_measureReal_cumulativeOuterConstantCapEvent_positiveCap,
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.exists_one_quarter_le_measureReal_cumulativeOuterConstantCapEvent,
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.exists_measureReal_cumulativeOuterConstantCapEvent_pos
    ]),
    (`SquareIce.Analysis.O3NativeProtectedPositiveRecursion, #[
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.actualCumulative_nestedDualEnergy_contraction_protected_positiveCap
    ])
  ]
  for (target, expected) in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    unless expected.all indexed.contains do
      throwError "a required declaration is missing from {target}"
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
          logInfo m!"M5PP-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"M5PP-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms for {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        if (fullEnv.find? name).isSome then
          throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
        artifactAxiomFailures := artifactAxiomFailures + 1
        pure m!"UNAVAILABLE_COMPILER_METADATA: {err.toMessageData}"
      logInfo m!"M5PP-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    logInfo m!"M5PP-AUDIT-OK|{target}"
    logInfo m!"M5PP-AUDIT-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}|compilerMetadataAxiomInfoUnavailable={artifactAxiomFailures}"
