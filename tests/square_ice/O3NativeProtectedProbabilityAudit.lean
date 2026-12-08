import SquareIce.Analysis.O3NativeProtectedContraction
import Lean.Util.CollectAxioms

/-! Complete dynamic inventories for the native protected probability package. -/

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
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.phaseLaw_real_singleton,
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.measureReal_law_eq_two_average,
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.measureReal_law_compl_le_of_forall_phase,
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.measureReal_abs_gt_le_integral_sq_div_sq
    ]),
    (`SquareIce.Analysis.O3NativeProtectedProbability, #[
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.measureReal_cumulativeCellConstantCapBetween_compl_le,
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.measureReal_cumulativeOuterConstantCapEvent_compl_le,
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.exists_cumulativeOuterConstantCapEvent_compl_bound,
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.protectedExceptionalTerm_le_of_compl_bound
    ]),
    (`SquareIce.Analysis.O3NativeProtectedContraction, #[
      `SquareIce.ComponentBandBridge.O3NativeProtectedProbability.actualCumulative_nestedDualEnergy_contraction_protected_native_probability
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
          logInfo m!"NPP-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"NPP-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"NPP-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    logInfo m!"NPP-AUDIT-OK|{target}"
    logInfo m!"NPP-AUDIT-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}|compilerMetadataAxiomInfoUnavailable={artifactAxiomFailures}"
