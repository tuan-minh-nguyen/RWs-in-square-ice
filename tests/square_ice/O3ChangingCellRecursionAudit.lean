/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ChangingCellRecursion
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index signature and axiom audit. -/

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
      `SquareIce.ComponentBandBridge.O3ChangingCellRecursion.measurableSet_phase_indexed_environment_event,
      `SquareIce.ComponentBandBridge.O3ChangingCellRecursion.cumulativeOuterIntervalCenter,
      `SquareIce.ComponentBandBridge.O3ChangingCellRecursion.cumulativeOuterConstantCapEvent,
      `SquareIce.ComponentBandBridge.O3ChangingCellRecursion.measurableSet_cumulativeOuterConstantCapEvent
    ]),
    (`SquareIce.Analysis.O3ChangingCellRecursion, #[
      `SquareIce.ComponentBandBridge.O3ChangingCellRecursion.cellCoarse_add_oscillation_quadratic_le,
      `SquareIce.ComponentBandBridge.O3ChangingCellRecursion.normalizedDatumWeight,
      `SquareIce.ComponentBandBridge.O3ChangingCellRecursion.normalizedDatumWeight_nonneg,
      `SquareIce.ComponentBandBridge.O3ChangingCellRecursion.constantShear_flux_norm_sq,
      `SquareIce.ComponentBandBridge.O3ChangingCellRecursion.normalizedDatumWeight_shearDatum_le,
      `SquareIce.ComponentBandBridge.O3ChangingCellRecursion.cellCoarse_add_oscillation_normalizedDatumWeight_le,
      `SquareIce.ComponentBandBridge.O3ChangingCellRecursion.actualCumulative_cellCoarse_change_weighted_le,
      `SquareIce.ComponentBandBridge.O3ChangingCellRecursion.propagatedCoarseConstant,
      `SquareIce.ComponentBandBridge.O3ChangingCellRecursion.propagatedCoarseConstant_nonneg,
      `SquareIce.ComponentBandBridge.O3ChangingCellRecursion.cellCoarse_change_weighted_le_of_cap,
      `SquareIce.ComponentBandBridge.O3ChangingCellRecursion.actualCumulative_nestedDualEnergy_contraction_of_old_coarse_bounds,
      `SquareIce.ComponentBandBridge.O3ChangingCellRecursion.anchoredCumulativeCell_twoCutoffs_of_outerConstant,
      `SquareIce.ComponentBandBridge.O3ChangingCellRecursion.restrictTileFace_cumulative_twoCutoffs_of_outerConstant,
      `SquareIce.ComponentBandBridge.O3ChangingCellRecursion.actualCumulative_nestedDualEnergy_contraction_protected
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
          logInfo m!"O3REC-SIGNATURE|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"O3REC-COMPILER-METADATA-NO-CONSTANT-INFO|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"O3REC-COLLECT-AXIOMS|{visibility}|{name}|{axiomReport}"
    logInfo m!"O3REC-AUDIT-OK|{target}"
    logInfo m!"O3REC-AUDIT-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}|compilerMetadataAxiomInfoUnavailable={artifactAxiomFailures}"
