import SquareIce.InfiniteVolume.NativeNormalizedCoarseFourth
import SquareIce.Analysis.O3ContiguousCellCanonicalMean
import SquareIce.Probability.RaySpinkaWholeRegionCovariance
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
  let targets : Array (Name × Name) := #[
    (`SquareIce.InfiniteVolume.NativeNormalizedCoarseFourth,
      `SquareIce.InfiniteVolume.NativeNormalizedCoarseFourth.coherent_native_normalizedCellQuadratic_fourth_uniform_unit_bound),
    (`SquareIce.Analysis.O3ContiguousCellCanonicalMean,
      `SquareIce.ComponentBandBridge.O3ContiguousCellCanonicalMean.abs_cumulativeNormalizedMean_contiguousGrid_sub_one_le),
    (`SquareIce.Probability.RaySpinkaWholeRegionCovariance,
      `SquareIce.RaySpinka.WholeRegionCovariance.normalizedCumulativeCell_signedCovariance_le_of_nativeColoring_whole)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut metadataAll : Nat := 0
  let mut sigAll : Nat := 0
  for (target, required) in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, module) =>
      if module == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate has no compiler-attributed entries: {target}"
    unless indexed.contains required do
      throwError "missing required declaration {required} from {target}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    for name in indexed do
      if name.toString.startsWith "_private." &&
          !name.toString.startsWith privatePrefix then
        throwError "noncanonical private declaration: {name}"
      match fullEnv.find? name with
      | some info =>
        sigAll := sigAll + 1
        logInfo m!"SALVAGE-SIGNATURE|{target}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        metadataAll := metadataAll + 1
        logInfo m!"SALVAGE-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{name}"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable axiom attribution for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"SALVAGE-COLLECT-AXIOMS|{target}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    logInfo m!"SALVAGE-MODULE-AUDIT-OK|{target}|entries={indexed.size}"
  logInfo m!"SALVAGE-AUDIT-OK|all-three|entries={totalAll}|signatures={sigAll}|metadataOnly={metadataAll}"
