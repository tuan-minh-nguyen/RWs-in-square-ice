import SquareIce.Components.ContinuousAlternatingArms
import Lean.Util.CollectAxioms

open Lean Elab Command

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

run_cmd do
  let env ← getEnv
  let target := `SquareIce.Components.ContinuousAlternatingArms
  let some index := env.getModuleIdx? target
    | throwError "Missing module {target}"
  let names := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  let required := #[
    `SquareIce.squareDistance,
    `SquareIce.squareBoundaryArclength,
    `SquareIce.squareBoundaryArclength_mem_Ico,
    `SquareIce.squareBoundaryArclength_injOn,
    `SquareIce.HasContinuousAlternatingArms,
    `SquareIce.hasContinuousAlternatingArms_swap,
    `SquareIce.hasContinuousAlternatingArms_congr_outerSquare,
    `SquareIce.HasContinuousAlternatingArms.length_le_four_mul_card,
    `SquareIce.HasContinuousAlternatingArms.of_le,
    `SquareIce.exists_greatest_continuousArmPairCount]
  for name in required do
    unless names.contains name do
      throwError "Missing expected declaration {name}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    match (env.setExporting false).find? name with
    | some info =>
      let axioms ← Lean.collectAxioms name
      unless axioms.all allowed.contains do
        throwError "Forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"O1_SIGNATURE {name} : {info.type}"
      logInfo m!"O1_AXIOMS {name}: {axioms.toList}"
    | none =>
      logInfo m!"O1_COMPILER_METADATA {name}"
