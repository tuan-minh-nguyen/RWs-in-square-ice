import SquareIce.Components.O3ActualInitialEnergyClient
import Lean.Util.CollectAxioms

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true
set_option warningAsError true

/- Full declaration/signature and axiom audit of the unit-cell client. -/
run_cmd do
  let env ← getEnv
  let target := `SquareIce.Components.O3ActualInitialEnergyClient
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == target then
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError m!"forbidden axioms for {name}: {axioms}"
        logInfo m!"CLIENT_FULL_SIGNATURE {name} : {info.type}"
        logInfo m!"CLIENT_AXIOMS {name}: {axioms.toList}"
        count := count + 1
  if count == 0 then
    throwError m!"no declarations attributed to {target}"
  logInfo m!"CLIENT_AUDIT_COUNTS declarations={count}"
