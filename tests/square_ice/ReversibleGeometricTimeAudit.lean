import SquareIce
import SquareIce.Analysis.ReversibleHeightSource
import SquareIce.Analysis.ReversibleSimpleWalk
import SquareIce.Analysis.ReversibleHeightIdentity
import SquareIce.Analysis.ReversibleExplicitSimpleWalk
import SquareIce.Analysis.ReversibleGeometricTime
import SquareIce.Analysis.RowBandGeometricTimeClient
import SquareIce.Analysis.ReversibleGeometricTimeClient

/- Private full-root audit.  Declarations are discovered by source module. -/

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option maxHeartbeats 1000000

elab "#audit_reversible_geometric_time" : command => do
  let targets : List Name := [
    `SquareIce.Analysis.ReversibleHeightIdentity,
    `SquareIce.Analysis.ReversibleExplicitSimpleWalk,
    `SquareIce.Analysis.ReversibleGeometricTime,
    `SquareIce.Analysis.ReversibleGeometricTimeClient]
  let env ← getEnv
  for h : idx in *...env.header.moduleData.size do
    let moduleName := env.header.moduleNames[idx]!
    if targets.contains moduleName then
      for name in env.header.moduleData[idx].constNames do
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))

#audit_reversible_geometric_time
