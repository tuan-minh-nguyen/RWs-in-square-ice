import SquareIce.Analysis.O2BackwardResidualEnergyClient

open Lean Elab Command

run_cmd do
  let nsPrefix := "SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2BackwardResidualEnergy."
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun names name _ =>
    if name.toString.startsWith nsPrefix then names.push name else names
  let names := names.qsort fun a b => a.toString < b.toString
  for name in names do
    let some info := env.find? name | throwError "missing declaration {name}"
    let visibility := if isPrivateName name then "private" else if name.isInternalDetail then "generated" else "public"
    let kind := match info with
      | .axiomInfo _ => "axiom-declaration"
      | .defnInfo _ => "definition"
      | .thmInfo _ => "theorem"
      | .opaqueInfo _ => "opaque-declaration"
      | .quotInfo _ => "quotient"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
    logInfo m!"DECL|{visibility}|{kind}|{name}"
