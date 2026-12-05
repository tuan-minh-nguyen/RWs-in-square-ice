import SquareIce.Probability.RaySpinkaProtectedGuardedProcessClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

/-! Dynamically attributed complete inventory of the guarded annulus, stopped
scale-exit and protected whole-arrow modules.  Every declaration attributed to
those modules, including private and compiler-generated declarations, receives
a full signature and a recursive `Lean.collectAxioms` check. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let annulus := `SquareIce.Probability.RaySpinkaGuardedAnnulusLoss
  let scale := `SquareIce.Probability.RaySpinkaProtectedGuardedScaleExit
  let client := `SquareIce.Probability.RaySpinkaProtectedGuardedProcessClient
  let targets : Array Name := #[annulus, scale, client]
  let required : Array (Name × Name) := #[
    (annulus, `SquareIce.RaySpinka.Equation47M5.not_DyadicSixLoop_same_radius),
    (annulus, `SquareIce.RaySpinka.Equation47M5.secondAnnulusFailure_eq_univ_of_scale_le),
    (annulus, `SquareIce.RaySpinka.Equation47M5.not_unguarded_secondAnnulus_bound),
    (annulus, `SquareIce.RaySpinka.Equation47M5.exists_unguarded_secondAnnulus_bound_violation),
    (annulus, `SquareIce.RaySpinka.Equation47M5.measureReal_stopped_large_loss_le_two_mul_exp_guarded),
    (annulus, `SquareIce.RaySpinka.Equation47M5.hasCondMGFBound_stopped_loss_of_guarded_annulus_estimates),
    (scale, `SquareIce.RaySpinka.ProtectedIteration.ProcessInputs.measureReal_protectedScaleExit_le_exp_mul_pow_of_guarded_annulus),
    (client, `SquareIce.RaySpinka.ProtectedIteration.ProcessInputs.measureReal_protectedArrowSupportDisagreement_le_power_of_guarded_processInputs)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut privateCount : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "guarded module not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
    if indexed.isEmpty then throwError "empty guarded module inventory: {target}"
    for (module, name) in required do
      if module == target && !indexed.contains name then
        throwError "required guarded declaration absent: {name}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    for name in indexed do
      total := total + 1
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix do
          throwError "noncanonical private guarded declaration: {name}"
      let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
      let some info := fullEnv.find? name
        | throwError "missing full signature for guarded declaration: {name}"
      logInfo m!"GUARDED-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
      let stx := mkIdent name
      elabCommand (← `(command| #check @$stx))
      elabCommand (← `(command| #print axioms $stx))
      match info with
      | .axiomInfo _ => throwError "custom axiom in guarded module: {name}"
      | _ => pure ()
      let axioms ← Lean.collectAxioms name
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"GUARDED-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    logInfo m!"GUARDED-MODULE-OK|{target}|declarations={indexed.size}"
  logInfo m!"GUARDED-AUDIT-OK|declarations={total}|private={privateCount}"
