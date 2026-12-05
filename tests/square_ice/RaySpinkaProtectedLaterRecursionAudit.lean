import SquareIce.Probability.RaySpinkaProtectedLaterRecursion
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.RaySpinka.ProtectedIteration.InitialTwoAttempt.exists_initial_hstop_of_exactSource
#check @SquareIce.RaySpinka.ProtectedIteration.LaterRecursion.protectedNonSuccessEvent_two_mul_shift
#check @SquareIce.RaySpinka.ProtectedIteration.LaterRecursion.protectedTau_add_le_iff_shifted_of_nonSuccess
#check @SquareIce.RaySpinka.ProtectedIteration.LaterRecursion.twoAttemptStop_inter_nonSuccess_two_eq_empty
#check @SquareIce.RaySpinka.ProtectedIteration.LaterRecursion.not_twoAttempt_later_hstop_of_nonSuccess_two_pos

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let target := `SquareIce.Probability.RaySpinkaProtectedLaterRecursion
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "candidate module has no attributed declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut privateCount : Nat := 0
  let mut metadataCount : Nat := 0
  for name in declarations do
    let isPrivate := name.toString.startsWith "_private."
    if isPrivate then
      privateCount := privateCount + 1
    let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
    logInfo m!"DECL|{target}|{visibility}|{name}"
    match fullEnv.find? name with
    | some info =>
        logInfo m!"FULL_SIGNATURE_AT|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
        logInfo m!"COLLECT_AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    | none =>
        metadataCount := metadataCount + 1
        logInfo m!"METADATA_NO_CONSTANT_INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
        let axiomReport ← try
          let axioms ← Lean.collectAxioms name
          unless axioms.all allowed.contains do
            throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
          pure m!"{axioms.toList}"
        catch err =>
          pure m!"COLLECT_AXIOMS_UNAVAILABLE: {err.toMessageData}"
        logInfo m!"COLLECT_AXIOMS_METADATA|{target}|{visibility}|{name}|{axiomReport}"
  logInfo m!"DECLARATION_COUNT|{declarations.size}"
  logInfo m!"PRIVATE_COUNT|{privateCount}"
  logInfo m!"METADATA_ONLY_COUNT|{metadataCount}"
  logInfo m!"AUDIT_OK|RaySpinkaProtectedLaterRecursion|total={declarations.size}|private={privateCount}|metadataOnly={metadataCount}"
