import SquareIce.Probability.OriginalLeftLimitReflectedPath
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

#check @SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.originalReflectedPathLaw_terminal_leftLimit_reverseFiltration
#check @SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.qfbOriginalLeftLimitSampledPath_eq_reverse
#check @SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.qfbOriginalInteriorLeftLimitVector_eq_reverse_succ
#check @SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.qfbOriginalLeftLimitSampledPath_zero
#check @SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.qfbReversedFinitePathFiltration
#check @SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.measurable_qfbReversedFinitePath_interiorLeftLimit_mono

/-- Audit every declaration attributed to the new module, including generated
and canonical-private declarations.  The mechanism is independently
re-elaborated here; only the three standard logical axioms are accepted. -/
elab "audit_original_left_limit_reflected_path " mod:ident : command => do
  let env ← getEnv
  let module := mod.getId
  let some index := env.getModuleIdx? module
    | throwError "Candidate module is not imported: {module}"
  let fullEnv := env.setExporting false
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  let declarations := indexed.filter fun name => fullEnv.constants.contains name
  let indexOnly := indexed.filter fun name => !fullEnv.constants.contains name
  if declarations.isEmpty then
    throwError "Candidate module has no declarations: {module}"
  let privatePrefix := "_private." ++ module.toString ++ "."
  for name in indexOnly do
    logInfo m!"ORIGINAL_PATH_AUDIT_INDEX_ONLY|{module}|{name}"
  for declaration in declarations do
    let isPrivate := declaration.toString.startsWith "_private."
    if isPrivate && !declaration.toString.startsWith privatePrefix then
      throwError "Noncanonical private declaration in {module}: {declaration}"
    let visibility := if isPrivate then "private" else "publicGenerated"
    let some info := fullEnv.find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    logInfo m!"ORIGINAL_PATH_AUDIT_BEGIN|{module}|{visibility}|{declaration}"
    logInfo m!"ORIGINAL_PATH_AUDIT_SIGNATURE|{module}|{visibility}|{declaration}|{info.type}"
    let stx := mkIdent declaration
    elabCommand (← `(command| #check @$stx))
    elabCommand (← `(command| #print axioms $stx))
    let axioms ← collectAxioms declaration
    let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {declaration}: {axioms.toList}"
    logInfo m!"ORIGINAL_PATH_AUDIT_AXIOMS|{module}|{visibility}|{declaration}|{axioms.toList}"
  let privateDeclarations := declarations.filter fun name =>
    name.toString.startsWith "_private."
  let privateCount := privateDeclarations.size
  logInfo m!"ORIGINAL_PATH_AUDIT_DONE|{module}|total={declarations.size}|publicGenerated={declarations.size - privateCount}|private={privateCount}|indexOnly={indexOnly.size}"

audit_original_left_limit_reflected_path SquareIce.Probability.OriginalLeftLimitReflectedPath
