import SquareIce.Probability.RaySpinkaQuadTargetLawIdentificationClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.RaySpinka.QuadTargetLawIdentification.tendsto_quadEntropyApproximant_shifted_balancedLaw
#check @SquareIce.RaySpinka.QuadTargetLawIdentification.tendsto_quadEntropyApproximant_anchoredEnvironmentLaw
#check @SquareIce.RaySpinka.QuadTargetLawIdentification.tendsto_quadEntropyApproximant_disintegratedColoringLaw
#check @SquareIce.RaySpinka.QuadTargetLawIdentification.quadEntropyApproximant_balancedTargetLaw

/-! Complete module-attributed signature and recursive-axiom audit, including
private and generated declarations and actual metadata-only outcomes. -/
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name :=
    #[`SquareIce.Probability.RaySpinkaQuadTargetLawIdentification,
      `SquareIce.Probability.RaySpinkaQuadTargetLawIdentificationClient]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if declarations.isEmpty then
      throwError "candidate module has no attributed declarations: {target}"
    let mut privateCount : Nat := 0
    let mut metadataCount : Nat := 0
    for name in declarations do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
      let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
      logInfo m!"QTL-DECL|{target}|{visibility}|{name}"
      match fullEnv.find? name with
      | some info =>
          logInfo m!"QTL-FULL-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
          let axioms ← Lean.collectAxioms name
          unless axioms.all allowed.contains do
            throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
          logInfo m!"QTL-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
      | none =>
          metadataCount := metadataCount + 1
          logInfo m!"QTL-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
          let axiomReport ← try
            let axioms ← Lean.collectAxioms name
            unless axioms.all allowed.contains do
              throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
            pure m!"{axioms.toList}"
          catch err =>
            pure m!"COLLECT_AXIOMS_UNAVAILABLE: {err.toMessageData}"
          logInfo m!"QTL-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    logInfo m!"QTL-DECLARATION-COUNT|{target}|{declarations.size}"
    logInfo m!"QTL-PRIVATE-COUNT|{target}|{privateCount}"
    logInfo m!"QTL-METADATA-ONLY-COUNT|{target}|{metadataCount}"
    logInfo m!"QTL-AUDIT-OK|module={target}|total={declarations.size}|private={privateCount}|metadataOnly={metadataCount}|allowed=propext,Classical.choice,Quot.sound"
