import SquareIce.Components.O1FullPlaneConditionalDKKLM
import Lean.Util.CollectAxioms

/-! Complete module-index signature and recursive-axiom audit for the
conditional full-plane DKKLM specialization.  Private and generated entries
are retained, and metadata-only entries are reported rather than discarded. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let target := `SquareIce.Components.O1FullPlaneConditionalDKKLM
  let B := `SquareIce.UnpinnedDKKLM.FullPlaneConditional
  let required : Array Name := #[
    B ++ `maskedEvenSpin,
    B ++ `agreementDiagonal_congr_of_maskedEvenSpin_eq,
    B ++ `armExteriorSupport,
    B ++ `armExteriorSpinField,
    B ++ `armExteriorSigma,
    B ++ `armExteriorSigma_le,
    B ++ `rectangleExteriorSupport,
    B ++ `rectangleExteriorSpinField,
    B ++ `rectangleExteriorSigma,
    B ++ `rectangleExteriorSigma_le,
    B ++ `rectangleRate,
    B ++ `rectangleRate_pos,
    B ++ `rectangleRate_lt_one,
    B ++ `ConditionalInput,
    B ++ `rectangle_plus_univ,
    B ++ `arm_plus_univ,
    `SquareIce.UnpinnedDKKLM.SourceInput.ofFullPlaneConditional]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let some index := env.getModuleIdx? target
    | throwError "conditional DKKLM module is not imported: {target}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "conditional DKKLM module has no attributed entries: {target}"
  unless required.all declarations.contains do
    let missing := required.filter (fun name => !declarations.contains name)
    throwError "required conditional DKKLM declarations missing: {missing.toList}"
  let privatePrefix := "_private." ++ target.toString ++ "."
  let sourcePrivatePrefix := "_private.src." ++ target.toString ++ "."
  let linkedPrivatePrefix := "_private.replays.linked." ++ target.toString ++ "."
  let regularPrivatePrefix := "_private.replays.regular." ++ target.toString ++ "."
  let privatePrefixes : Array String := #[
    privatePrefix, sourcePrivatePrefix, linkedPrivatePrefix, regularPrivatePrefix]
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  let mut signatures : Nat := 0
  for name in declarations do
    let isPrivate := name.toString.startsWith "_private."
    if isPrivate then
      privateCount := privateCount + 1
      unless privatePrefixes.any (fun pre => name.toString.startsWith pre) do
        throwError "unexpected private conditional DKKLM declaration: {name}"
    else
      publicGenerated := publicGenerated + 1
    let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
    match fullEnv.find? name with
    | some info =>
        signatures := signatures + 1
        logInfo m!"DKKLM-CONDITIONAL-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        match info with
        | .axiomInfo _ => throwError "custom axiom in conditional DKKLM module: {name}"
        | _ => pure ()
    | none =>
        artifacts := artifacts + 1
        logInfo m!"DKKLM-CONDITIONAL-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
    let axioms ←
      try Lean.collectAxioms name
      catch err =>
        throwError "unavailable conditional DKKLM axiom information for {name}: {err.toMessageData}"
    unless axioms.all allowed.contains do
      throwError "forbidden conditional DKKLM axioms for {name}: {axioms.toList}"
    logInfo m!"DKKLM-CONDITIONAL-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
  logInfo m!"DKKLM-CONDITIONAL-AUDIT-OK|module={target}|total={declarations.size}|signatures={signatures}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
