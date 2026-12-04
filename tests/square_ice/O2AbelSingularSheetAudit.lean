import SquareIce.Analysis.O2AbelSingularSheetClient
import Lean.Util.CollectAxioms

/-! Complete dynamic compiler-attributed signature and axiom audit for the
Abel singular-sheet construction and its balanced-plane client. Every public,
generated, canonical-private, and metadata-only entry is retained.
Unavailable axiom attribution is a hard failure. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `SquareIce.Analysis.O2AbelSingularSheet,
    `SquareIce.Analysis.O2AbelSingularSheetClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.abelReciprocalKernel),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.abelSymbol),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.hasSum_abelReciprocalCharacter),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.abelSymbol_re),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.norm_abelSymbol_le),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.abelSheetKernel),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.abelSheetKernel_one),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.hasSum_abelSheetKernel_mul_character),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.abelSheetLatticeKernel),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.coefficientTransform_abelSheetLatticeKernel),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.cauchySeq_convolution_abelSheetLatticeKernel),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.tendsto_convolution_abelSheetLatticeKernel_sub),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.norm_convolution_abelSheetLatticeKernel_le),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.abelSheetStrongLimit),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.tendsto_abelSheetStrongLimit),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.norm_abelSheetStrongLimit_le),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.abelSheetPointwise),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.abelSingularSheetGlobal),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.tendsto_abelSingularSheetGlobal_apply),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.abelSingularSheetGlobal_eq),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.norm_abelSingularSheetGlobal_le),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.abelSingularSheetGlobal_translate),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.phaseSeries_abelSheetKernel),
    (`SquareIce.Analysis.O2AbelSingularSheet,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.tendsto_abelSingularSheetGlobal_phaseSeries),
    (`SquareIce.Analysis.O2AbelSingularSheetClient,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.Client.abelMass),
    (`SquareIce.Analysis.O2AbelSingularSheetClient,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.Client.abelMass_nonneg),
    (`SquareIce.Analysis.O2AbelSingularSheetClient,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.Client.abelMass_lt_one),
    (`SquareIce.Analysis.O2AbelSingularSheetClient,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.Client.tendsto_abelMass),
    (`SquareIce.Analysis.O2AbelSingularSheetClient,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.Client.abelSheetKernel_abelMass_limit),
    (`SquareIce.Analysis.O2AbelSingularSheetClient,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.Client.balancedPlane_strong_abelSingularSheet),
    (`SquareIce.Analysis.O2AbelSingularSheetClient,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.Client.balancedPlane_abelSingularSheet_translate),
    (`SquareIce.Analysis.O2AbelSingularSheetClient,
      `SquareIce.MassiveMultiplier.AbelSingularSheet.Client.balancedPlane_abelSingularSheet_vector_norm_le)]
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    for (module, name) in required do
      if module == target && !indexed.contains name then
        throwError "required declaration {name} is not attributed to {target}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    for name in indexed do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix do
          throwError "noncanonical private declaration: {name}"
      else
        publicGenerated := publicGenerated + 1
      let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
      match fullEnv.find? name with
      | some info =>
          logInfo m!"ABEL-SHEET-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print $stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"ABEL-SHEET-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"ABEL-SHEET-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"ABEL-SHEET-MODULE-OK|{target}"
    logInfo m!"ABEL-SHEET-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"ABEL-SHEET-AUDIT-OK|two modules"
  logInfo m!"ABEL-SHEET-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
