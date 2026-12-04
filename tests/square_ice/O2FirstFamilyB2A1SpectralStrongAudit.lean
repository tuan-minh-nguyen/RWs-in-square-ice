import SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrongClient
import Lean.Util.CollectAxioms

/-! Complete dynamic compiler-attributed signature and axiom audit for the
B2A1 spectral construction and its balanced-plane client. Every public,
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
    `SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
    `SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrongClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.firstFamilyB2A1_eq_zero_of_massiveLambda_eq_zero),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.tendsto_firstFamilyB2A1_zero_mass),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.b2A1SymbolTorus),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.norm_b2A1SymbolTorus_le),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.tendsto_b2A1SymbolTorus_zero_mass),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.b2A1ContinuousSymbol),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.coefficientTransform_periodicB2A1Lattice),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.coefficientTransform_reflectedB2A1),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.coefficientTransform_streamGradientOne_one),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.coefficientTransform_streamGradientOne_three),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.cauchySeq_streamGradientOne_one_spectral),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.cauchySeq_streamGradientOne_three_spectral),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.massZeroSouthwestStrongLimit),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.tendsto_massZeroSouthwestStrongLimit),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.norm_massZeroSouthwestStrongLimit_le),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.massZeroNorthStrongLimit),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.tendsto_massZeroNorthStrongLimit),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.norm_massZeroNorthStrongLimit_le),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrongClient,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.Client.firstFamilyB2A1_massless_quarterPeriod),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrongClient,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.Client.tendsto_massZeroFirstCorrectorMatrix_one_spectral),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrongClient,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.Client.massZeroSouthwestStrongLimit_eq_firstMatrix),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrongClient,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.Client.tendsto_massZeroFirstCorrectorMatrix_three_spectral),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrongClient,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.Client.massZeroNorthStrongLimit_eq_firstMatrix),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrongClient,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.Client.tendsto_massZeroFirstCorrectorMatrix_b2A1_rows),
    (`SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrongClient,
      `SquareIce.MassiveMultiplier.MassZeroB2A1Strong.Client.balancedPlane_massZero_b2A1_rows)]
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
          logInfo m!"B2A1-SPECTRAL-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print $stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"B2A1-SPECTRAL-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"B2A1-SPECTRAL-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"B2A1-SPECTRAL-MODULE-OK|{target}"
    logInfo m!"B2A1-SPECTRAL-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"B2A1-SPECTRAL-AUDIT-OK|two modules"
  logInfo m!"B2A1-SPECTRAL-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
