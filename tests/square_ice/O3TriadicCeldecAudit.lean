import SquareIce.Analysis.O3TriadicCeldecClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete compiler-attributed inventory for the fixed-cutoff chain. Every
available entry receives a full `@` signature and every entry receives an
individual axiom report. Metadata-only entries are reported, not discarded. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let flattenedNs := `SquareIce.FiniteCell.Grid
  let fineNs := `SquareIce.ComponentBandBridge.O3ActualFineCellContraction
  let energyNs := `SquareIce.ComponentBandBridge.O3ActualCeldecEnergy
  let scalarNs := `SquareIce.O3CeldecScalar
  let actualNs := `SquareIce.ComponentBandBridge.O3ActualCeldec
  let parametersNs := `SquareIce.O3CeldecParameters
  let triadicNs := `SquareIce.ComponentBandBridge.O3TriadicCeldec
  let clientNs := `SquareIce.ComponentBandBridge.O3TriadicCeldec.Client
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.Analysis.O3FlattenedNormalizedContraction, #[
      flattenedNs ++ `coarseQuadratic_le_of_tile_bounds,
      flattenedNs ++ `integral_flattened_dualEnergy_contraction_with_operator_moment]),
    (`SquareIce.Analysis.O3ActualFineCellContraction, #[
      fineNs ++ `actualCumulativeFineCell,
      fineNs ++ `exists_centered_fineCellDualPotential,
      fineNs ++ `actualCumulative_fineCellDualEnergy_contraction]),
    (`SquareIce.Analysis.O3ActualCeldecEnergy, #[
      energyNs ++ `actualCumulativeExpectedDualEnergy,
      energyNs ++ `actualCumulativeExpectedDualEnergy_large_le_small,
      energyNs ++ `actualCumulativeExpectedDualEnergy_pow_le_pow]),
    (`SquareIce.Analysis.O3CeldecScalar, #[
      scalarNs ++ `nested_global_scale_of_local,
      scalarNs ++ `celdec_remainder_le,
      scalarNs ++ `celdecay_of_energy_contraction]),
    (`SquareIce.Analysis.O3ActualCeldec, #[
      actualNs ++ `actualCumulative_fineCell_celdecay]),
    (`SquareIce.Analysis.O3CeldecParameters, #[
      parametersNs ++ `A, parametersNs ++ `outerLower, parametersNs ++ `b0,
      parametersNs ++ `b0_bounds, parametersNs ++ `a, parametersNs ++ `K,
      parametersNs ++ `den, parametersNs ++ `theta, parametersNs ++ `baseC,
      parametersNs ++ `C, parametersNs ++ `den_pos, parametersNs ++ `theta_mem,
      parametersNs ++ `baseC_nonneg, parametersNs ++ `C_pos,
      parametersNs ++ `one_le_C_mul_sqrt, parametersNs ++ `nested_ratio_eq_inv,
      parametersNs ++ `hsmall_at_b0, parametersNs ++ `hd_at_b0,
      parametersNs ++ `nested_local_scale_of_ratio]),
    (`SquareIce.Analysis.O3TriadicCeldec, #[
      triadicNs ++ `actualCumulative_triadic_celdec]),
    (`SquareIce.Analysis.O3TriadicCeldecClient, #[
      clientNs ++ `actualCumulative_triadic_celdec_of_cellwise_error])]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (target, expected) in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if declarations.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    unless expected.all declarations.contains do
      let missing := expected.filter (fun name => !declarations.contains name)
      throwError "required declarations are missing from {target}: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    for name in declarations do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix do
          throwError "noncanonical private declaration: {name}"
      else
        publicGenerated := publicGenerated + 1
      let visibility := if isPrivate then "private" else "publicGenerated"
      match fullEnv.find? name with
      | some info =>
        logInfo m!"CELDEC-FULL-SIGNATURE|module={target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"CELDEC-METADATA-ONLY-NO-CONSTANT-INFO|module={target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err => throwError "axiom attribution unavailable for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms in {name}: {axioms.toList}"
      logInfo m!"CELDEC-COLLECT-AXIOMS|module={target}|{visibility}|{name}|{axioms.toList}"
    logInfo m!"CELDEC-DYNAMIC-MODULE-AUDIT-OK|module={target}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadata={artifacts}|axiomInfoUnavailable=0"
