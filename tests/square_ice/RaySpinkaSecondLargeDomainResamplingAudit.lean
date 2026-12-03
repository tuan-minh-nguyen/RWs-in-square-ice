/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaSecondLargeDomainResamplingClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed signature and axiom census for A5.  Every
public/generated/private entry attributed to either new module is included. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let source := `SquareIce.Probability.RaySpinkaSecondLargeDomainResampling
  let client := `SquareIce.Probability.RaySpinkaSecondLargeDomainResamplingClient
  let sourceRequired : Array Name := #[
    `SquareIce.RaySpinka.SecondLargeDomain.secondFibreMass,
    `SquareIce.RaySpinka.SecondLargeDomain.secondFibreMass_ne_top,
    `SquareIce.RaySpinka.SecondLargeDomain.secondFibreMass_eq_map_snd,
    `SquareIce.RaySpinka.SecondLargeDomain.conditionalFirst,
    `SquareIce.RaySpinka.SecondLargeDomain.conditionalFirst_apply_of_ne_zero,
    `SquareIce.RaySpinka.SecondLargeDomain.secondFibreMass_mul_conditionalFirst,
    `SquareIce.RaySpinka.SecondLargeDomain.secondFibreMass_toReal_mul_conditionalFirst_toReal,
    `SquareIce.RaySpinka.SecondLargeDomain.bind_secondMarginal_conditionalFirst,
    `SquareIce.RaySpinka.SecondLargeDomain.secondResamplingTriple,
    `SquareIce.RaySpinka.SecondLargeDomain.secondResamplingTriple_apply,
    `SquareIce.RaySpinka.SecondLargeDomain.secondResamplingTriple_map_original,
    `SquareIce.RaySpinka.SecondLargeDomain.secondResamplingTriple_map_resampled,
    `SquareIce.RaySpinka.SecondLargeDomain.secondResampling,
    `SquareIce.RaySpinka.SecondLargeDomain.secondResampling_map_fst,
    `SquareIce.RaySpinka.SecondLargeDomain.secondResampling_map_snd,
    `SquareIce.RaySpinka.SecondLargeDomain.expect_bind_fintype,
    `SquareIce.RaySpinka.SecondLargeDomain.expect_map_fintype,
    `SquareIce.RaySpinka.SecondLargeDomain.expect_eq_integral,
    `SquareIce.RaySpinka.SecondLargeDomain.probability_eq_toMeasure_real,
    `SquareIce.RaySpinka.SecondLargeDomain.probability_map_preimage,
    `SquareIce.RaySpinka.SecondLargeDomain.probability_union_le,
    `SquareIce.RaySpinka.SecondLargeDomain.ExteriorFactorization,
    `SquareIce.RaySpinka.SecondLargeDomain.secondResampling_eq_bind,
    `SquareIce.RaySpinka.SecondLargeDomain.conditional_average_expect,
    `SquareIce.RaySpinka.SecondLargeDomain.exterior_slice_of_factorization,
    `SquareIce.RaySpinka.SecondLargeDomain.secondResampling_expect_exterior_mul,
    `SquareIce.RaySpinka.SecondLargeDomain.secondResampling_expect_exterior_mul_output,
    `SquareIce.RaySpinka.SecondLargeDomain.secondResampling_probability_le_two_mul,
    `SquareIce.RaySpinka.SecondLargeDomain.secondResampling_probability_interiorDisagreement_le]
  let clientRequired : Array Name := #[
    `SquareIce.RaySpinka.SecondLargeDomain.Client.pmfProbabilityMeasure,
    `SquareIce.RaySpinka.SecondLargeDomain.Client.coe_pmfProbabilityMeasure,
    `SquareIce.RaySpinka.SecondLargeDomain.Client.pmfProbabilityMeasure_map,
    `SquareIce.RaySpinka.SecondLargeDomain.Client.indepFun_secondResampling_of_exteriorFactorization,
    `SquareIce.RaySpinka.SecondLargeDomain.Client.indepFun_map_prodMap,
    `SquareIce.RaySpinka.SecondLargeDomain.Client.rawSecondResampling,
    `SquareIce.RaySpinka.SecondLargeDomain.Client.coe_rawSecondResampling,
    `SquareIce.RaySpinka.SecondLargeDomain.Client.rawSecondResampling_map_fst,
    `SquareIce.RaySpinka.SecondLargeDomain.Client.rawSecondResampling_map_snd,
    `SquareIce.RaySpinka.SecondLargeDomain.Client.rawSecondResampling_indepFun,
    `SquareIce.RaySpinka.SecondLargeDomain.Client.rawSecondResampling_real_event,
    `SquareIce.RaySpinka.SecondLargeDomain.Client.rawSecondResampling_real_interiorDisagreement_le,
    `SquareIce.RaySpinka.SecondLargeDomain.Client.nonempty_properInteriorExteriorCoupling_of_secondResampling]
  let targets : Array (Name × Array Name) :=
    #[(source, sourceRequired), (client, clientRequired)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  for (target, expected) in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, module) =>
      if module == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    unless expected.all indexed.contains do
      let missing := expected.filter (fun name => !indexed.contains name)
      throwError "required declarations missing from {target}: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let targetMetadataCount := 0
    let mut artifacts : Nat := targetMetadataCount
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
        logInfo m!"A5-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"A5-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"A5-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"A5-AUDIT-OK|{target}"
    logInfo m!"A5-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}"
  logInfo m!"A5-AUDIT-OK|source+client"
  logInfo m!"A5-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}"
