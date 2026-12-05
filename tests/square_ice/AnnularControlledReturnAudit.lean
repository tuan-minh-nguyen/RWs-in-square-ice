import SquareIce.Probability.RaySpinkaAnnularControlledReturn

set_option warningAsError true
set_option pp.proofs true
set_option pp.fullNames true

open Lean Meta Elab Command

private def annularModules : NameSet := ({} : NameSet)
  |>.insert `SquareIce.Probability.RaySpinkaAnnularControlledReturn

private def permittedAxioms : NameSet := ({} : NameSet)
  |>.insert `propext
  |>.insert `Classical.choice
  |>.insert `Quot.sound

private def requiredDeclarations : Array Name := #[
  `SquareIce.RaySpinka.AnnularControlledReturn.alternatingPath,
  `SquareIce.RaySpinka.AnnularControlledReturn.walkEndpoint_alternatingPath,
  `SquareIce.RaySpinka.AnnularControlledReturn.walkEndpoint_alternatingPath_two_mul,
  `SquareIce.RaySpinka.AnnularControlledReturn.alternatingPath_mem_firstInsideZeroHeightEvent,
  `SquareIce.RaySpinka.AnnularControlledReturn.uniformWalkLaw_alternatingPath_singleton,
  `SquareIce.RaySpinka.AnnularControlledReturn.uniformWalkLaw_alternatingPath_singleton_toReal,
  `SquareIce.RaySpinka.AnnularControlledReturn.firstInsideZeroHeightProbability_ge_alternatingPath,
  `SquareIce.RaySpinka.AnnularControlledReturn.firstInsideZeroHeightProbability_ge_two_pow_neg,
  `SquareIce.RaySpinka.AnnularControlledReturn.firstInsideZeroHeightProbability_ge_zpow_neg,
  `SquareIce.RaySpinka.AnnularControlledReturn.half_pow_le_inv_two_sqrt,
  `SquareIce.RaySpinka.AnnularControlledReturn.half_pow_succ_le_inv_four_sqrt,
  `SquareIce.RaySpinka.AnnularControlledReturn.probability_boundedGood_exactZeroFirstInside_pow_lower,
  `SquareIce.RaySpinka.AnnularControlledReturn.probability_sourceDomain_returnDepth_exactZeroFirstInside_pow_lower]

private def declarationKind (info : ConstantInfo) : String :=
  match info with
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .inductInfo _ => "inductive"

/-- Enumerate by compiler module attribution, including private/generated
 declarations, and recursively audit every kernel proof closure. -/
elab "audit_annular_controlled_return" : command => do
  let env ← getEnv
  let allNames := env.const2ModIdx.keysArray.qsort Name.quickLt
  let mut audited : NameSet := {}
  let mut count : Nat := 0
  let mut implementationArtifacts : Nat := 0
  for name in allNames do
    let some idx := env.getModuleIdxFor? name | continue
    let moduleName := env.allImportedModuleNames[idx.toNat]!
    if annularModules.contains moduleName then
      match (env.setExporting false).find? name with
      | none =>
        implementationArtifacts := implementationArtifacts + 1
        logInfo m!"AUDIT_IMPLEMENTATION_ARTIFACT module={moduleName}; name={name}; no kernel ConstantInfo"
      | some info =>
        match info with
        | .axiomInfo _ => throwError "new axiom declaration: {name}"
        | .opaqueInfo _ => throwError "new opaque declaration: {name}"
        | _ => pure ()
        audited := audited.insert name
        count := count + 1
        let axioms ← Lean.collectAxioms name
        let forbidden := axioms.filter fun ax => !permittedAxioms.contains ax
        unless forbidden.isEmpty do
          throwError "forbidden axioms in {name}: {forbidden}"
        let signature ← liftTermElabM <| Meta.ppExpr info.type
        logInfo m!"AUDIT_BEGIN\nmodule: {moduleName}\nname: {name}\nkind: {declarationKind info}\nsignature:\n{signature}\nrecursive_axioms: {axioms.toList}\nAUDIT_END"
  for required in requiredDeclarations do
    unless audited.contains required do
      throwError "required declaration was not dynamically discovered: {required}"
  logInfo m!"AUDIT_SUMMARY declarations={count}; implementation_artifacts={implementationArtifacts}; recursive closures restricted to propext, Classical.choice, Quot.sound"

audit_annular_controlled_return
