import SquareIce.Probability.RaySpinkaMaximalDomainSearchClient

set_option warningAsError true
set_option pp.proofs true
set_option pp.fullNames true

open Lean Meta Elab Command

private def maximalDomainModules : NameSet := ({} : NameSet)
  |>.insert `SquareIce.Probability.RaySpinkaMaximalEvenDomain
  |>.insert `SquareIce.Probability.RaySpinkaMaximalDomainSearch
  |>.insert `SquareIce.Probability.RaySpinkaMaximalDomainSearchClient

private def permittedAxioms : NameSet := ({} : NameSet)
  |>.insert `propext
  |>.insert `Classical.choice
  |>.insert `Quot.sound

private def requiredDeclarations : Array Name := #[
  `SquareIce.RaySpinka.MaximalEvenDomain.actual_compatible,
  `SquareIce.RaySpinka.MaximalEvenDomain.largestPossible_congr,
  `SquareIce.RaySpinka.MaximalEvenDomain.largestPossible_correct,
  `SquareIce.RaySpinka.MaximalEvenDomain.query_spec,
  `SquareIce.RaySpinka.MaximalEvenDomain.unobserved_card_decrease,
  `SquareIce.RaySpinka.MaximalEvenDomain.search_spec,
  `SquareIce.RaySpinka.MaximalEvenDomain.protected_subset_of_admissible,
  `SquareIce.RaySpinka.MaximalEvenDomain.search_observations_disjoint,
  `SquareIce.RaySpinka.MaximalEvenDomain.Client.cap_initial_largestPossible,
  `SquareIce.RaySpinka.MaximalEvenDomain.Client.cap_initial_disagreement_query,
  `SquareIce.RaySpinka.MaximalEvenDomain.Client.actual_domain_protects_core,
  `SquareIce.RaySpinka.MaximalEvenDomain.Client.run_spec]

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

/-- Dynamically attributes every declaration in the three newly elaborated
modules to its actual source module, prints its complete elaborated signature,
and recursively audits its proof closure.  Private and generated declarations
are included by enumerating `const2ModIdx`, not by parsing source text. -/
elab "audit_maximal_domain_modules" : command => do
  let env ← getEnv
  let allNames := env.const2ModIdx.keysArray.qsort Name.quickLt
  let mut audited : NameSet := {}
  let mut count : Nat := 0
  let mut implementationArtifacts : Nat := 0
  for name in allNames do
    let some idx := env.getModuleIdxFor? name | continue
    let moduleName := env.allImportedModuleNames[idx.toNat]!
    if maximalDomainModules.contains moduleName then
      match (env.setExporting false).find? name with
      | none =>
        implementationArtifacts := implementationArtifacts + 1
        logInfo m!"AUDIT_IMPLEMENTATION_ARTIFACT module={moduleName}; name={name}; no kernel ConstantInfo"
      | some info =>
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

audit_maximal_domain_modules
