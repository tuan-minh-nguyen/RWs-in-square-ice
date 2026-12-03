import SquareIce.Analysis.O2NativeCelwideSpectralClient
import SquareIce.Analysis.O2NativeCelwideVarianceClient
import Lean.Util.CollectAxioms
import Lean.PrettyPrinter

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit false
set_option pp.instances true
set_option pp.maxSteps 1000000

open Lean Elab Command Meta

private def auditTargets : List Name :=
  [`SquareIce.Analysis.O2NativeCelwideSpectral,
   `SquareIce.Analysis.O2NativeCelwideSpectralClient,
   `SquareIce.Analysis.O2NativeCelwideVariance,
   `SquareIce.Analysis.O2NativeCelwideVarianceClient]

private def constantKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .inductInfo _ => "inductive"

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut entries : Array (Name × Name × ConstantInfo) := #[]
  for (name, info) in env.constants.toList do
    match env.getModuleIdxFor? name with
    | none => pure ()
    | some idx =>
      let moduleName := env.header.moduleNames[idx.toNat]!
      if auditTargets.contains moduleName then
        entries := entries.push (moduleName, name, info)
  let sorted := entries.qsort fun a b => Name.lt a.2.1 b.2.1
  if sorted.isEmpty then
    throwError "fatal: zero declaration metadata for new modules"
  for target in [`SquareIce.Analysis.O2NativeCelwideSpectral,
      `SquareIce.Analysis.O2NativeCelwideVariance,
      `SquareIce.Analysis.O2NativeCelwideVarianceClient] do
    unless sorted.any fun a => a.1 == target do
      throwError "fatal: zero declaration metadata for required module {target}"
  for (moduleName, name, info) in sorted do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless axiomName == `propext || axiomName == `Classical.choice ||
          axiomName == `Quot.sound do
        throwError "forbidden axiom {axiomName} in {name}"
    let signature ← liftTermElabM do ppExpr info.type
    IO.println "DECLARATION_BEGIN"
    IO.println s!"MODULE\t{moduleName}"
    IO.println s!"NAME\t{name}"
    IO.println s!"KIND\t{constantKind info}"
    IO.println s!"SIGNATURE\n{signature}"
    IO.println s!"AXIOMS\t{axioms.toList}"
    IO.println "DECLARATION_END"
  IO.println s!"AUDIT_OK\tentries={sorted.size}"
