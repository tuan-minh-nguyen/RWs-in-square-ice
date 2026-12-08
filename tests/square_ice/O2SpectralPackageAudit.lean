import SquareIce.Analysis.O2FiniteSpectralDensity
import SquareIce.Analysis.O2FrequencyLattice
import SquareIce.Analysis.O2CutoffSpectralDensity
import SquareIce.Analysis.O2SpectralExistence
import SquareIce.Analysis.O2SpectralResolvent
import SquareIce.Analysis.O2SpectralTraceLimit
import SquareIce.Analysis.O2TranslationCovariance
import SquareIce.Analysis.O2ActualSpectralExistence
import Lean

/-! Full declaration audit for the spectral modules. The actual-spectral
module requires the separately owned `O2RegularizedSymmetry`; its preview source
and hash are recorded in the handoff. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

elab "audit_spectral_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut signatures : Nat := 0
  let mut indexOnly : Nat := 0
  for declaration in declarations do
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"/** FULL SIGNATURE */ @{declaration} : {info.type}"
      signatures := signatures + 1
    else
      logInfo m!"/** COMPILER INDEX ONLY; NO ConstantInfo */ {declaration}"
      indexOnly := indexOnly + 1
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
    if axioms.isEmpty then
      logInfo m!"/** AXIOMS */ {declaration} : []"
    else
      logInfo m!"/** AXIOMS */ {declaration} : {axioms.toList}"
  logInfo m!"/** MODULE TOTAL */ {mod.getId}: declarations={declarations.size}, signatures={signatures}, indexOnly={indexOnly}"

audit_spectral_module SquareIce.Analysis.O2FiniteSpectralDensity
audit_spectral_module SquareIce.Analysis.O2FrequencyLattice
audit_spectral_module SquareIce.Analysis.O2CutoffSpectralDensity
audit_spectral_module SquareIce.Analysis.O2SpectralExistence
audit_spectral_module SquareIce.Analysis.O2SpectralResolvent
audit_spectral_module SquareIce.Analysis.O2SpectralTraceLimit
audit_spectral_module SquareIce.Analysis.O2TranslationCovariance
audit_spectral_module SquareIce.Analysis.O2ActualSpectralExistence
