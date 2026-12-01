import SquareIce.Analysis.O2AveragingDifference
import SquareIce.Analysis.O2LowFrequency
import SquareIce.Analysis.O2RealProjection
import SquareIce.Analysis.O2RegularizedHigherMoments
import SquareIce.Analysis.O2DyadicSummation
import SquareIce.Analysis.O2StationaryComparison
import SquareIce.Analysis.O2FiniteSpectralDensity
import SquareIce.Analysis.O2CutoffSpectralDensity
import SquareIce.Analysis.O2RegularizedSymmetry
import SquareIce.Analysis.O2LowFrequencyAssembly
import SquareIce.Analysis.O2AveragingWeights
import SquareIce.Analysis.O2ProjectionSymmetry
import SquareIce.Analysis.O2ActualComparisonAssembly
import SquareIce.Analysis.O2SpectralExistence
import SquareIce.Analysis.O2ActualSpectralExistence
import SquareIce.Analysis.O2CutoffProjectionErrors
import SquareIce.Analysis.O2ExplicitAveraging
import SquareIce.Analysis.O2SpectralResolvent
import SquareIce.Analysis.O2MaximalMoment
import SquareIce.Analysis.O2SpectralTraceLimit
import SquareIce.Analysis.O2LogarithmicSplit
import SquareIce.Analysis.O2FrequencyLattice
import SquareIce.Analysis.O2ActualBandLowFrequency
import SquareIce.Analysis.O2DyadicPathMaximum
import SquareIce.Analysis.O2DiscreteEighthMoment
import SquareIce.Analysis.O2ActualCurrentMoments
import Lean

/-!
O2-only build-time audit, adapted from tests/square_ice/RadialCellCrossingAudit.lean.
The independent O2 development verifier compiles this file without changing
the shared source build or the shared verification registry. Every declaration of the
O2 mathematical modules is checked for dependence on nonstandard logical axioms.
-/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

elab "audit_o2_module_axioms " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"@{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on axioms: {axioms.toList}"
    if axioms.isEmpty then
      logInfo m!"{declaration} does not depend on any axioms"
    else
      logInfo m!"{declaration} depends on axioms: {axioms.toList}"
  logInfo m!"Audited {declarations.size} declarations in {mod.getId}"

audit_o2_module_axioms SquareIce.Analysis.O2PhysicalFaceLp
audit_o2_module_axioms SquareIce.Analysis.O2CorrectorExponentCompatibility
audit_o2_module_axioms SquareIce.Analysis.O2ManuscriptMultiplier
audit_o2_module_axioms SquareIce.Analysis.O2ProjectionFatou
audit_o2_module_axioms SquareIce.Analysis.O2StrongProjection
audit_o2_module_axioms SquareIce.Analysis.O2ForwardProjection
audit_o2_module_axioms SquareIce.Analysis.O2CellProjectionLp
audit_o2_module_axioms SquareIce.Analysis.O2HodgeProjection
audit_o2_module_axioms SquareIce.Analysis.O2GeneralVectorProjection
audit_o2_module_axioms SquareIce.Analysis.O2MassZeroCovariance
audit_o2_module_axioms SquareIce.Analysis.O2LowFrequency
audit_o2_module_axioms SquareIce.Analysis.O2QuantitativeMass
audit_o2_module_axioms SquareIce.Analysis.O2RealProjection

audit_o2_module_axioms SquareIce.Analysis.O2ProjectionErrors

audit_o2_module_axioms SquareIce.Analysis.O2RegularizedCutoff

audit_o2_module_axioms SquareIce.Analysis.O2CoherentBandMoments

audit_o2_module_axioms SquareIce.Analysis.O2AveragingDifference

audit_o2_module_axioms SquareIce.Analysis.O2RegularizedHigherMoments

audit_o2_module_axioms SquareIce.Analysis.O2DyadicSummation

audit_o2_module_axioms SquareIce.Analysis.O2StationaryComparison

audit_o2_module_axioms SquareIce.Analysis.O2FiniteSpectralDensity

audit_o2_module_axioms SquareIce.Analysis.O2CutoffSpectralDensity

audit_o2_module_axioms SquareIce.Analysis.O2RegularizedSymmetry

audit_o2_module_axioms SquareIce.Analysis.O2LowFrequencyAssembly

audit_o2_module_axioms SquareIce.Analysis.O2AveragingWeights

audit_o2_module_axioms SquareIce.Analysis.O2ProjectionSymmetry

audit_o2_module_axioms SquareIce.Analysis.O2ActualComparisonAssembly

audit_o2_module_axioms SquareIce.Analysis.O2SpectralExistence

audit_o2_module_axioms SquareIce.Analysis.O2ActualSpectralExistence

audit_o2_module_axioms SquareIce.Analysis.O2CutoffProjectionErrors

audit_o2_module_axioms SquareIce.Analysis.O2ExplicitAveraging

audit_o2_module_axioms SquareIce.Analysis.O2SpectralResolvent

audit_o2_module_axioms SquareIce.Analysis.O2MaximalMoment

audit_o2_module_axioms SquareIce.Analysis.O2SpectralTraceLimit

audit_o2_module_axioms SquareIce.Analysis.O2LogarithmicSplit
audit_o2_module_axioms SquareIce.Analysis.O2FrequencyLattice

audit_o2_module_axioms SquareIce.Analysis.O2ActualBandLowFrequency

audit_o2_module_axioms SquareIce.Analysis.O2DyadicPathMaximum

audit_o2_module_axioms SquareIce.Analysis.O2DiscreteEighthMoment

audit_o2_module_axioms SquareIce.Analysis.O2ActualCurrentMoments
