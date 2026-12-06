import SquareIce.Analysis.CumulativeNonperiodicQhcomp
import SquareIce.TorusLimit.O1PhysicalCoherentCommonPlane

set_option warningAsError true

/-!
# Balanced-common-limit clients of nonperiodic finite-cutoff `qhcomp`

The first client uses only the actual radius/crossing dictionaries on the
balanced common limit.  It requires no old `hX`, no periodic resolution and no
first-defect estimate.  The second adds the new physical common-plane
statistics for increment summability; its original-height comparison keeps
both the first-defect input and the stronger legacy Parseval sign law explicit.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace Filter
open Classical

namespace SquareIce.Analysis.CumulativeNonperiodicQhcompClient

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.CumulativeQaddUpper
open SquareIce.Analysis.O2CoherentBandMoments
open SquareIce.Analysis.CumulativePhaseCorrectedMass
open SquareIce.Analysis.CumulativeNonperiodicQhcomp
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2SpectralTraceLimit
open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.TorusLimit.O1PhysicalCoherentCommonPlane
open SquareIce.EnvironmentCompact SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.OrderedRectangleCrossings
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentE3
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLimitInvariantAEPackage
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCanonicalE135
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Actual balanced-limit nonperiodic spectral sandwich.  The radius and
ordered-crossing dictionaries are the only geometric identifications beyond
`H` and `U`; no legacy sign law or first-defect estimate is assumed. -/
theorem commonLimit_exists_cumulative_nonperiodic_spectralSandwich
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r)
    (hZ : ∀ (ω : Environment) (x : Lattice) (t : ℝ) (d : Fin 4),
      A.Z ω x t d = actualOrderedCrossingZ ω x t d)
    (level : ℕ) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
    let hfinite := actualOddFiniteField E.model A R
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      (∀ z : Lattice, (∫ x, character z x ∂ν) =
        ⟪cumulativeObservable E.model hfinite level,
          translateLp E.model 2 z (cumulativeObservable E.model hfinite level)⟫_ℂ) ∧
      ν {0} = 0 ∧
      4 * ‖cumulativeObservable E.model hfinite level‖ ^ 2 - 1 ≤
        (∫ x, transverseSymbol x ∂ν) ∧
      (∫ x, transverseSymbol x ∂ν) ≤
        4 * ‖cumulativeObservable E.model hfinite level‖ ^ 2 := by
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
  let hfinite := actualOddFiniteField E.model A R
  obtain ⟨_hraw, _hbal, _hzero, _hflip, hE3, hcanonical,
    _hAE, _hcov, _horth, _hsign⟩ :=
    commonLimit_nativeRealization_of_actualJordanCutArmTails H U A hK
  have hfield : hfinite = hcanonical := Subsingleton.elim _ _
  subst hfinite
  have hcross : O1AECount.AEInterface E.model A :=
    O1PhysicalNesting.CommonPlane.aeInterface_of_Z_eq E.model A hZ hcanonical
  obtain ⟨K, _hKpos, hKbound⟩ :=
    coherent_exists_uniform_originalEvenMoment_allLevels_bound_ae
      E.model A R hcross hE3 1
  have hK : ∀ n, ‖dyadicObservable E.model hcanonical n‖ ^ 2 ≤ K := by
    intro n
    apply dyadic_norm_sq_le_of_originalSecondMoment_bound
    intro x
    simpa only [mul_one] using (hKbound n x).2
  exact exists_cumulative_nonperiodic_spectralSandwich
    E.model hcanonical hE3 level K hK

/-- Actual balanced-limit original-height comparison.  The new physical
common-plane statistics supplies summability from `hfirst`; legacy Parseval
is a separate, visibly retained hypothesis and is not inferred from `hE3`. -/
theorem commonLimit_exists_cumulative_nonperiodic_qhcomp
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r)
    (hZ : ∀ (ω : Environment) (x : Lattice) (t : ℝ) (d : Fin 4),
      A.Z ω x t d = actualOrderedCrossingZ ω x t d)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      (commonLimitCertificate H U).balancedPlaneLimit.model.π
        (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ A.beta))
    (SL : E3PhysicalComponentSignInput
      (commonLimitCertificate H U).balancedPlaneLimit.model)
    (level : ℕ) (r : ℝ)
    (p : ComponentFacePath 0 ((⌊r⌋, 0) : Lattice))
    (hsep : (2 : ℝ) ^ level ≤ lInfinityDist ((⌊r⌋, 0) : Lattice) 0) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
    let hfinite := actualOddFiniteField E.model A R
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      (∀ z : Lattice, (∫ x, character z x ∂ν) =
        ⟪cumulativeObservable E.model hfinite level,
          translateLp E.model 2 z (cumulativeObservable E.model hfinite level)⟫_ℂ) ∧
      ν {0} = 0 ∧
      |(∫ x, transverseSymbol x ∂ν) - manuscriptHeightEnergy E.model.π r| ≤
        1 + 2 * phaseTailEnergy E.model hfinite level ((⌊r⌋, 0) : Lattice) := by
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
  let hfinite := actualOddFiniteField E.model A R
  have hstats := commonLimit_physicalCoherentCommonPlaneStatistics H U A hK hZ hfirst
  have hcross : O1AECount.AEInterface E.model A :=
    O1PhysicalNesting.CommonPlane.aeInterface_of_Z_eq E.model A hZ hfinite
  obtain ⟨K, _hKpos, hKbound⟩ :=
    coherent_exists_uniform_originalEvenMoment_allLevels_bound_ae
      E.model A R hcross hstats.coherentE3 1
  have hK : ∀ n, ‖dyadicObservable E.model hfinite n‖ ^ 2 ≤ K := by
    intro n
    apply dyadic_norm_sq_le_of_originalSecondMoment_bound
    intro x
    simpa only [mul_one] using (hKbound n x).2
  exact exists_cumulative_nonperiodic_qhcomp E.model hfinite
    hstats.coherentE3 SL level K hK (fun z => hstats.increment_l2 z) r p hsep

end

end SquareIce.Analysis.CumulativeNonperiodicQhcompClient
