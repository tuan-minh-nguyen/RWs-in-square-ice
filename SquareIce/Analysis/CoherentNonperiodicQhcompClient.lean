import SquareIce.Analysis.CoherentCumulativeParseval
import SquareIce.Analysis.CumulativeNonperiodicQhcompClient

set_option warningAsError true

/-!
# Genuine balanced-common-limit clients of coherent Parseval

The actual physical common-plane statistics supplies coherent signs and shell
second moments. The unrestricted legacy sign premise is no longer present.
All covariance, zero-atom, cutoff and real-radius conclusions are retained.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory UnitAddTorus RCLike InnerProductSpace Filter
open scoped Classical

namespace SquareIce.Analysis.CoherentCumulativeParseval.Client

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
open SquareIce.Analysis.CoherentCumulativeParseval

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Balanced-common-limit original-height comparison with the same actual
geometric inputs as the legacy client, but no `SL`. -/
theorem coherent_commonLimit_exists_cumulative_nonperiodic_qhcomp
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
  have hKbound' : ∀ n, ‖dyadicObservable E.model hfinite n‖ ^ 2 ≤ K := by
    intro n
    apply dyadic_norm_sq_le_of_originalSecondMoment_bound
    intro x
    simpa only [mul_one] using (hKbound n x).2
  exact coherent_exists_cumulative_nonperiodic_qhcomp E.model hfinite
    hstats.coherentE3 level K hKbound' (fun z => hstats.increment_l2 z) r p hsep

/-- A nonempty finite-cutoff client at real radius `16` and level `4`.
The existential measure still satisfies the covariance identity at every
translate, and `ν {0} = 0`; this is not a zero-radius or empty-band test. -/
theorem coherent_commonLimit_qhcomp_sixteen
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
    (p : ComponentFacePath 0 ((16 : ℤ), 0)) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
    let hfinite := actualOddFiniteField E.model A R
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      (∀ z : Lattice, (∫ x, character z x ∂ν) =
        ⟪cumulativeObservable E.model hfinite 4,
          translateLp E.model 2 z (cumulativeObservable E.model hfinite 4)⟫_ℂ) ∧
      ν {0} = 0 ∧
      |(∫ x, transverseSymbol x ∂ν) - manuscriptHeightEnergy E.model.π 16| ≤
        1 + 2 * phaseTailEnergy E.model hfinite 4 ((⌊(16 : ℝ)⌋, 0) : Lattice) := by
  have hp : ComponentFacePath 0 ((⌊(16 : ℝ)⌋, 0) : Lattice) := by
    norm_num
    exact p
  have hsep : (2 : ℝ) ^ 4 ≤ lInfinityDist ((⌊(16 : ℝ)⌋, 0) : Lattice) 0 := by
    norm_num [lInfinityDist]
  exact coherent_commonLimit_exists_cumulative_nonperiodic_qhcomp
    H U A hK hZ hfirst 4 16 hp hsep

end

end SquareIce.Analysis.CoherentCumulativeParseval.Client

#print axioms SquareIce.Analysis.CoherentCumulativeParseval.coherent_inner_dyadicIncrementBetweenLp_eq_zero_of_ne
#print axioms SquareIce.Analysis.CoherentCumulativeParseval.coherent_summable_dyadicIncrementBetweenLp
#print axioms SquareIce.Analysis.CoherentCumulativeParseval.coherent_qhtail_integral_heightIncrementBetween_sq_eq_tsum
#print axioms SquareIce.Analysis.CoherentCumulativeParseval.coherent_inner_dyadic_eq_zero_of_ne
#print axioms SquareIce.Analysis.CoherentCumulativeParseval.coherent_cumulative_secondMoment_eq_sum
#print axioms SquareIce.Analysis.CoherentCumulativeParseval.coherent_qhtail_integral_originalHeightIncrement_sq_eq_fixedPhase_tsum
#print axioms SquareIce.Analysis.CoherentCumulativeParseval.coherent_qhtail_integral_originalHeightIncrement_sq_eq_phase_tsum
#print axioms SquareIce.Analysis.CoherentCumulativeParseval.coherent_qhtail_manuscriptHeightEnergy_eq_two_phase_tsum
#print axioms SquareIce.Analysis.CoherentCumulativeParseval.coherent_phaseShellEnergy_eq_two_norm_of_lInfinityDist
#print axioms SquareIce.Analysis.CoherentCumulativeParseval.coherent_phaseBase_eq_two_cumulative_norm_of_lInfinityDist
#print axioms SquareIce.Analysis.CoherentCumulativeParseval.coherent_manuscriptHeightEnergy_eq_four_norm_add_two_phaseTail
#print axioms SquareIce.Analysis.CoherentCumulativeParseval.coherent_exists_cumulative_nonperiodic_qhcomp
#print axioms SquareIce.Analysis.CoherentCumulativeParseval.coherent_exists_cumulative_nonperiodic_qhcomp_uniform
#print axioms SquareIce.Analysis.CoherentCumulativeParseval.coherent_exists_uniform_nonperiodic_qhcomp_east_nat
#print axioms SquareIce.Analysis.CoherentCumulativeParseval.coherent_inputs_exists_uniform_nonperiodic_qhcomp_east_nat
#print axioms SquareIce.Analysis.CoherentCumulativeParseval.Client.coherent_commonLimit_exists_cumulative_nonperiodic_qhcomp
#print axioms SquareIce.Analysis.CoherentCumulativeParseval.Client.coherent_commonLimit_qhcomp_sixteen
