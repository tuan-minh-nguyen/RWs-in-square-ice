import SquareIce.TorusLimit.CanonicalActualExternalBoundariesClient
import SquareIce.Components.CoherentBandAndShear
import SquareIce.Components.CoherentSomeChangingBand

/-!
# Canonical common-law E1/E3/E4/E5 assembly

On the common rectangular limit, this module joins the already constructed
native flips and coherent signs, the canonical exhaustive exterior circuits,
and the uniform source-energy moments. Every dyadic band and every exterior
certificate uses the same finiteness field. The rectangular-limit,
DKKLM nesting/alternation, same-scale crossing and uniform positive-circuit
inputs remain explicit hypotheses of the constructor. This is a bounded
assembly, not an unconditional proof of those inputs or of O1.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open scoped BigOperators ENNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory Filter Classical Set
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.AEActualBandData
open SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.CompatibleO1.UnsignedCovariance
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentSomeChangingBand
open SquareIce.ComponentBandBridge.O1O3CoherentBatch
open SquareIce.TorusLimit

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCanonicalE135

open SquareIce.EnvironmentCompact SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior
open SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.Client

noncomputable section

/-- The canonical exterior event together with the genuine finite-record
selected interfaces and exhaustive circuits at every dyadic scale and mark. -/
def CanonicalE135Event
    (E : E1.BalancedPlaneLimit)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω)
    (ω : Environment) : Prop :=
  CommonDyadicExteriorEvent E hfinite
      (fun n => canonicalDyadicExternalBoundaries E hfinite n) ω ∧
    (∀ (n : ℕ) (i : OddFaceIndex),
      NativeExteriorCircuitCertificate
        (AEActualBandData.dyadicBand E.model hfinite n) ω i) ∧
    (∀ (n : ℕ) (i : OddFaceIndex),
      NativeExteriorInterfaceCertificate
        (AEActualBandData.dyadicBand E.model hfinite n) ω i)

/-- The corrected coherent sign law identifies every positive native shell
with the actual source energy. The proof uses only the transported coherent
observable class, not the stronger legacy unrestricted sign record. -/
theorem coherent_integral_originalSecondMoment_add_two_eq_sourceDyadicEnergy_succ
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x : Lattice) :
    (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite (j + 2)) x ω) ^ 2 ∂D.π) =
      ∫ ω, sourceDyadicEnergy (normalizedHeight ω) x (j + 1) ∂D.π := by
  calc
    (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite (j + 2)) x ω) ^ 2 ∂D.π) =
        ∫ ω, originalUnsignedCrossKernel D hfinite (j + 2) (j + 2) x x ω ∂D.π :=
      CoherentConsumer.integral_originalSecondMoment_eq_unsignedCrossKernel
        S hfinite (j + 2) x
    _ = ∫ ω, physicalSameScaleMoment D hfinite (j + 2) x x ω ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω =>
        originalUnsignedCrossKernel_eq_physicalSameScaleMoment D hfinite (j + 2) x ω)
    _ = ∫ ω, sourceDyadicEnergy (normalizedHeight ω) x (j + 1) ∂D.π :=
      integral_congr_ae (ae_physicalSameScaleMoment_add_two_eq_sourceDyadicEnergy_succ
        D hfinite j x)

/-- One common-model native E1/E3/E4/E5 package. `exterior` retains the
coherent sign law and E4 canonical nesting consumer. The other two fields
are the uniform E5 source moments and their exact cumulative consequence.
No field introduces another finiteness witness. -/
structure CanonicalE135Assembly
    (E : E1.BalancedPlaneLimit)
    (A : CrossingArmTails Environment Lattice Lattice E.model.π)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω)
    (hcross : ActualSameScaleCrossingInterface E.model A)
    (P : ActualUniformPositiveCircuitInput E.model) : Prop where
  exterior : CommonDyadicExteriorRealization E A hfinite hcross P
    (fun n => canonicalDyadicExternalBoundaries E hfinite n)
  ae_event : ∀ᵐ ω ∂E.model.π, CanonicalE135Event E hfinite ω
  source_moments : ∀ p : ℕ, ∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : Lattice) (j : ℕ),
    (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p ∂E.model.π) ≤ Cp
  cumulative_log : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x : Lattice),
    0 ≤ (∫ ω, cumulativeOriginalNormalizedValue E.model hfinite N x ω ^ 2 ∂E.model.π) ∧
    (∫ ω, cumulativeOriginalNormalizedValue E.model hfinite N x ω ^ 2 ∂E.model.π) ≤
      C * (1 + Real.logb 2 ((2 : ℝ) ^ N))

/-- Construct the canonical common package from the established common
rectangular limit. The full DKKLM interface is used only as the retained
nesting/alternation premise; it is not inferred from the canonical circuits. -/
theorem commonLimit_canonicalE135Assembly
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
    let hfinite := actualOddFiniteField E.model A R
    ∀ (_hX : ∀ n : ℕ, DKKLMFullPlaneInterface
      (canonicalDyadicExternalBoundaries E hfinite n))
      (hcross : ActualSameScaleCrossingInterface E.model A)
      (P : ActualUniformPositiveCircuitInput E.model),
      CanonicalE135Assembly E A hfinite hcross P := by
  dsimp only
  intro hX hcross P
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
  let hfinite := actualOddFiniteField E.model A R
  obtain ⟨exterior, hcert⟩ :=
    commonLimit_canonicalDyadicExterior_ae_nativeCertificates H U A hK hX hcross P
  exact {
    exterior := exterior
    ae_event := hcert
    source_moments := fun p =>
      exists_uniform_sourceDyadicEnergy_momentBound E.model A hcross p
    cumulative_log := by
      obtain ⟨C, B, hC, hB, hbound⟩ :=
        exists_cumulativeOriginalNormalizedValue_factorial_bound_coherent
          E.model A R hcross exterior.coherentE3
      have hCB : 0 < 2 * C * B := by positivity
      refine ⟨2 * C * B, hCB, fun N x => ?_⟩
      have hlog : Real.logb 2 ((2 : ℝ) ^ N) = (N : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      refine ⟨integral_nonneg (fun ω => sq_nonneg _), ?_⟩
      have h := hbound 1 (by omega) N x
      norm_num [hlog] at h ⊢
      nlinarith }
end

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCanonicalE135
