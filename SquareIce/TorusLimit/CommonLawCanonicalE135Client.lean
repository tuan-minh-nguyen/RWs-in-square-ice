import SquareIce.TorusLimit.CommonLawCanonicalE135

/-!
# Downstream consumers of the canonical E1/E3/E4/E5 assembly

The clients use one supplied canonical package. In particular, the exact E3
identity for a positive source shell is combined with the E5 uniform cap, and
the logarithmic cumulative bound is evaluated with `logb 2 (2^N) = N`.
No external input is discharged by these consumers.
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
open SquareIce.TorusLimit

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCanonicalE135.Client

open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCanonicalE135

noncomputable section

variable {E : E1.BalancedPlaneLimit}
variable {A : CrossingArmTails Environment Lattice Lattice E.model.π}
variable {hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω}
variable {hcross : ActualSameScaleCrossingInterface E.model A}
variable {P : ActualUniformPositiveCircuitInput E.model}

/-- The cumulative logarithmic estimate has the explicit linear-size form
`C * (1 + N)`, with no asymptotic notation or changed cutoff. -/
theorem cumulative_log_to_linear
    (Q : CanonicalE135Assembly E A hfinite hcross P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x : Lattice),
      0 ≤ (∫ ω, cumulativeOriginalNormalizedValue E.model hfinite N x ω ^ 2 ∂E.model.π) ∧
      (∫ ω, cumulativeOriginalNormalizedValue E.model hfinite N x ω ^ 2 ∂E.model.π) ≤
        C * (1 + (N : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := Q.cumulative_log
  refine ⟨C, hC, fun N x => ?_⟩
  have hlog : Real.logb 2 ((2 : ℝ) ^ N) = (N : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  simpa only [hlog] using hbound N x

/-- For every positive source shell, the exact coherent-sign identity and
its uniform E5 cap hold simultaneously on the canonical package. -/
theorem band_add_two_source_identity_and_cap
    (Q : CanonicalE135Assembly E A hfinite hcross P) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (j : ℕ) (x : Lattice),
      (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand E.model hfinite (j + 2)) x ω) ^ 2 ∂E.model.π) =
        ∫ ω, sourceDyadicEnergy (normalizedHeight ω) x (j + 1) ∂E.model.π ∧
      (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand E.model hfinite (j + 2)) x ω) ^ 2 ∂E.model.π) ≤ Cp := by
  obtain ⟨Cp, hCp, hbound⟩ := Q.source_moments 1
  refine ⟨Cp, hCp, fun j x => ?_⟩
  have hid := coherent_integral_originalSecondMoment_add_two_eq_sourceDyadicEnergy_succ
    Q.exterior.coherentE3 hfinite j x
  refine ⟨hid, ?_⟩
  rw [hid]
  simpa only [pow_one] using hbound x (j + 1)

/-- A genuine exhaustive exterior circuit and its finite-record selected
interface coexist at any prescribed dyadic scale and odd-face mark. -/
theorem ae_native_interface_and_circuit
    (Q : CanonicalE135Assembly E A hfinite hcross P) (n : ℕ) (i : OddFaceIndex) :
    ∀ᵐ ω ∂E.model.π,
      NativeExteriorInterfaceCertificate
        (AEActualBandData.dyadicBand E.model hfinite n) ω i ∧
      NativeExteriorCircuitCertificate
        (AEActualBandData.dyadicBand E.model hfinite n) ω i := by
  filter_upwards [Q.ae_event] with ω hω
  exact ⟨hω.2.2 n i, hω.2.1 n i⟩

end

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCanonicalE135.Client
