import SquareIce.Components.FullPlaneCoherentSignLaw

/-!
# Positive-denominator conditional marked-sign laws

The existing full-plane sign theorem is an event-integral identity.  This
module records its actual conditional-probability form on a fixed compatible
physical-component stratum.  Positive mass of the conditioning event is an
explicit hypothesis; no positivity is inferred from the sign identity.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.PositiveConditioning

open CoherentE3 ComponentNormalized SquareIce.TorusLimit
open SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw

noncomputable section

/-- On a selected event lying almost everywhere in one compatible
`n`-component stratum, the marked sign event has the exact mass `(2^n)⁻¹`
times the mass of the conditioning event.  This unnormalized identity also
holds when the conditioning mass is zero. -/
theorem measureReal_markedSignEvent_inter_of_fixedStratum {D : StationaryModel}
    (S : CoherentConsumer.CoherentE3Input D) {s : Finset OddFaceIndex}
    (σ : s → Bool) (B : Set Environment)
    (hB : MeasurableSet[selectedGeometrySigma] B) (n : ℕ)
    (hstratum : ∀ᵐ ω ∂D.π.restrict B, FairStratum σ n ω) :
    D.π.real (B ∩ MarkedSignEvent σ) = (2 ^ n : ℝ)⁻¹ * D.π.real B := by
  have hBamb : MeasurableSet B := selectedGeometrySigma_le B hB
  have hE : MeasurableSet (MarkedSignEvent σ) := measurableSet_markedSignEvent σ
  have hleft :
      (∫ ω in B, if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0 ∂D.π) =
        D.π.real (B ∩ MarkedSignEvent σ) := by
    rw [← integral_indicator_one (hBamb.inter hE)]
    rw [← integral_indicator hBamb]
    apply integral_congr_ae
    filter_upwards [] with ω
    by_cases hωB : ω ∈ B <;> by_cases hωE : ω ∈ MarkedSignEvent σ <;>
      simp [hωB, hωE]
  rw [← hleft, integral_markedSignEvent_eq_fair S σ B hB]
  calc
    _ = ∫ _ω in B, (2 ^ n : ℝ)⁻¹ ∂D.π := by
      apply integral_congr_ae
      filter_upwards [hstratum] with ω hω
      obtain ⟨hg, hc, hn⟩ := hω
      simp only [markSignFairAverage, dif_pos hg, if_pos hc, hn]
    _ = (2 ^ n : ℝ)⁻¹ * D.π.real B := by
      rw [integral_const]
      simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
      ring

/-- **Actual conditional marked-sign law.**  With an explicitly positive
conditioning denominator, the conditional probability of any prescribed mark
sign vector on its fixed compatible physical-component stratum is exactly
`2^(-n)`.  Duplicate marks are already accounted for by `n`. -/
theorem conditional_markedSignProbability_of_fixedStratum {D : StationaryModel}
    (S : CoherentConsumer.CoherentE3Input D) {s : Finset OddFaceIndex}
    (σ : s → Bool) (B : Set Environment)
    (hB : MeasurableSet[selectedGeometrySigma] B) (n : ℕ)
    (hstratum : ∀ᵐ ω ∂D.π.restrict B, FairStratum σ n ω)
    (hpos : 0 < D.π.real B) :
    D.π.real (B ∩ MarkedSignEvent σ) / D.π.real B = (2 ^ n : ℝ)⁻¹ := by
  rw [measureReal_markedSignEvent_inter_of_fixedStratum S σ B hB n hstratum]
  field_simp [ne_of_gt hpos]

end

end SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.PositiveConditioning
