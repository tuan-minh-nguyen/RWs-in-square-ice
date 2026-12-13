import SquareIce.Components.Moments.ActualNormalizedSourceEnergy
import SquareIce.Components.Moments.ActualComponentCountMoments

/-!
# Actual higher even moments of normalized physical-component bands

We group the marked terms of each physical component before applying the
conditional Khintchine inequality. Using the conditional law of the signs
and the moment estimates for the source energy, we bound the even moments
uniformly in the dyadic level and the root. We treat the first two levels
separately.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open ActualNormalizedSourceEnergy
open CompatibleO1
open CompatibleO1.CoherentE3 CompatibleO1.CoherentConsumer
open SquareIce.TorusLimit

noncomputable section

/-- Grouped conditional Khintchine at an arbitrary real scale.  The energy is
obtained after coherent addition within each physical component, not from
independent marked seeds. -/
theorem expect_conditionalNormalizedBand_pow_two_mul_le (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) (p : ℕ) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      (conditionalNormalizedBand t s hgood x ε) ^ (2 * p)) ≤
      (ComponentSigns.oddDF p : ℝ) * (componentMoment t s hgood x x) ^ p := by
  classical
  simp_rw [conditionalNormalizedBand_eq_componentAmplitude]
  simpa only [ComponentSigns.band, ComponentSigns.energy, Finset.univ_inter,
    componentMoment, pow_two] using
    (ComponentSigns.expect_band_univ_pow_two_mul_le
      (fun c : physicalComponents s hgood => componentAmplitude t s hgood c x) p)

/-- Every moment of the actual source dyadic energy is integrable under the
same supplied E5 crossing interface used for its uniform moment bounds. -/
theorem integrable_sourceDyadicEnergy_pow (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (x : Lattice) (j p : ℕ) :
    Integrable (fun ω => (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p) D.π := by
  exact O1AECount.integrable_sourceDyadicEnergy_pow D E
    (fun y t ht => ae_of_all _ fun ω => hcross ω y t ht) x j p

/-- We integrate an even moment estimate over the fair signs of the physical
components. We only need the estimate on the event where the components
through the marked seeds are finite. -/
theorem integral_evenMoment_le_of_conditional_bound {D : StationaryModel}
    (S : CoherentE3Input D) {s : Finset OddFaceIndex} (hs : ∀ᵐ ω ∂D.π, GoodSeeds s ω)
    {K : ℝ} (F : SelectedSignObservable s K) (p : ℕ) {Y G : Environment → ℝ}
    (hY : Measurable Y) (hG : Integrable G D.π)
    (hactual : ∀ {ω : Environment} (h : GoodSeeds s ω),
      F.apply h (actualComponentSigns h) = Y ω)
    (hbound : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (𝔼 ε : physicalComponents s h → Bool, F.apply h ε ^ (2 * p)) ≤ G ω) :
    (∫ ω, Y ω ^ (2 * p) ∂D.π) ≤ ∫ ω, G ω ∂D.π := by
  let H : SelectedSignObservable s (K ^ (2 * p)) := {
    apply h ε := F.apply h ε ^ (2 * p)
    bounded := by
      intro ω h ε
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (F.bounded h ε) _
    coherent := by
      intro ω η hω hη hgeom ε
      exact congrArg (fun u : ℝ => u ^ (2 * p)) (F.coherent hω hη hgeom ε) }
  have heq : (fun ω => if h : GoodSeeds s ω then H.apply h (actualComponentSigns h)
      else 0) =ᵐ[D.π] fun ω => Y ω ^ (2 * p) := by
    filter_upwards [hs] with ω h
    rw [dif_pos h]
    exact congrArg (fun u : ℝ => u ^ (2 * p)) (hactual h)
  have hi : Integrable (fun ω => Y ω ^ (2 * p)) D.π := by
    apply Integrable.of_bound (hY.pow_const (2 * p)).aestronglyMeasurable (K ^ (2 * p))
    filter_upwards [hs] with ω h
    rw [Real.norm_eq_abs, ← hactual h]
    exact H.bounded h (actualComponentSigns h)
  have hfair := S.fair_sign_observable s _ H Set.univ MeasurableSet.univ
    (by simpa only [Measure.restrict_univ] using hi.congr heq.symm)
  rw [Measure.restrict_univ] at hfair
  rw [← integral_congr_ae heq, hfair]
  refine integral_mono_of_nonneg ?_ hG ?_
  · filter_upwards [hs] with ω h
    rw [dif_pos h]
    exact Finset.expect_nonneg (fun ε _ => Even.pow_nonneg ⟨p, by omega⟩ (F.apply h ε))
  · filter_upwards [hs] with ω h
    rw [dif_pos h]
    exact hbound h

/-- On the good event we identify the component energy at level j + 2
with the source energy at level j + 1. -/
theorem integral_originalEvenMoment_add_two_le_of_integrable
    (D : StationaryModel)
    (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (p j : ℕ) (x : Lattice)
    (hi : Integrable (fun ω => (sourceDyadicEnergy (normalizedHeight ω) x (j + 1)) ^ p)
      D.π) :
    0 ≤ (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite (j + 2)) x ω) ^ (2 * p) ∂D.π) ∧
    (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite (j + 2)) x ω) ^ (2 * p) ∂D.π) ≤
      (ComponentSigns.oddDF p : ℝ) *
        ∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x (j + 1)) ^ p ∂D.π := by
  let n := j + 2
  let s := commonDyadicCylinder D hfinite n n x x
  refine ⟨integral_nonneg (fun ω => Even.pow_nonneg ⟨p, by omega⟩ _), ?_⟩
  rw [← integral_const_mul]
  refine integral_evenMoment_le_of_conditional_bound S (ae_goodSeeds D hfinite s)
    (conditionalBandObservable (dyadicScale n) s x) p
    (AEActualBandData.measurable_normalizedValue (AEActualBandData.dyadicBand D hfinite n) x)
    (hi.const_mul (ComponentSigns.oddDF p : ℝ)) ?_ ?_
  · intro ω h
    exact conditionalNormalizedBand_actual_eq_normalizedValue_left D hfinite n n x x h
  · intro ω h
    rw [← physicalSameScaleMoment_add_two_eq_sourceDyadicEnergy_succ D hfinite j x h,
      physicalSameScaleMoment_of_good D hfinite n x x h]
    exact expect_conditionalNormalizedBand_pow_two_mul_le (dyadicScale n) s h x p

theorem integral_originalEvenMoment_add_two_le
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (p j : ℕ) (x : Lattice) :
    0 ≤ (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite (j + 2)) x ω) ^ (2 * p) ∂D.π) ∧
    (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite (j + 2)) x ω) ^ (2 * p) ∂D.π) ≤
      (ComponentSigns.oddDF p : ℝ) *
        ∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x (j + 1)) ^ p ∂D.π := by
  exact integral_originalEvenMoment_add_two_le_of_integrable D
    (CoherentE3Input.of_legacy S) hfinite p j x
    (integrable_sourceDyadicEnergy_pow D E hcross x (j + 1) p)

/-- The E5 source-energy moment bound becomes a uniform bound on every actual
positive native band moment, with the explicit Khintchine factor. -/
theorem exists_uniform_originalEvenMoment_add_two_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (p : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : Lattice) (j : ℕ),
      0 ≤ (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) (j + 2))
          x ω) ^ (2 * p) ∂D.π) ∧
      (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) (j + 2))
          x ω) ^ (2 * p) ∂D.π) ≤ Cp := by
  obtain ⟨Cs, hCs, hsource⟩ := exists_uniform_sourceDyadicEnergy_momentBound
    D E hcross p
  let hfinite := actualOddFiniteField D E hradius
  refine ⟨(ComponentSigns.oddDF p : ℝ) * Cs,
    mul_pos (by exact_mod_cast ComponentSigns.oddDF_pos p) hCs, fun x j => ?_⟩
  have hmain := integral_originalEvenMoment_add_two_le D E hcross S hfinite p j x
  refine ⟨hmain.1, hmain.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hsource x (j + 1)) (by positivity)

/-- A deterministic value envelope controls an even moment at any fixed native
level.  This is used only for the two initial levels. -/
theorem integral_originalEvenMoment_le_sameScaleValueBound_pow
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n p : ℕ) (x : Lattice) :
    0 ≤ (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω) ^ (2 * p) ∂D.π) ∧
    (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω) ^ (2 * p) ∂D.π) ≤
      (AEActualBandData.dyadicBand D hfinite n).sameScaleValueBound ^ (2 * p) := by
  let B := AEActualBandData.dyadicBand D hfinite n
  have hnonneg (ω : Environment) :
      0 ≤ (AEActualBandData.normalizedValue B x ω) ^ (2 * p) :=
    Even.pow_nonneg ⟨p, by omega⟩ _
  have hpoint (ω : Environment) :
      (AEActualBandData.normalizedValue B x ω) ^ (2 * p) ≤
        B.sameScaleValueBound ^ (2 * p) := by
    simpa only [BandMoments.abs_pow_two_mul] using pow_le_pow_left₀ (abs_nonneg _)
      (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound B x ω) (2 * p)
  refine ⟨integral_nonneg hnonneg, ?_⟩
  calc
    _ ≤ ∫ _ω : Environment, B.sameScaleValueBound ^ (2 * p) ∂D.π :=
      integral_mono_of_nonneg (ae_of_all _ hnonneg) (integrable_const _)
        (ae_of_all _ hpoint)
    _ = _ := by simp [B]

/-- Uniform actual `2p` moments at every native level, including the exact
initial envelopes `1` and `18`.  The constant may depend on `p`, but not on
the native level or the lattice point. -/
theorem exists_uniform_originalEvenMoment_allLevels_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (p : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (n : ℕ) (x : Lattice),
      0 ≤ (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) n)
          x ω) ^ (2 * p) ∂D.π) ∧
      (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) n)
          x ω) ^ (2 * p) ∂D.π) ≤ Cp := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨Cs, hCs, hbound⟩ := exists_uniform_originalEvenMoment_add_two_bound
    D E hradius hcross S p
  let K0 := (AEActualBandData.dyadicBand D hfinite 0).sameScaleValueBound ^ (2 * p)
  let K1 := (AEActualBandData.dyadicBand D hfinite 1).sameScaleValueBound ^ (2 * p)
  have hK0 : 0 ≤ K0 := by
    dsimp only [K0]
    exact pow_nonneg (AEActualBandData.dyadicBand D hfinite 0).sameScaleValueBound_nonneg _
  have hK1 : 0 ≤ K1 := by
    dsimp only [K1]
    exact pow_nonneg (AEActualBandData.dyadicBand D hfinite 1).sameScaleValueBound_nonneg _
  refine ⟨K0 + K1 + Cs, by positivity, fun n x => ?_⟩
  rcases n with _ | _ | j
  · have h := integral_originalEvenMoment_le_sameScaleValueBound_pow D hfinite 0 p x
    exact ⟨h.1, h.2.trans (by dsimp only [K0, K1, hfinite]; linarith)⟩
  · have h := integral_originalEvenMoment_le_sameScaleValueBound_pow D hfinite 1 p x
    exact ⟨h.1, h.2.trans (by dsimp only [K0, K1, hfinite]; linarith)⟩
  · have h := hbound x j
    exact ⟨h.1, h.2.trans (by dsimp only [K0, K1, hfinite]; linarith)⟩

end
end SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments
