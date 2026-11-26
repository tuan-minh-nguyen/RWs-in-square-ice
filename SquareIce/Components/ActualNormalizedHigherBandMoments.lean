import SquareIce.Components.ActualNormalizedSourceEnergy

/-!
# Actual higher even moments of normalized physical-component bands

Conditional Khintchine is applied after adding all marked terms belonging to
one physical component.  On the supplied E3 input this transports to every
positive native dyadic band.  The E5 count tail supplies all source-energy
moments, so the resulting even moments are uniform in the shell and the root.
The two exceptional native levels are treated separately by their value
envelopes.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open ActualNormalizedSourceEnergy
open CompatibleO1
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
  have hmeas : AEStronglyMeasurable
      (fun ω => (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p) D.π :=
    ((measurable_sourceDyadicEnergy x j).pow_const p).aestronglyMeasurable
  cases j with
  | zero =>
      apply Integrable.of_bound hmeas ((36 : ℝ) ^ p)
      filter_upwards [] with ω
      rw [Real.norm_eq_abs, abs_of_nonneg
        (pow_nonneg (sourceDyadicEnergy_nonneg _ _ _) _)]
      exact pow_le_pow_left₀ (sourceDyadicEnergy_nonneg _ _ _)
        (sourceDyadicEnergy_zero_le_thirtySix _ _) p
  | succ j =>
      have ht : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
      let A := actualComponentCountData D E hcross
      let T : NatExponentialTail Environment D.π := {
        N := fun ω => sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1))
        measurable_N := measurable_sourceSameScaleCount x _
        C := ComponentCountData.uniformTailPrefactor A
        c := ComponentCountData.countRate A
        C_pos := ComponentCountData.uniformTailPrefactor_pos A
        c_pos := ComponentCountData.countRate_pos A
        tail := by
          intro m
          exact measure_sourceSameScaleCount_ge_le_exp D E hcross x ht m }
      have hNi : Integrable (fun ω =>
          (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p) D.π :=
        T.integrable_moment p
      have hg : Integrable (fun ω => (4 : ℝ) ^ p *
          (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p) D.π :=
        hNi.const_mul _
      apply Integrable.mono' hg hmeas
      filter_upwards [] with ω
      rw [Real.norm_eq_abs, abs_of_nonneg
        (pow_nonneg (sourceDyadicEnergy_nonneg _ _ _) _)]
      have hpow := pow_le_pow_left₀ (sourceDyadicEnergy_nonneg _ _ _)
        (sourceDyadicEnergy_succ_le_four_mul_sourceSameScaleCount
          (normalizedHeight ω) x j) p
      simpa only [mul_pow] using hpow

/-- E3 transports grouped Khintchine to the literal original normalized band.
Native level `j+2` is source shell `j+1`; no spectral variance identity is
used. -/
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
  classical
  let n := j + 2
  let B := AEActualBandData.dyadicBand D hfinite n
  let s := commonDyadicCylinder D hfinite n n x x
  let C := (s.card : ℝ) * (2 * |dyadicScale n|)
  let K := C ^ (2 * p)
  let F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ := fun {ω} h =>
    fun ε => conditionalNormalizedBand (dyadicScale n) s h x ε ^ (2 * p)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hbound : ∀ {ω : Environment} (h : GoodSeeds s ω) ε, |F h ε| ≤ K := by
    intro ω h ε
    dsimp only [F, K]
    rw [abs_of_nonneg (Even.pow_nonneg ⟨p, by omega⟩ _)]
    simpa only [BandMoments.abs_pow_two_mul, C] using pow_le_pow_left₀ (abs_nonneg _)
      (E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le
        (dyadicScale n) s h x ε) (2 * p)
  have hleft (ω : Environment) (hgood : GoodSeeds s ω) :
      (if h : GoodSeeds s ω then F h (actualComponentSigns h) else 0) =
        (AEActualBandData.normalizedValue B x ω) ^ (2 * p) := by
    rw [dif_pos hgood]
    dsimp only [F, B, s]
    rw [conditionalNormalizedBand_actual_eq_normalizedValue_left
      D hfinite n n x x hgood]
  have hleft_ae : (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) =ᵐ[D.π]
      fun ω => (AEActualBandData.normalizedValue B x ω) ^ (2 * p) := by
    filter_upwards [ae_goodSeeds D hfinite s] with ω hgood
    exact hleft ω hgood
  have hprod : Integrable (fun ω =>
      (AEActualBandData.normalizedValue B x ω) ^ (2 * p)) D.π := by
    apply Integrable.of_bound
      ((AEActualBandData.measurable_normalizedValue B x).pow_const
        (2 * p)).aestronglyMeasurable (B.sameScaleValueBound ^ (2 * p))
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg ⟨p, by omega⟩ _)]
    simpa only [BandMoments.abs_pow_two_mul] using pow_le_pow_left₀ (abs_nonneg _)
      (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound B x ω) (2 * p)
  have hint : Integrable (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) D.π := hprod.congr hleft_ae.symm
  have hfair := S.fair_sign_observable s F K hbound Set.univ
    MeasurableSet.univ (by simpa only [Measure.restrict_univ] using hint)
  rw [Measure.restrict_univ] at hfair
  have hsource := ae_physicalSameScaleMoment_add_two_eq_sourceDyadicEnergy_succ
    D hfinite j x
  have hright_le (ω : Environment) :
      (if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
        F h ε) else 0) ≤
      (ComponentSigns.oddDF p : ℝ) *
        (physicalSameScaleMoment D hfinite n x x ω) ^ p := by
    by_cases hgood : GoodSeeds s ω
    · rw [dif_pos hgood, physicalSameScaleMoment_of_good D hfinite n x x hgood]
      exact expect_conditionalNormalizedBand_pow_two_mul_le
        (dyadicScale n) s hgood x p
    · rw [dif_neg hgood]
      unfold physicalSameScaleMoment
      dsimp only [s] at hgood ⊢
      rw [dif_neg hgood]
      positivity
  have hright_nonneg (ω : Environment) : 0 ≤
      (if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
        F h ε) else 0) := by
    by_cases hgood : GoodSeeds s ω
    · rw [dif_pos hgood]
      exact Finset.expect_nonneg (fun ε _ => Even.pow_nonneg ⟨p, by omega⟩ _)
    · rw [dif_neg hgood]
  have hright_int : Integrable (fun ω => (ComponentSigns.oddDF p : ℝ) *
      (physicalSameScaleMoment D hfinite n x x ω) ^ p) D.π := by
    apply Integrable.congr
      ((integrable_sourceDyadicEnergy_pow D E hcross x (j + 1) p).const_mul
        (ComponentSigns.oddDF p : ℝ))
    filter_upwards [hsource] with ω hω
    change (ComponentSigns.oddDF p : ℝ) *
      (sourceDyadicEnergy (normalizedHeight ω) x (j + 1)) ^ p = _
    dsimp only [n]
    rw [hω]
  have hmoment : (∫ ω, (AEActualBandData.normalizedValue B x ω) ^ (2 * p) ∂D.π) =
      ∫ ω, (if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
        F h ε) else 0) ∂D.π := by
    calc
      _ = ∫ ω, (if h : GoodSeeds s ω then
          F h (actualComponentSigns h) else 0) ∂D.π := integral_congr_ae hleft_ae.symm
      _ = _ := hfair
  have hzero : 0 ≤ ∫ ω, (AEActualBandData.normalizedValue B x ω) ^ (2 * p) ∂D.π :=
    integral_nonneg (fun ω => Even.pow_nonneg ⟨p, by omega⟩ _)
  refine ⟨hzero, ?_⟩
  rw [hmoment]
  calc
    _ ≤ ∫ ω, (ComponentSigns.oddDF p : ℝ) *
        (physicalSameScaleMoment D hfinite n x x ω) ^ p ∂D.π :=
      integral_mono_of_nonneg (ae_of_all _ hright_nonneg) hright_int
        (ae_of_all _ hright_le)
    _ = (ComponentSigns.oddDF p : ℝ) *
        ∫ ω, (physicalSameScaleMoment D hfinite n x x ω) ^ p ∂D.π :=
      integral_const_mul _ _
    _ = (ComponentSigns.oddDF p : ℝ) *
        ∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x (j + 1)) ^ p ∂D.π := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hsource] with ω hω
      rw [hω]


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
