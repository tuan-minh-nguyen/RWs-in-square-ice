import SquareIce.Components.CoherentE3Consumer
import SquareIce.Components.O3QuantitativeBandMoments
import SquareIce.Components.CumulativeChangingCellAddedSignResampling
import SquareIce.Components.CumulativeChangingCellQuadraticShearMoment
import SquareIce.Components.O3ProtectedCutoffComparison

/-! Development batch: repair the O1/O3 sign-law dependency.
The legacy E3 quantifier is not assumed. Every conditional coefficient
below is explicitly coherent under transport of the physical-component
partition. The mixed cancellation is restricted to events fixed by
the selected field. No verification is claimed before elaboration.
-/

open scoped BigOperators ENNReal NNReal ProbabilityTheory InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Classical Set
open SquareIce Components InfiniteVolume
open SquareIce.TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentE3
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CompatibleO1.E3Integrity
open SquareIce.ComponentBandBridge.O3QuantitativeBandMoments
open SquareIce.ComponentBandBridge.CumulativeChangingCellAddedSignResampling
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellQuadraticShearMoment
open SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.CumulativeFixedPhaseCeliso
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.RawCumulativePhysicalComparison
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.NativeAbsoluteBandKhintchineRate
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CellGrid SquareIce.FiniteCell
open FiniteCell.Grid FiniteCell.Response

namespace SquareIce.ComponentBandBridge.O1O3CoherentBatch
noncomputable section

/-- An arbitrary-radius active component is determined by the selected field. -/
theorem radiusActiveBetween_iff_of_selectedField_eq
    {ω η : Environment} (hgeom : selectedField ω = selectedField η)
    {s : Finset OddFaceIndex} (hω : GoodSeeds s ω) (hη : GoodSeeds s η)
    (R L : ℝ) (i : s) (x : Lattice) :
    RadiusActiveBetween R L i.1 x ω ↔ RadiusActiveBetween R L i.1 x η := by
  constructor
  · rintro ⟨hC, hp, hl, hu⟩
    refine ⟨hη i.1 i.2, ?_, ?_, ?_⟩
    · rw [← componentPotential_eq_of_selectedField_eq hgeom i.1.1
        (hω i.1 i.2) (hη i.1 i.2)]
      exact hp
    · rw [← dualRadius_eq_of_selectedField_eq hgeom i.1.1
        (hω i.1 i.2) (hη i.1 i.2)]
      exact hl
    · rw [← dualRadius_eq_of_selectedField_eq hgeom i.1.1
        (hω i.1 i.2) (hη i.1 i.2)]
      exact hu
  · rintro ⟨hC, hp, hl, hu⟩
    refine ⟨hω i.1 i.2, ?_, ?_, ?_⟩
    · rw [componentPotential_eq_of_selectedField_eq hgeom i.1.1
        (hω i.1 i.2) (hη i.1 i.2)]
      exact hp
    · rw [dualRadius_eq_of_selectedField_eq hgeom i.1.1
        (hω i.1 i.2) (hη i.1 i.2)]
      exact hl
    · rw [dualRadius_eq_of_selectedField_eq hgeom i.1.1
        (hω i.1 i.2) (hη i.1 i.2)]
      exact hu

/-- The literal trimmed interval observable is in the repaired E3 class. -/
theorem selectedFieldCoherent_conditionalNormalizedBandBetween
    (R L : ℝ) (s : Finset OddFaceIndex) (x : Lattice) :
    SelectedFieldCoherent (fun {ω} (h : GoodSeeds s ω) =>
      conditionalNormalizedBandBetween R L s h x) := by
  intro ω η hω hη hgeom ε
  unfold conditionalNormalizedBandBetween markedTermBetween
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases ha : RadiusActiveBetween R L i.1 x ω
  · have ha' := (radiusActiveBetween_iff_of_selectedField_eq hgeom hω hη R L i x).mp ha
    simp only [ha, ha', if_true]
    rw [unsignedNormalizedSummand_eq_of_selectedField_eq hgeom hω hη i x,
      transportSigns_componentIndex hgeom hω hη ε i]
  · have ha' := (radiusActiveBetween_iff_of_selectedField_eq hgeom hω hη R L i x).not.mp ha
    simp [ha, ha']

theorem integral_normalizedBandBetween_le_of_source_bound_coherent
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {R L : ℝ} (hR : 1 ≤ R) {p : ℕ} (hp : 1 ≤ p) (x : Lattice)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) y j) ^ p ∂D.π) ≤ Cs) :
    0 ≤ (∫ ω, (normalizedBandBetween R L
        (intervalCylinder D hfinite R L x) x ω) ^ (2 * p) ∂D.π) ∧
    (∫ ω, (normalizedBandBetween R L
        (intervalCylinder D hfinite R L x) x ω) ^ (2 * p) ∂D.π) ≤
      (ComponentSigns.oddDF p : ℝ) * Cs * (BandMoments.bandJ R L : ℝ) ^ p := by
  classical
  let A := BandMoments.bandIndices R L
  let s := intervalCylinder D hfinite R L x
  let C := (ComponentSigns.oddDF p : ℝ) * (A.card : ℝ) ^ (p - 1)
  let G : Environment → ℝ := fun ω ↦ C *
    ∑ j ∈ A, (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p
  let F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ := fun {ω} h ↦
    fun ε ↦ conditionalNormalizedBandBetween R L s h x ε ^ (2 * p)
  let K := (2 * (s.card : ℝ)) ^ (2 * p)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hbound : ∀ {ω : Environment} (h : GoodSeeds s ω) ε, |F h ε| ≤ K := by
    intro ω h ε
    dsimp only [F, K]
    rw [abs_of_nonneg (Even.pow_nonneg ⟨p, by omega⟩ _)]
    simpa only [BandMoments.abs_pow_two_mul] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_conditionalNormalizedBandBetween_le R L s h x ε)
        (2 * p)
  have hprod : Integrable (fun ω ↦
      (normalizedBandBetween R L s x ω) ^ (2 * p)) D.π :=
    integrable_normalizedBandBetween_pow_two_mul D R L s x p
  have hleft (ω : Environment) (hgood : GoodSeeds s ω) :
      (if h : GoodSeeds s ω then F h (actualComponentSigns h) else 0) =
        (normalizedBandBetween R L s x ω) ^ (2 * p) := by
    rw [dif_pos hgood]
    dsimp only [F]
    rw [conditionalNormalizedBandBetween_actualComponentSigns]
  have hleft_ae : (fun ω ↦ if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) =ᵐ[D.π]
      fun ω ↦ (normalizedBandBetween R L s x ω) ^ (2 * p) := by
    filter_upwards [ae_goodSeeds_intervalCylinder D hfinite R L x] with ω hgood
    exact hleft ω hgood
  have hint : Integrable (fun ω ↦ if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) D.π := hprod.congr hleft_ae.symm
  have hcoh : SelectedFieldCoherent F := by
    intro ω η hω hη hgeom ε
    exact congrArg (fun u : ℝ => u ^ (2 * p))
      (selectedFieldCoherent_conditionalNormalizedBandBetween R L s x hω hη hgeom ε)
  let F' : SelectedSignObservable s K := ⟨F, hbound, hcoh⟩
  have hfair := S.fair_sign_observable s K F' Set.univ
    MeasurableSet.univ (by simpa only [Measure.restrict_univ, F'] using hint)
  dsimp only [F'] at hfair
  rw [Measure.restrict_univ] at hfair
  have hmoment : (∫ ω, (normalizedBandBetween R L s x ω) ^ (2 * p) ∂D.π) =
      ∫ ω, (if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool, F h ε) else 0) ∂D.π := by
    calc
      _ = ∫ ω, (if h : GoodSeeds s ω then
          F h (actualComponentSigns h) else 0) ∂D.π := integral_congr_ae hleft_ae.symm
      _ = _ := hfair
  have hG_nonneg (ω : Environment) : 0 ≤ G ω := by
    dsimp only [G, C]
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro j _hj
    exact pow_nonneg (sourceDyadicEnergy_nonneg _ _ _) _
  have hG_int : Integrable G D.π := by
    have hs : Integrable (fun ω ↦ ∑ j ∈ A,
        (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p) D.π := by
      apply integrable_finsetSum
      intro j _hj
      exact integrable_sourceDyadicEnergy_pow D E hcross x j p
    exact hs.const_mul C
  have hleft_nonneg (ω : Environment) : 0 ≤
      (if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool, F h ε) else 0) := by
    by_cases hgood : GoodSeeds s ω
    · rw [dif_pos hgood]
      exact Finset.expect_nonneg (fun ε _ ↦ Even.pow_nonneg ⟨p, by omega⟩ _)
    · rw [dif_neg hgood]
  have hright (ω : Environment) :
      (if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool, F h ε) else 0) ≤ G ω := by
    by_cases hgood : GoodSeeds s ω
    · rw [dif_pos hgood]
      have hk := expect_conditionalNormalizedBandBetween_pow_two_mul_le
        (R := R) (L := L) hR s hgood x p
      have he := intervalComponentEnergy_pow_le_source D hfinite R L x hgood hp
      have hm := mul_le_mul_of_nonneg_left he
        (by positivity : (0 : ℝ) ≤ (ComponentSigns.oddDF p : ℝ))
      exact hk.trans (by simpa only [G, C, F, mul_assoc] using hm)
    · rw [dif_neg hgood]
      exact hG_nonneg ω
  have hsumint : (∫ ω, ∑ j ∈ A,
      (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p ∂D.π) =
      ∑ j ∈ A, ∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p ∂D.π := by
    apply integral_finsetSum
    intro j _hj
    exact integrable_sourceDyadicEnergy_pow D E hcross x j p
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨integral_nonneg (fun ω ↦ Even.pow_nonneg ⟨p, by omega⟩ _), ?_⟩
  rw [hmoment]
  calc
    _ ≤ ∫ ω, G ω ∂D.π :=
      integral_mono_of_nonneg (ae_of_all _ hleft_nonneg) hG_int (ae_of_all _ hright)
    _ = C * ∑ j ∈ A, ∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p ∂D.π := by
      dsimp only [G]
      rw [integral_const_mul, hsumint]
    _ ≤ C * ∑ _j ∈ A, Cs := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact Finset.sum_le_sum (fun j _hj ↦ hsource x j)
    _ = (ComponentSigns.oddDF p : ℝ) * Cs * (A.card : ℝ) ^ p := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      dsimp only [C]
      have hpow : (A.card : ℝ) ^ p = (A.card : ℝ) ^ (p - 1) * A.card := by
        calc
          _ = (A.card : ℝ) ^ ((p - 1) + 1) := by congr 1; omega
          _ = _ := pow_succ _ _
      rw [hpow]
      ring
    _ ≤ (ComponentSigns.oddDF p : ℝ) * Cs * (BandMoments.bandJ R L : ℝ) ^ p := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity) _ p
      exact_mod_cast BandMoments.card_bandIndices_le_bandJ (R := R) (L := L) hR


theorem exists_normalizedBandBetween_factorial_bound_coherent
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (p : ℕ), 1 ≤ p →
      ∀ R L : ℝ, 1 ≤ R → ∀ x : Lattice,
      (∫ ω, |normalizedBandBetween R L
        (intervalCylinder D (actualOddFiniteField D E hradius) R L x) x ω| ^
          (2 * p) ∂D.π) ≤
        A * (B * (BandMoments.bandJ R L : ℝ)) ^ p *
          ((2 * p).factorial : ℝ) := by
  obtain ⟨A,B,hA,hB,hsource⟩ := exists_sourceDyadicEnergy_factorial_bound D E hcross
  refine ⟨A,B,hA,hB,?_⟩
  intro p hp R L hR x
  have hB0 : 0 ≤ B := by linarith
  have hC : 0 ≤ A * B ^ p * (p.factorial : ℝ) := by positivity
  have h := (integral_normalizedBandBetween_le_of_source_bound_coherent
    D E hcross S (actualOddFiniteField D E hradius) (L := L) hR hp x
    (A * B ^ p * (p.factorial : ℝ)) hC (hsource p)).2
  simp only [BandMoments.abs_pow_two_mul]
  have hf := ComponentSigns.factorial_two_mul_cast p (by omega)
  have hfactor : (p.factorial : ℝ) * (ComponentSigns.oddDF p : ℝ) ≤
      ((2 * p).factorial : ℝ) := by
    have htwo : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    calc
      _ = 1 * ((p.factorial : ℝ) * (ComponentSigns.oddDF p : ℝ)) := by ring
      _ ≤ 2 ^ p * ((p.factorial : ℝ) * (ComponentSigns.oddDF p : ℝ)) :=
        mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = _ := by rw [hf]; ring
  calc
    _ ≤ (ComponentSigns.oddDF p : ℝ) *
        (A * B ^ p * (p.factorial : ℝ)) * (BandMoments.bandJ R L : ℝ) ^ p := h
    _ = (A * (B * (BandMoments.bandJ R L : ℝ)) ^ p) *
        ((p.factorial : ℝ) * (ComponentSigns.oddDF p : ℝ)) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfactor (by positivity)


/-- The same uniform factorial dependence for the complete cumulative height,
including its deterministic level-zero contribution. -/
theorem exists_cumulativeOriginalNormalizedValue_factorial_bound_coherent
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (p : ℕ), 1 ≤ p →
      ∀ (N : ℕ) (x : Lattice),
      (∫ ω, cumulativeOriginalNormalizedValue D
        (actualOddFiniteField D E hradius) N x ω ^ (2 * p) ∂D.π) ≤
        A * (B * (N + 1 : ℝ)) ^ p * ((2 * p).factorial : ℝ) := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨A,B,hA,hB,hband⟩ :=
    exists_normalizedBandBetween_factorial_bound_coherent D E hradius hcross S
  refine ⟨A+1,8*B,by linarith,by linarith,?_⟩
  intro p hp N x
  let Y : Environment → ℝ := fun ω => normalizedBandBetween 1 ((2 : ℝ) ^ N)
    (intervalCylinder D hfinite 1 ((2 : ℝ) ^ N) x) x ω
  let Z : Environment → ℝ := fun ω => AEActualBandData.normalizedValue
    (AEActualBandData.dyadicBand D hfinite 0) x ω
  let F : ℝ := ((2*p).factorial : ℝ)
  let T : ℝ := 2 * B * (N+1 : ℝ)
  have hF : 1 ≤ F := by
    dsimp only [F]
    exact_mod_cast Nat.factorial_pos (2*p)
  have hN : (1 : ℝ) ≤ N+1 := by
    linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
  have hT : 1 ≤ T := by
    dsimp only [T]
    nlinarith [mul_nonneg (show 0 ≤ B-1 by linarith)
      (show 0 ≤ (N+1 : ℝ)-1 by linarith)]
  have hY : Integrable (fun ω => Y ω ^ (2*p)) D.π :=
    integrable_normalizedBandBetween_pow_two_mul D 1 ((2 : ℝ)^N)
      (intervalCylinder D hfinite 1 ((2 : ℝ)^N) x) x p
  have hZ : Integrable (fun ω => Z ω ^ (2*p)) D.π :=
    integrable_originalNormalizedValue_pow D hfinite 0 (2*p) x
  have hYb : (∫ ω, Y ω ^ (2*p) ∂D.π) ≤ A * T ^ p * F := by
    have h := hband p hp 1 ((2 : ℝ)^N) (by norm_num) x
    simp only [BandMoments.abs_pow_two_mul, bandJ_one_pow] at h
    have hb : B * (N+2 : ℝ) ≤ T := by
      dsimp only [T]
      nlinarith [mul_nonneg (show 0 ≤ B by linarith)
        (show 0 ≤ (N : ℝ) by positivity)]
    calc
      _ ≤ A * (B * (N+2 : ℝ)) ^ p * F := by
        simpa only [Y,F,hfinite,Nat.cast_add,Nat.cast_ofNat] using h
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb p) hA.le)
        (by linarith)
  have hZb : (∫ ω, Z ω ^ (2*p) ∂D.π) ≤ 1 := by
    have hpoint (ω : Environment) : Z ω ^ (2*p) ≤ 1 := by
      have ha := AEActualBandData.abs_normalizedValue_le_sameScaleValueBound
        (AEActualBandData.dyadicBand D hfinite 0) x ω
      rw [dyadicBand_sameScaleValueBound_zero] at ha
      have hh := pow_le_pow_left₀ (abs_nonneg (Z ω)) ha (2*p)
      rw [BandMoments.abs_pow_two_mul, one_pow] at hh
      exact hh
    calc
      _ ≤ ∫ _ : Environment, (1 : ℝ) ∂D.π :=
        integral_mono hZ (integrable_const 1) hpoint
      _ = 1 := by simp
  have hpoint (ω : Environment) :
      (Y ω + Z ω) ^ (2*p) ≤ (4:ℝ)^p * (Y ω ^ (2*p) + Z ω ^ (2*p)) := by
    have h := (pow_le_pow_left₀ (abs_nonneg (Y ω + Z ω))
      (abs_add_le (Y ω) (Z ω)) (2*p)).trans
        (add_pow_le (abs_nonneg (Y ω)) (abs_nonneg (Z ω)) (2*p))
    simp only [BandMoments.abs_pow_two_mul] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right
    · calc
        (2:ℝ)^(2*p-1) ≤ (2:ℝ)^(2*p) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        _ = (4:ℝ)^p := by rw [pow_mul]; norm_num
    · exact add_nonneg (Even.pow_nonneg ⟨p, by omega⟩ _)
        (Even.pow_nonneg ⟨p, by omega⟩ _)
  have hmeas : Measurable (fun ω => (Y ω + Z ω) ^ (2*p)) := by
    exact ((measurable_normalizedBandBetween 1 ((2:ℝ)^N)
      (intervalCylinder D hfinite 1 ((2:ℝ)^N) x) x).add
      (AEActualBandData.measurable_normalizedValue
        (AEActualBandData.dyadicBand D hfinite 0) x)).pow_const _
  have hsum : Integrable (fun ω => (Y ω + Z ω) ^ (2*p)) D.π := by
    apply ((hY.add hZ).const_mul ((4:ℝ)^p)).mono' hmeas.aestronglyMeasurable
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_pow, BandMoments.abs_pow_two_mul]
    exact hpoint ω
  have h1 : 1 ≤ T ^ p * F :=
    calc
      1 ≤ T ^ p := one_le_pow₀ hT
      _ ≤ T ^ p * F := le_mul_of_one_le_right (by positivity) hF
  calc
    _ = ∫ ω, (Y ω + Z ω) ^ (2*p) ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => congrArg (fun t : ℝ => t ^ (2*p))
        (cumulativeOriginalNormalizedValue_eq_interval_add_zero D hfinite N x ω))
    _ ≤ ∫ ω, (4:ℝ)^p * (Y ω ^ (2*p) + Z ω ^ (2*p)) ∂D.π :=
      integral_mono hsum ((hY.add hZ).const_mul _) hpoint
    _ = (4:ℝ)^p * ((∫ ω, Y ω ^ (2*p) ∂D.π) + (∫ ω, Z ω ^ (2*p) ∂D.π)) := by
      rw [integral_const_mul, integral_add hY hZ]
    _ ≤ (4:ℝ)^p * (A * T ^ p * F + T ^ p * F) :=
      mul_le_mul_of_nonneg_left (add_le_add hYb (hZb.trans h1)) (by positivity)
    _ = _ := by
      dsimp only [T,F]
      have hpow : (4 : ℝ) ^ p * (2 * B * (N + 1 : ℝ)) ^ p =
          (8 * B * (N + 1 : ℝ)) ^ p := by
        rw [show (8 : ℝ) = 4 * 2 by norm_num]
        simp only [mul_pow]
        ring
      calc
        _ = (A + 1) * ((4 : ℝ) ^ p * (2 * B * (N + 1 : ℝ)) ^ p) *
            ((2 * p).factorial : ℝ) := by ring
        _ = _ := by rw [hpow]

theorem integral_protective_originalMixed_mul_cumulativeInterval_eq_zero_coherent
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2)
    (A : Set Environment) (hA : MeasurableSet A)
    (hAgeom : ∀ {ω η : Environment}, selectedField ω = selectedField η →
      (ω ∈ A ↔ η ∈ A)) :
    ∫ ω, A.indicator (fun ω =>
      -2 * inner ℝ P (CelisoDuality.cellCoarse U
        (cellFaceData U θ x (fun y => cumulativeOriginalNormalizedValue D hfinite M y ω))
        ν hν Q) *
      (∑ n ∈ Finset.Ico (M + 1) (N + 1),
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
          (cellAnchor U θ x) ω)) ω ∂D.π = 0 := by
  classical
  let s := changingCellSignCylinder D hfinite N U θ x
  let Cresp := ((ν + ν⁻¹) * (2 + 8 * (2 * (s.card : ℝ)) ^ 2) *
    (‖P‖ ^ 2 + ‖Q‖ ^ 2)) / 2
  let C := 2 * Cresp * (2 * (s.card : ℝ))
  let F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ := fun {ω} h =>
    fun ε => if ω ∈ A then
      -2 * inner ℝ P (CelisoDuality.cellCoarse U
        (conditionalLowerCellData ((2 : ℝ) ^ M) s h U θ x ε) ν hν Q) *
        conditionalNormalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) s h
          (cellAnchor U θ x) ε
    else 0
  have hCresp : 0 ≤ Cresp := by
    dsimp only [Cresp]
    positivity
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hbound : ∀ {ω : Environment} (h : GoodSeeds s ω) ε, |F h ε| ≤ C := by
    intro ω h ε
    by_cases hω : ω ∈ A
    · simp only [F, hω, if_true]
      have hδ : ∀ f, |conditionalLowerCellData ((2 : ℝ) ^ M) s h U θ x ε f| ≤
          2 * (s.card : ℝ) := by
        intro f
        exact abs_conditionalNormalizedBandBetween_le 0 ((2 : ℝ) ^ M) s h _ ε
      have hresp := cellCoarse_abs_inner_le_variational_height_bound U
        (conditionalLowerCellData ((2 : ℝ) ^ M) s h U θ x ε) hδ ν hν P Q
      have hupper := abs_conditionalNormalizedBandBetween_le
        ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) s h (cellAnchor U θ x) ε
      change |-2 * inner ℝ P (CelisoDuality.cellCoarse U _ ν hν Q) * _| ≤ C
      calc
        |-2 * inner ℝ P (CelisoDuality.cellCoarse U
            (conditionalLowerCellData ((2 : ℝ) ^ M) s h U θ x ε) ν hν Q) *
            conditionalNormalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) s h
              (cellAnchor U θ x) ε| =
            2 * |inner ℝ P (CelisoDuality.cellCoarse U
              (conditionalLowerCellData ((2 : ℝ) ^ M) s h U θ x ε) ν hν Q)| *
              |conditionalNormalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) s h
                (cellAnchor U θ x) ε| := by simp [abs_mul, mul_assoc]
        _ ≤ 2 * Cresp * (2 * (s.card : ℝ)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hresp (by norm_num)) hupper
            (abs_nonneg _) (by positivity)
        _ = C := by rfl
    · simp [F, hω, hC]
  have hzero : ∀ ω : Environment,
      (if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool, F h ε) else 0) = 0 := by
    intro ω
    by_cases h : GoodSeeds s ω
    · rw [dif_pos h]
      have hz := expect_protective_lowerMixed_mul_upper_eq_zero
        ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) s h U θ x (cellAnchor U θ x)
        ν hν P Q (ω ∈ A)
      by_cases hω : ω ∈ A
      · simp only [hω, if_true] at hz
        simp only [F, hω, if_true]
        exact hz
      · simp [F, hω]
    · rw [dif_neg h]
  have hleft_ae : (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) =ᵐ[D.π]
      A.indicator (fun ω =>
        -2 * inner ℝ P (CelisoDuality.cellCoarse U
          (cellFaceData U θ x (fun y => cumulativeOriginalNormalizedValue D hfinite M y ω))
          ν hν Q) *
        (∑ n ∈ Finset.Ico (M + 1) (N + 1),
          AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
            (cellAnchor U θ x) ω)) := by
    filter_upwards [ae_goodSeeds D hfinite s] with ω hgood
    rw [dif_pos hgood]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      simp only [F, hω, if_true]
      rw [conditionalLowerCellData_actualComponentSigns D hfinite hMN U θ x hgood,
        conditionalUpperInterval_actualComponentSigns D hfinite hMN U θ x hgood]
    · rw [Set.indicator_of_notMem hω]
      simp [F, hω]
  have hadd_meas : Measurable (fun ω => ∑ n ∈ Finset.Ico (M + 1) (N + 1),
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
        (cellAnchor U θ x) ω) := by
    apply Finset.measurable_sum
    intro n _hn
    exact AEActualBandData.measurable_normalizedValue
      (AEActualBandData.dyadicBand D hfinite n) _
  have hadd_bound : ∀ᵐ ω ∂D.π,
      ‖∑ n ∈ Finset.Ico (M + 1) (N + 1),
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
          (cellAnchor U θ x) ω‖ ≤
        ∑ n ∈ Finset.Ico (M + 1) (N + 1),
          (AEActualBandData.dyadicBand D hfinite n).sameScaleValueBound := by
    filter_upwards [] with ω
    rw [Real.norm_eq_abs]
    calc
      |∑ n ∈ Finset.Ico (M + 1) (N + 1),
          AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
            (cellAnchor U θ x) ω| ≤
          ∑ n ∈ Finset.Ico (M + 1) (N + 1),
            |AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
              (cellAnchor U θ x) ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n _hn
        exact AEActualBandData.abs_normalizedValue_le_sameScaleValueBound
          (AEActualBandData.dyadicBand D hfinite n) _ ω
  have hprod : Integrable (A.indicator (fun ω =>
      -2 * inner ℝ P (CelisoDuality.cellCoarse U
        (cellFaceData U θ x (fun y => cumulativeOriginalNormalizedValue D hfinite M y ω))
        ν hν Q) *
      (∑ n ∈ Finset.Ico (M + 1) (N + 1),
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
          (cellAnchor U θ x) ω))) D.π := by
    have hold := (integrable_cumulativeOriginal_cellCoarse_inner
      D hfinite M U θ x ν hν P Q).const_mul (-2)
    have hmul := hold.mul_bdd hadd_meas.aestronglyMeasurable hadd_bound
    exact hmul.indicator hA
  have hint : Integrable (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) (D.π.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact hprod.congr hleft_ae.symm
  have hcoh : SelectedFieldCoherent F := by
    intro ω η hω hη hgeom ε
    have hdata : conditionalLowerCellData ((2 : ℝ) ^ M) s hω U θ x ε =
        conditionalLowerCellData ((2 : ℝ) ^ M) s hη U θ x
          (transportSigns (physicalComponents_eq_of_selectedField_eq hgeom hω hη) ε) := by
      funext f
      unfold conditionalLowerCellData cellFaceData
      exact selectedFieldCoherent_conditionalNormalizedBandBetween 0 ((2 : ℝ) ^ M) s _
        hω hη hgeom ε
    have hu := selectedFieldCoherent_conditionalNormalizedBandBetween
      ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) s (cellAnchor U θ x) hω hη hgeom ε
    dsimp only [F]
    by_cases ha : ω ∈ A
    · have ha' := (hAgeom hgeom).mp ha
      simp only [ha, ha', if_true, hdata, hu]
    · have ha' := (hAgeom hgeom).not.mp ha
      simp only [ha, ha', if_false]
  let F' : SelectedSignObservable s C := ⟨F, hbound, hcoh⟩
  have hfair := S.fair_sign_observable s C F' Set.univ MeasurableSet.univ
    (by simpa only [F'] using hint)
  dsimp only [F'] at hfair
  rw [Measure.restrict_univ] at hfair
  simp_rw [hzero] at hfair
  simp only [integral_zero] at hfair
  calc
    _ = ∫ ω, (if h : GoodSeeds s ω then F h (actualComponentSigns h) else 0) ∂D.π :=
      integral_congr_ae hleft_ae.symm
    _ = 0 := hfair



/-- Finiteness of the component is fixed by the selected field. -/
theorem finiteComponentAt_iff_of_selectedField_eq
    {ω η : Environment} (hgeom : selectedField ω = selectedField η)
    (v : Lattice) : FiniteComponentAt v ω ↔ FiniteComponentAt v η := by
  unfold FiniteComponentAt
  rw [complementComponent_eq_of_selectedField_eq hgeom v]

/-- The native zero-extended primitive is fixed by the selected field. -/
theorem componentPotentialOrZero_eq_of_selectedField_eq
    {ω η : Environment} (hgeom : selectedField ω = selectedField η)
    (v x : Lattice) :
    componentPotentialOrZero (normalizedHeight ω) v x =
      componentPotentialOrZero (normalizedHeight η) v x := by
  by_cases hf : FiniteComponentAt v ω
  · have hg := (finiteComponentAt_iff_of_selectedField_eq hgeom v).mp hf
    rw [componentPotentialOrZero_of_finite hf, componentPotentialOrZero_of_finite hg]
    exact componentPotential_eq_of_selectedField_eq hgeom v hf hg x
  · have hg := (finiteComponentAt_iff_of_selectedField_eq hgeom v).not.mp hf
    rw [componentPotentialOrZero_of_infinite hf, componentPotentialOrZero_of_infinite hg]

/-- Activity of every seed is fixed by the selected field. -/
theorem isActiveAt_iff_of_selectedField_eq
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {ω η : Environment} (hgeom : selectedField ω = selectedField η)
    (i : ι) (x : Lattice) :
    B.IsActiveAt i x ω ↔ B.IsActiveAt i x η := by
  constructor
  · rintro ⟨hf, hp, hl, hu⟩
    have hg := (finiteComponentAt_iff_of_selectedField_eq hgeom (B.seed i)).mp hf
    refine ⟨hg, ?_, ?_, ?_⟩
    · rw [← componentPotential_eq_of_selectedField_eq hgeom (B.seed i) hf hg]
      exact hp
    · rw [← dualRadius_eq_of_selectedField_eq hgeom (B.seed i) hf hg]
      exact hl
    · rw [← dualRadius_eq_of_selectedField_eq hgeom (B.seed i) hf hg]
      exact hu
  · rintro ⟨hg, hp, hl, hu⟩
    have hf := (finiteComponentAt_iff_of_selectedField_eq hgeom (B.seed i)).mpr hg
    refine ⟨hf, ?_, ?_, ?_⟩
    · rw [componentPotential_eq_of_selectedField_eq hgeom (B.seed i) hf hg]
      exact hp
    · rw [dualRadius_eq_of_selectedField_eq hgeom (B.seed i) hf hg]
      exact hl
    · rw [dualRadius_eq_of_selectedField_eq hgeom (B.seed i) hf hg]
      exact hu

/-- The actual two-endpoint protective event is fixed by the selected field. -/
theorem shellConstantBetween_iff_of_selectedField_eq
    {D : StationaryModel} {ι : Type*} {ω η : Environment}
    (hgeom : selectedField ω = selectedField η)
    (B : AEActualBandData D ι) (x y : Lattice) :
    ShellConstantBetween B x y ω ↔ ShellConstantBetween B x y η := by
  unfold ShellConstantBetween
  constructor
  · intro h i hi
    rw [← componentPotentialOrZero_eq_of_selectedField_eq hgeom (B.seed i) x,
      ← componentPotentialOrZero_eq_of_selectedField_eq hgeom (B.seed i) y]
    apply h i
    exact hi.imp ((isActiveAt_iff_of_selectedField_eq B hgeom i x).mpr)
      ((isActiveAt_iff_of_selectedField_eq B hgeom i y).mpr)
  · intro h i hi
    rw [componentPotentialOrZero_eq_of_selectedField_eq hgeom (B.seed i) x,
      componentPotentialOrZero_eq_of_selectedField_eq hgeom (B.seed i) y]
    apply h i
    exact hi.imp ((isActiveAt_iff_of_selectedField_eq B hgeom i x).mp)
      ((isActiveAt_iff_of_selectedField_eq B hgeom i y).mp)

theorem integrable_and_integral_originalCumulativeInterval_sq_le_of_source_bound_coherent
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (x : Lattice)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs) :
    let f := fun ω => (∑ n ∈ Finset.Ico (M + 1) (N + 1),
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2
    Integrable f D.π ∧ 0 ≤ (∫ ω, f ω ∂D.π) ∧
      (∫ ω, f ω ∂D.π) ≤
        (ComponentSigns.oddDF 1 : ℝ) * Cs * (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N)) := by
  classical
  dsimp only
  let R : ℝ := (2 : ℝ) ^ M
  let L : ℝ := (2 : ℝ) ^ N
  let sI := intervalCylinder D hfinite R L x
  let sN := cumulativeTailCylinder D hfinite N x
  have hR : 1 ≤ R := by
    dsimp only [R]
    exact one_le_pow₀ (by norm_num)
  have hsub : sI ⊆ sN := by
    exact intervalCylinder_subset_cumulativeTailCylinder_of_upper
      D hfinite hR N x
  have hfield (ω : Environment) :
      normalizedBandBetween R L sI x ω =
        ∑ n ∈ Finset.Ico (M + 1) (N + 1),
          AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω := by
    calc
      normalizedBandBetween R L sI x ω = normalizedBandBetween R L sN x ω := by
        exact normalizedBandBetween_eq_of_subset D hfinite hR x hsub ω
      _ = _ := by
        exact normalizedBandBetween_pow_pow_eq_cumulativeInterval_of_cover
          D hfinite hMN sN x ω (fun n hn =>
            dyadicCandidates_subset_cumulativeTailCylinder D hfinite
              (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) x)
  have hint : Integrable (fun ω => normalizedBandBetween R L sI x ω ^ 2) D.π := by
    simpa only [mul_one] using
      (integrable_normalizedBandBetween_pow_two_mul D R L sI x 1)
  refine ⟨hint.congr (ae_of_all _ (fun ω => congrArg (· ^ 2) (hfield ω))), ?_, ?_⟩
  · exact integral_nonneg (fun ω => sq_nonneg _)
  · have hm := integral_normalizedBandBetween_le_of_source_bound_coherent
      D E hcross S hfinite (R := R) (L := L) hR (p := 1) (by omega) x Cs hCs
        (fun y j => by simpa only [pow_one] using hsource y j)
    simp only [mul_one, pow_one] at hm
    have heq : (∫ ω, normalizedBandBetween R L sI x ω ^ 2 ∂D.π) =
        ∫ ω, (∑ n ∈ Finset.Ico (M + 1) (N + 1),
          AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2 ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => congrArg (· ^ 2) (hfield ω))
    rw [← heq]
    exact hm.2

/-- Phase translation preserves the exact interval second moment.  The
same source-energy bound therefore applies to `cumulativeIntervalPhaseValue`
at every checkerboard phase, without changing its normalization. -/
theorem integrable_and_integral_cumulativeIntervalPhaseValue_sq_le_of_source_bound_coherent
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (x : Lattice)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs) :
    let f := fun ω => cumulativeIntervalPhaseValue D hfinite M N σ x ω ^ 2
    Integrable f D.π ∧ 0 ≤ (∫ ω, f ω ∂D.π) ∧
      (∫ ω, f ω ∂D.π) ≤
        (ComponentSigns.oddDF 1 : ℝ) * Cs * (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N)) := by
  classical
  dsimp only
  let z := phaseAnchor σ
  let f₀ := fun ω => (∑ n ∈ Finset.Ico (M + 1) (N + 1),
    AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) (x - z) ω) ^ 2
  have horig := integrable_and_integral_originalCumulativeInterval_sq_le_of_source_bound_coherent
    D E hcross S hfinite hMN (x - z) Cs hCs hsource
  have hpoint (ω : Environment) :
      cumulativeIntervalPhaseValue D hfinite M N σ x ω =
        ∑ n ∈ Finset.Ico (M + 1) (N + 1),
          AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
            (x - z) (SquareIce.translate z ω) := by
    rfl
  have hcomp := (D.stationary z).integrable_comp_of_integrable horig.1
  have hint : Integrable (fun ω => cumulativeIntervalPhaseValue D hfinite M N σ x ω ^ 2) D.π := by
    apply hcomp.congr
    filter_upwards [] with ω
    exact congrArg (· ^ 2) (hpoint ω).symm
  have htrans := MeasurePreserving.integral_comp'
    (f := translateEquiv z) (D.stationary z) f₀
  have heq : (∫ ω, cumulativeIntervalPhaseValue D hfinite M N σ x ω ^ 2 ∂D.π) =
      ∫ ω, f₀ ω ∂D.π := by
    calc
      _ = ∫ ω, f₀ (SquareIce.translate z ω) ∂D.π := by
        apply integral_congr_ae
        filter_upwards [] with ω
        exact congrArg (· ^ 2) (hpoint ω)
      _ = _ := htrans
  refine ⟨hint, ?_, ?_⟩
  · rw [heq]
    exact horig.2.1
  · rw [heq]
    exact horig.2.2

theorem integral_cumulativeInterval_potentialShearDatum_linearCorrection_eq_zero_coherent
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ∫ ω, {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}.indicator
      (fun ω => -2 * cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω *
        inner ℝ (potentialShearDatum P)
          (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
            U ν hν θ x ω P)) ω ∂D.π = 0 := by
  classical
  let z := phaseAnchor σ
  let θ' := θ - offsetCast U z
  let x' := x - z
  let A : Set Environment := {η | CumulativeCellConstantBetween D hfinite M N σ U θ x
    (SquareIce.translate (-z) η)}
  let g : Environment → ℝ := A.indicator (fun η =>
    -2 * inner ℝ (potentialShearDatum P) (CelisoDuality.cellCoarse U
      (cellFaceData U θ' x' (fun y => cumulativeOriginalNormalizedValue D hfinite M y η))
      ν hν P) *
    (∑ n ∈ Finset.Ico (M + 1) (N + 1),
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
        (cellAnchor U θ' x') η))
  have hA : MeasurableSet A := by
    exact (measurableSet_cumulativeCellConstantBetween D hfinite M N σ U θ x).preimage
      (InfiniteVolume.measurable_translate (-z))
  have hAgeom : ∀ {ω η : Environment}, selectedField ω = selectedField η →
      (ω ∈ A ↔ η ∈ A) := by
    intro ω η hgeom
    change CumulativeCellConstantBetween D hfinite M N σ U θ x
        (SquareIce.translate (-z) ω) ↔
      CumulativeCellConstantBetween D hfinite M N σ U θ x
        (SquareIce.translate (-z) η)
    unfold CumulativeCellConstantBetween PhaseShellConstantBetween
    simp only [show phaseAnchor σ = z from rfl, translate_translate,
      add_neg_cancel, translate_zero]
    constructor
    · intro h n hn f
      exact (shellConstantBetween_iff_of_selectedField_eq hgeom
        (AEActualBandData.dyadicBand D hfinite n) _ _).mp (h n hn f)
    · intro h n hn f
      exact (shellConstantBetween_iff_of_selectedField_eq hgeom
        (AEActualBandData.dyadicBand D hfinite n) _ _).mpr (h n hn f)
  have hzero : (∫ η, g η ∂D.π) = 0 := by
    exact integral_protective_originalMixed_mul_cumulativeInterval_eq_zero_coherent
      S hfinite hMN U θ' x' ν hν (potentialShearDatum P) P A hA hAgeom
  have htrans : (∫ ω, g (SquareIce.translate z ω) ∂D.π) = ∫ η, g η ∂D.π := by
    exact MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) g
  rw [hzero] at htrans
  have hpoint (ω : Environment) : g (SquareIce.translate z ω) =
      {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}.indicator
        (fun ω => -2 * cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω *
          inner ℝ (potentialShearDatum P)
            (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
              U ν hν θ x ω P)) ω := by
    have hθ : cellAnchor U θ' x' = cellAnchor U θ x - z := by
      have ha := cellAnchor_translate U θ x z
      dsimp only [θ', x'] at ha ⊢
      rw [← ha]
      abel
    have hz : SquareIce.translate (-z) (SquareIce.translate z ω) = ω := by
      simp only [translate_translate, neg_add_cancel, translate_zero]
    have hmem : SquareIce.translate z ω ∈ A ↔
        CumulativeCellConstantBetween D hfinite M N σ U θ x ω := by
      change CumulativeCellConstantBetween D hfinite M N σ U θ x
        (SquareIce.translate (-z) (SquareIce.translate z ω)) ↔ _
      rw [hz]
    have hadd : (∑ n ∈ Finset.Ico (M + 1) (N + 1),
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
          (cellAnchor U θ' x') (SquareIce.translate z ω)) =
        cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω := by
      rw [hθ]
      rfl
    have hdata := cellFaceData_cumulativeOriginal_translate_phase
      D hfinite M σ U θ x ω
    by_cases hp : CumulativeCellConstantBetween D hfinite M N σ U θ x ω
    · have ha : SquareIce.translate z ω ∈ A := hmem.mpr hp
      have hp' : ω ∈ {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω} := hp
      simp only [g, Set.indicator_of_mem ha, Set.indicator_of_mem hp']
      unfold observableCoarse CelisoDuality.cellCoarse
      change -2 * inner ℝ (potentialShearDatum P)
        (coarseOperator ν hν (Rect.streamOperator U
          (cellFaceData U θ' x' (fun y => cumulativeOriginalNormalizedValue D hfinite M y
            (SquareIce.translate z ω)))) (datumConstant U) (Rect.potZero U) (Rect.solZero U) P) *
        (∑ n ∈ Finset.Ico (M + 1) (N + 1),
          AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
            (cellAnchor U θ' x') (SquareIce.translate z ω)) = _
      rw [hdata, hadd]
      ring
    · have ha : SquareIce.translate z ω ∉ A := fun ha => hp (hmem.mp ha)
      have hp' : ω ∉ {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω} := hp
      simp only [g, Set.indicator_of_notMem ha, Set.indicator_of_notMem hp']
  calc
    _ = ∫ ω, g (SquareIce.translate z ω) ∂D.π :=
      integral_congr_ae (ae_of_all _ (fun ω => (hpoint ω).symm))
    _ = 0 := htrans

theorem integral_protective_quadraticShear_le_pureFlux_coherent
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs) :
    let c := fun ω => cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω
    let J := potentialShearDatum P
    let q := fun ω => inner ℝ J
      (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
        U ν hν θ x ω J)
    0 ≤ (∫ ω, {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}.indicator
      (fun ω => c ω ^ 2 * q ω) ω ∂D.π) ∧
    (∫ ω, {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}.indicator
      (fun ω => c ω ^ 2 * q ω) ω ∂D.π) ≤
      4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
        ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) := by
  classical
  dsimp only
  let c := fun ω => cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω
  let J := potentialShearDatum P
  let q := fun ω => inner ℝ J
    (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
      U ν hν θ x ω J)
  let A := {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}
  let K := 4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hc := integrable_and_integral_cumulativeIntervalPhaseValue_sq_le_of_source_bound_coherent
    D E hcross S hfinite hMN σ (cellAnchor U θ x) Cs hCs hsource
  have hcint : Integrable (fun ω => c ω ^ 2) D.π := hc.1
  have hq (ω : Environment) : 0 ≤ q ω := by
    exact CelisoDuality.cellCoarse_quadratic_nonneg U
      (cellFaceData U θ x
        (fun y => cumulativeNormalizedPhaseObservable D hfinite M σ y ω)) ν hν J
  have hqu (ω : Environment) : q ω ≤ K :=
    observableCoarse_potentialShear_le
      (cumulativeNormalizedPhaseObservable D hfinite M σ) U ν hν θ x ω P
  have hnon (ω : Environment) : 0 ≤ A.indicator (fun ω => c ω ^ 2 * q ω) ω := by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      exact mul_nonneg (sq_nonneg _) (hq ω)
    · simp [Set.indicator_of_notMem hω]
  have hupper (ω : Environment) :
      A.indicator (fun ω => c ω ^ 2 * q ω) ω ≤ K * c ω ^ 2 := by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      calc
        _ ≤ c ω ^ 2 * K := mul_le_mul_of_nonneg_left (hqu ω) (sq_nonneg _)
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hω]
      positivity
  refine ⟨integral_nonneg hnon, ?_⟩
  calc
    _ ≤ ∫ ω, K * c ω ^ 2 ∂D.π :=
      integral_mono_of_nonneg (ae_of_all _ hnon) (hcint.const_mul K)
        (ae_of_all _ hupper)
    _ = K * ∫ ω, c ω ^ 2 ∂D.π := by rw [integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc.2.2 hK

/-- Integrate the actual good-event gauge expansion, cancel the linear
term, and retain the sharp positive quadratic correction. Integrability
of both indicated terms is explicit; bounded finite-cell data can discharge
it without any assumption about independence. -/
theorem integral_protective_coarse_difference_eq_quadratic_coherent
    (D : StationaryModel) (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    let c := fun ω => cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω
    let A := {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}
    let J := potentialShearDatum P
    let old := fun ω => observableCoarse
      (cumulativeNormalizedPhaseObservable D hfinite M σ) U ν hν θ x ω
    let new := fun ω => observableCoarse
      (cumulativeNormalizedPhaseObservable D hfinite N σ) U ν hν θ x ω
    Integrable (A.indicator (fun ω => -2 * c ω * inner ℝ J (old ω P))) D.π →
    Integrable (A.indicator (fun ω => c ω ^ 2 * inner ℝ J (old ω J))) D.π →
    (∫ ω, A.indicator (fun ω => inner ℝ P (new ω P) -
        inner ℝ P (old ω P)) ω ∂D.π) =
      ∫ ω, A.indicator (fun ω => c ω ^ 2 * inner ℝ J (old ω J)) ω ∂D.π := by
  classical
  dsimp only
  intro hlin hquad
  let c := fun ω => cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω
  let A := {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}
  let J := potentialShearDatum P
  let old := fun ω => observableCoarse
    (cumulativeNormalizedPhaseObservable D hfinite M σ) U ν hν θ x ω
  let new := fun ω => observableCoarse
    (cumulativeNormalizedPhaseObservable D hfinite N σ) U ν hν θ x ω
  have he (ω : Environment) :
      A.indicator (fun ω => inner ℝ P (new ω P) - inner ℝ P (old ω P)) ω =
      A.indicator (fun ω => -2 * c ω * inner ℝ J (old ω P)) ω +
      A.indicator (fun ω => c ω ^ 2 * inner ℝ J (old ω J)) ω := by
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω]
      have h := cumulativeNormalized_observableCoarse_twoCutoffs_of_cellConstant
        D hfinite hMN σ U θ x hω ν hν P
      change inner ℝ P (new ω P) = inner ℝ P (old ω P) -
        2 * c ω * inner ℝ J (old ω P) + c ω ^ 2 * inner ℝ J (old ω J) at h
      linarith only [h]
    · simp [Set.indicator_of_notMem hω]
  calc
    _ = ∫ ω, A.indicator (fun ω => -2 * c ω * inner ℝ J (old ω P)) ω +
        A.indicator (fun ω => c ω ^ 2 * inner ℝ J (old ω J)) ω ∂D.π :=
      integral_congr_ae (ae_of_all _ he)
    _ = _ := by
      rw [integral_add hlin hquad]
      have hz := integral_cumulativeInterval_potentialShearDatum_linearCorrection_eq_zero_coherent
        S hfinite hMN σ U θ x ν hν P
      change (∫ ω, A.indicator (fun ω => -2 * c ω * inner ℝ J (old ω P)) ω ∂D.π) = 0 at hz
      rw [hz, zero_add]


end
end SquareIce.ComponentBandBridge.O1O3CoherentBatch

#check @SquareIce.ComponentBandBridge.O1O3CoherentBatch.radiusActiveBetween_iff_of_selectedField_eq
#print axioms SquareIce.ComponentBandBridge.O1O3CoherentBatch.radiusActiveBetween_iff_of_selectedField_eq
#check @SquareIce.ComponentBandBridge.O1O3CoherentBatch.selectedFieldCoherent_conditionalNormalizedBandBetween
#print axioms SquareIce.ComponentBandBridge.O1O3CoherentBatch.selectedFieldCoherent_conditionalNormalizedBandBetween
#check @SquareIce.ComponentBandBridge.O1O3CoherentBatch.integral_normalizedBandBetween_le_of_source_bound_coherent
#print axioms SquareIce.ComponentBandBridge.O1O3CoherentBatch.integral_normalizedBandBetween_le_of_source_bound_coherent
#check @SquareIce.ComponentBandBridge.O1O3CoherentBatch.exists_normalizedBandBetween_factorial_bound_coherent
#print axioms SquareIce.ComponentBandBridge.O1O3CoherentBatch.exists_normalizedBandBetween_factorial_bound_coherent
#check @SquareIce.ComponentBandBridge.O1O3CoherentBatch.exists_cumulativeOriginalNormalizedValue_factorial_bound_coherent
#print axioms SquareIce.ComponentBandBridge.O1O3CoherentBatch.exists_cumulativeOriginalNormalizedValue_factorial_bound_coherent
#check @SquareIce.ComponentBandBridge.O1O3CoherentBatch.integral_protective_originalMixed_mul_cumulativeInterval_eq_zero_coherent
#print axioms SquareIce.ComponentBandBridge.O1O3CoherentBatch.integral_protective_originalMixed_mul_cumulativeInterval_eq_zero_coherent

#check @SquareIce.ComponentBandBridge.O1O3CoherentBatch.finiteComponentAt_iff_of_selectedField_eq
#print axioms SquareIce.ComponentBandBridge.O1O3CoherentBatch.finiteComponentAt_iff_of_selectedField_eq
#check @SquareIce.ComponentBandBridge.O1O3CoherentBatch.componentPotentialOrZero_eq_of_selectedField_eq
#print axioms SquareIce.ComponentBandBridge.O1O3CoherentBatch.componentPotentialOrZero_eq_of_selectedField_eq
#check @SquareIce.ComponentBandBridge.O1O3CoherentBatch.isActiveAt_iff_of_selectedField_eq
#print axioms SquareIce.ComponentBandBridge.O1O3CoherentBatch.isActiveAt_iff_of_selectedField_eq
#check @SquareIce.ComponentBandBridge.O1O3CoherentBatch.shellConstantBetween_iff_of_selectedField_eq
#print axioms SquareIce.ComponentBandBridge.O1O3CoherentBatch.shellConstantBetween_iff_of_selectedField_eq
#check @SquareIce.ComponentBandBridge.O1O3CoherentBatch.integrable_and_integral_originalCumulativeInterval_sq_le_of_source_bound_coherent
#print axioms SquareIce.ComponentBandBridge.O1O3CoherentBatch.integrable_and_integral_originalCumulativeInterval_sq_le_of_source_bound_coherent
#check @SquareIce.ComponentBandBridge.O1O3CoherentBatch.integrable_and_integral_cumulativeIntervalPhaseValue_sq_le_of_source_bound_coherent
#print axioms SquareIce.ComponentBandBridge.O1O3CoherentBatch.integrable_and_integral_cumulativeIntervalPhaseValue_sq_le_of_source_bound_coherent
#check @SquareIce.ComponentBandBridge.O1O3CoherentBatch.integral_cumulativeInterval_potentialShearDatum_linearCorrection_eq_zero_coherent
#print axioms SquareIce.ComponentBandBridge.O1O3CoherentBatch.integral_cumulativeInterval_potentialShearDatum_linearCorrection_eq_zero_coherent
#check @SquareIce.ComponentBandBridge.O1O3CoherentBatch.integral_protective_quadraticShear_le_pureFlux_coherent
#print axioms SquareIce.ComponentBandBridge.O1O3CoherentBatch.integral_protective_quadraticShear_le_pureFlux_coherent
#check @SquareIce.ComponentBandBridge.O1O3CoherentBatch.integral_protective_coarse_difference_eq_quadratic_coherent
#print axioms SquareIce.ComponentBandBridge.O1O3CoherentBatch.integral_protective_coarse_difference_eq_quadratic_coherent
