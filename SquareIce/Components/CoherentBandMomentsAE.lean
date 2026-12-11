/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.ActualNormalizedArbitraryBandMoments
import SquareIce.Components.CoherentComponentSigns
import SquareIce.Components.ActualComponentCountMoments

/-! # Coherent moments of real radius bands from almost-sure crossing data -/

set_option warningAsError true
set_option autoImplicit false

open scoped BigOperators ENNReal ProbabilityTheory Classical
open SquareIce MeasureTheory ProbabilityTheory Filter Set
open Components InfiniteVolume TorusLimit
open ComponentBandBridge.ComponentNormalized
open ComponentBandBridge.ComponentConditionalOrthogonality
open ComponentBandBridge.ActualNormalizedArbitraryBandMoments
open ComponentBandBridge.ActualNormalizedSourceEnergy
open ComponentBandBridge.ActualNormalizedHigherBandMoments
open ComponentBandBridge.CompatibleO1
open ComponentBandBridge.CompatibleO1.CoherentE3
open ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.ComponentBandBridge.O1O3CoherentBatch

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

theorem integral_normalizedBandBetween_le_of_source_bound_coherent_ae
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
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
      exact SquareIce.TorusLimit.O1AECount.integrable_sourceDyadicEnergy_pow D E hcross x j p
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
    exact SquareIce.TorusLimit.O1AECount.integrable_sourceDyadicEnergy_pow D E hcross x j p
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

end SquareIce.ComponentBandBridge.O1O3CoherentBatch
