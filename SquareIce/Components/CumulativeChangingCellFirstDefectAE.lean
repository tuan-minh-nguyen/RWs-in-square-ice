/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeChangingCellFirstDefectFair
import SquareIce.Components.O1AEPhysicalCountMoments

set_option warningAsError true
set_option autoImplicit false

/-! # AE first-defect changing-cell transport

The statistical premise is the genuine `O1AECount.AEInterface`.  All
finite-component constructions, coherent sign averaging and integral bounds
remain on their original actual carriers.  No pointwise crossing interface is
inferred from an almost-everywhere statement.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical

open SquareIce Components InfiniteVolume TorusLimit Environment
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open InfiniteVolume.NativeAbsoluteBandKhintchineRate
open InfiniteVolume.NativeO3LocalMoments
open InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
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
open SquareIce.ComponentBandBridge.CompatibleO1.UnsignedCovariance
open SquareIce.ComponentBandBridge.O1O3CoherentBatch
open SquareIce.ComponentBandBridge.CumulativeChangingCellAddedSignResampling
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellGaugeStatistics
open SquareIce.ComponentBandBridge.RawCumulativePhysicalComparison
open SquareIce.ComponentBandBridge.CumulativeChangingCellQuadraticShearMoment
open SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.CumulativeFixedPhaseCeliso
open SquareIce.ComponentBandBridge.CumulativeSameField
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart
open SquareIce.ComponentBandBridge.O3ChangingCellMeanMatrix
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect
open SquareIce.ComponentBandBridge.CumulativeChangingCellCircuitTransport
open SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison
open SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect
open SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.CumulativePhysicalCovarianceRange
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

namespace SquareIce.ComponentBandBridge.O1O3CoherentBatch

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



theorem exists_cumulativeOriginalNormalizedValue_fourth_quadratic_bound_coherent_ae
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (N : ℕ) (x : Lattice),
      0 ≤ (∫ ω, cumulativeOriginalNormalizedValue D
        (actualOddFiniteField D E hradius) N x ω ^ 4 ∂D.π) ∧
      (∫ ω, cumulativeOriginalNormalizedValue D
        (actualOddFiniteField D E hradius) N x ω ^ 4 ∂D.π) ≤
        Cp * (N + 1 : ℝ) ^ 2 := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨Cs, hCs, hsource⟩ :=
    SquareIce.TorusLimit.O1AECount.exists_uniform_sourceDyadicEnergy_momentBound
      D E hcross 2
  let Cp : ℝ := (ComponentSigns.oddDF 2 : ℝ) * Cs
  have hCp : 0 < Cp := by
    exact mul_pos (by exact_mod_cast ComponentSigns.oddDF_pos 2) hCs
  have hbound : ∀ (R L : ℝ), 1 ≤ R → ∀ (x : Lattice),
      0 ≤ (∫ ω, (normalizedBandBetween R L
        (intervalCylinder D (actualOddFiniteField D E hradius) R L x) x ω) ^ (2 * 2) ∂D.π) ∧
      (∫ ω, (normalizedBandBetween R L
        (intervalCylinder D (actualOddFiniteField D E hradius) R L x) x ω) ^ (2 * 2) ∂D.π) ≤
        Cp * (BandMoments.bandJ R L : ℝ) ^ 2 := by
    intro R L hR x
    have h := integral_normalizedBandBetween_le_of_source_bound_coherent_ae
      D E hcross S (actualOddFiniteField D E hradius) (R := R) (L := L) hR (p := 2) (by omega) x
      Cs hCs.le (fun y j => by simpa only [pow_two] using hsource y j)
    simpa only [Cp, pow_two] using h
  refine ⟨8 + 32 * Cp, by positivity, fun N x ↦ ⟨integral_nonneg (fun ω ↦ by positivity), ?_⟩⟩
  let Y : Environment → ℝ := fun ω ↦ normalizedBandBetween 1 ((2 : ℝ) ^ N)
    (intervalCylinder D hfinite 1 ((2 : ℝ) ^ N) x) x ω
  let Z : Environment → ℝ := fun ω ↦ AEActualBandData.normalizedValue
    (AEActualBandData.dyadicBand D hfinite 0) x ω
  have hY : Integrable (fun ω ↦ Y ω ^ 4) D.π := by
    dsimp only [Y]
    simpa only [show 2 * 2 = 4 by norm_num] using
      (integrable_normalizedBandBetween_pow_two_mul D 1 ((2 : ℝ) ^ N)
        (intervalCylinder D hfinite 1 ((2 : ℝ) ^ N) x) x 2)
  have hZ : Integrable (fun ω ↦ Z ω ^ 4) D.π := by
    exact integrable_originalNormalizedValue_pow D hfinite 0 4 x
  have htail : (∫ ω, Y ω ^ 4 ∂D.π) ≤ Cp * (N + 2 : ℝ) ^ 2 := by
    have h := (hbound 1 ((2 : ℝ) ^ N) (by norm_num) x).2
    dsimp only [Y]
    simpa only [show 2 * 2 = 4 by norm_num, bandJ_one_pow,
      Nat.cast_add, Nat.cast_ofNat] using h
  have hzeroPoint (ω : Environment) : Z ω ^ 4 ≤ 1 := by
    have ha := AEActualBandData.abs_normalizedValue_le_sameScaleValueBound
      (AEActualBandData.dyadicBand D hfinite 0) x ω
    rw [dyadicBand_sameScaleValueBound_zero] at ha
    have hp := pow_le_pow_left₀ (abs_nonneg (Z ω)) ha 4
    change |Z ω| ^ (2 * 2) ≤ (1 : ℝ) ^ (2 * 2) at hp
    rw [BandMoments.abs_pow_two_mul] at hp
    norm_num at hp ⊢
    exact hp
  have hzero : (∫ ω, Z ω ^ 4 ∂D.π) ≤ 1 := by
    calc
      (∫ ω, Z ω ^ 4 ∂D.π) ≤ ∫ _ω : Environment, (1 : ℝ) ∂D.π := by
        apply integral_mono hZ (integrable_const 1)
        intro ω
        exact hzeroPoint ω
      _ = 1 := by simp
  have hpoint (ω : Environment) :
      (Y ω + Z ω) ^ 4 ≤ 8 * ((Y ω) ^ 4 + (Z ω) ^ 4) := by
    let a := Y ω
    let b := Z ω
    have h₁ : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
      nlinarith [sq_nonneg (a - b)]
    have h₂ : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
      nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    have hsq : ((a + b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 :=
      (sq_le_sq₀ (sq_nonneg _) (by positivity)).mpr h₁
    change (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4)
    nlinarith
  have hsum : Integrable (fun ω ↦ (Y ω + Z ω) ^ 4) D.π := by
    apply Integrable.congr (integrable_cumulativeOriginalNormalizedValue_four D hfinite N x)
    filter_upwards [] with ω
    simpa only [Y, Z] using congrArg (fun y : ℝ ↦ y ^ 4)
      (cumulativeOriginalNormalizedValue_eq_interval_add_zero D hfinite N x ω)
  calc
    (∫ ω, cumulativeOriginalNormalizedValue D hfinite N x ω ^ 4 ∂D.π) =
        ∫ ω, (Y ω + Z ω) ^ 4 ∂D.π := by
      apply integral_congr_ae
      filter_upwards [] with ω
      simpa only [Y, Z] using congrArg (fun y : ℝ ↦ y ^ 4)
        (cumulativeOriginalNormalizedValue_eq_interval_add_zero D hfinite N x ω)
    _ ≤ ∫ ω, 8 * (Y ω ^ 4 + Z ω ^ 4) ∂D.π := by
      apply integral_mono hsum ((hY.add hZ).const_mul 8)
      intro ω
      exact hpoint ω
    _ = 8 * ((∫ ω, Y ω ^ 4 ∂D.π) + ∫ ω, Z ω ^ 4 ∂D.π) := by
      rw [integral_const_mul, integral_add hY hZ]
    _ ≤ 8 * (Cp * (N + 2 : ℝ) ^ 2 + 1) := by
      exact mul_le_mul_of_nonneg_left (add_le_add htail hzero) (by norm_num)
    _ ≤ (8 + 32 * Cp) * (N + 1 : ℝ) ^ 2 := by
      have hN : (1 : ℝ) ≤ (N + 1 : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
      have hNsquare : (N + 2 : ℝ) ^ 2 ≤ 4 * (N + 1 : ℝ) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
      have hp := mul_le_mul_of_nonneg_left hNsquare hCp.le
      have h1 : (1 : ℝ) ≤ (N + 1 : ℝ) ^ 2 := one_le_pow₀ hN
      nlinarith


theorem integrable_and_integral_originalCumulativeInterval_sq_le_of_source_bound_coherent_ae
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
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
  · have hm := integral_normalizedBandBetween_le_of_source_bound_coherent_ae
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


theorem integrable_and_integral_cumulativeIntervalPhaseValue_sq_le_of_source_bound_coherent_ae
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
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
  have horig := integrable_and_integral_originalCumulativeInterval_sq_le_of_source_bound_coherent_ae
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


theorem integral_protective_quadraticShear_le_pureFlux_coherent_ae
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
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
  have hc := integrable_and_integral_cumulativeIntervalPhaseValue_sq_le_of_source_bound_coherent_ae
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




end SquareIce.ComponentBandBridge.O1O3CoherentBatch

namespace SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison

local instance aeProtectedNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance aeProtectedNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance aeProtectedOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance aeProtectedJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

noncomputable def fixedIntervalValueMap_ae
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (x : Lattice) : FiniteRangeMap Environment ℝ where
  toFun ω := cumulativeIntervalPhaseValue D hfinite M N σ x ω
  measurable_toFun := measurable_cumulativeIntervalPhaseValue D hfinite M N σ x
  finite_range := by
    apply finite_range_finset_sum
    intro n _hn
    exact finite_range_normalizedPhaseValue
      (AEActualBandData.dyadicBand D hfinite n) σ x

/-- The same interval value jointly on the fair phase and independent offset.
Only finitely many anchors occur, so finite range persists jointly. -/
noncomputable def fairIntervalValueMap_ae
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (U : Rect) (x : Lattice) :
    FiniteRangeMap (Ω × GridOffset U) ℝ where
  toFun a := cumulativeIntervalPhaseValue D hfinite M N a.1.2
    (cellAnchor U a.2 x) a.1.1
  measurable_toFun := by
    apply measurable_from_prod_countable_left
    intro θ
    apply measurable_from_prod_countable_left
    intro σ
    exact measurable_cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x)
  finite_range := by
    let t : GridOffset U → Set ℝ := fun θ => Set.range (fun a : Ω =>
      cumulativeIntervalPhaseValue D hfinite M N a.2 (cellAnchor U θ x) a.1)
    have ht : ∀ θ, (t θ).Finite := by
      intro θ
      let u : Phase → Set ℝ := fun σ => Set.range (fun ω =>
        cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω)
      have hu : ∀ σ, (u σ).Finite := fun σ =>
        (fixedIntervalValueMap_ae D hfinite M N σ (cellAnchor U θ x)).finite_range
      apply (Set.Finite.biUnion (s := Set.univ) Set.finite_univ (t := u)
        (fun σ _ => hu σ)).subset
      rintro z ⟨⟨ω, σ⟩, rfl⟩
      simp only [Set.mem_iUnion, Set.mem_univ, exists_const]
      exact ⟨σ, ω, rfl⟩
    apply (Set.Finite.biUnion (s := Set.univ) Set.finite_univ (t := t)
      (fun θ _ => ht θ)).subset
    rintro z ⟨⟨⟨ω, σ⟩, θ⟩, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_univ, exists_const]
    exact ⟨θ, (ω, σ), rfl⟩

/-- Fixed-section integrability of every old/new response multiplied by any
power of the complete interval.  No product factorization is used. -/
lemma integrable_fixedInterval_mul_coarse_ae
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N K : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (X Y : Datum2) (power : ℕ) :
    Integrable (fun ω =>
      (cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω) ^ power *
        inner ℝ X (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite K σ)
          U ν hν θ x ω Y)) D.π := by
  let c := fixedIntervalValueMap_ae D hfinite M N σ (cellAnchor U θ x)
  let A := phaseCellDataFixedMapOfFiniteRange
    (cumulativeAugmentedFaceField D hfinite K)
    (cumulativeNormalized_finiteRange D hfinite K) σ U θ x
  have h := (c.pair A).integrable_comp (μ := D.π)
    (fun z : ℝ × (Rect.Face U → ℝ) => z.1 ^ power *
      inner ℝ X (CelisoDuality.cellCoarse U z.2 ν hν Y))
  simpa only [c, A, fixedIntervalValueMap_ae, phaseCellDataFixedMapOfFiniteRange,
    FiniteRangeMap.pair, observableCoarse, augmentedCellFaceData,
    fixedPhaseCellFaceData, cumulativeAugmentedFaceField,
    cumulativeNormalizedPhaseObservable, fixedPhaseObservable] using h

/-- Joint fair phase/offset integrability, again from one finite-range pair on
one measure rather than from independence of the two factors. -/
lemma integrable_fairInterval_mul_coarse_ae
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N K : ℕ) (U : Rect) (x : Lattice) (ν : ℝ) (hν : 0 < ν)
    (X Y : Datum2) (power : ℕ) :
    Integrable (fun a : Ω × GridOffset U =>
      (cumulativeIntervalPhaseValue D hfinite M N a.1.2
        (cellAnchor U a.2 x) a.1.1) ^ power *
        inner ℝ X (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite K a.1.2)
          U ν hν a.2 x a.1.1 Y)) ((law D).prod (offsetLaw U)) := by
  let c := fairIntervalValueMap_ae D hfinite M N U x
  let A := augmentedJointCellDataMapOfFiniteRange
    (cumulativeAugmentedFaceField D hfinite K)
    (cumulativeNormalized_finiteRange D hfinite K) U x
  have h := (c.pair A).integrable_comp (μ := (law D).prod (offsetLaw U))
    (fun z : ℝ × (Rect.Face U → ℝ) => z.1 ^ power *
      inner ℝ X (CelisoDuality.cellCoarse U z.2 ν hν Y))
  simpa only [c, A, fairIntervalValueMap_ae, augmentedJointCellDataMapOfFiniteRange,
    FiniteRangeMap.pair, observableCoarse, augmentedCellFaceData,
    cumulativeAugmentedFaceField, cumulativeNormalizedPhaseObservable,
    fixedPhaseObservable] using h

/-- The native protective event is measurable jointly in environment, phase
and offset; it is not replaced by an independently sampled event. -/
lemma measurableSet_fairCellConstantBetween_ae
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (U : Rect) (x : Lattice) :
    MeasurableSet {a : Ω × GridOffset U |
      CumulativeCellConstantBetween D hfinite M N a.1.2 U a.2 x a.1.1} := by
  rw [measurableSet_setOfPred]
  apply measurable_from_prod_countable_left
  intro θ
  apply measurable_from_prod_countable_left
  intro σ
  exact measurableSet_setOfPred.mp
    (measurableSet_cumulativeCellConstantBetween D hfinite M N σ U θ x)

/-- Fubini in the order used by the fixed-section comparison. -/
lemma integral_fair_eq_offset_phase_ae
    (D : StationaryModel) (U : Rect) (f : (Ω × GridOffset U) → ℝ)
    (hf : Integrable f ((law D).prod (offsetLaw U))) :
    (∫ a, f a ∂(law D).prod (offsetLaw U)) =
      ∫ θ, ∫ σ, ∫ ω, f ((ω, σ), θ) ∂D.π ∂phaseLaw ∂offsetLaw U := by
  rw [integral_prod_symm f hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_left_ae] with θ hθ
  exact integral_prod_symm _ hθ


theorem integral_fair_protective_cumulativeNormalized_twoCutoffs_sub_eq_quadratic_ae
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (U : Rect) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs) :
    let A : Set (Ω × GridOffset U) := {a |
      CumulativeCellConstantBetween D hfinite M N a.1.2 U a.2 x a.1.1}
    let c := fun a : Ω × GridOffset U => cumulativeIntervalPhaseValue D hfinite M N
      a.1.2 (cellAnchor U a.2 x) a.1.1
    let J := potentialShearDatum P
    let old := fun a : Ω × GridOffset U => observableCoarse
      (cumulativeNormalizedPhaseObservable D hfinite M a.1.2) U ν hν a.2 x a.1.1
    let new := fun a : Ω × GridOffset U => observableCoarse
      (cumulativeNormalizedPhaseObservable D hfinite N a.1.2) U ν hν a.2 x a.1.1
    let q := fun a : Ω × GridOffset U => A.indicator
      (fun a => c a ^ 2 * inner ℝ J (old a J)) a
    ((∫ a, A.indicator (fun a => inner ℝ P (new a P) - inner ℝ P (old a P)) a
        ∂(law D).prod (offsetLaw U)) = ∫ a, q a ∂(law D).prod (offsetLaw U)) ∧
      0 ≤ (∫ a, q a ∂(law D).prod (offsetLaw U)) ∧
      (∫ a, q a ∂(law D).prod (offsetLaw U)) ≤
        4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
          ((ComponentSigns.oddDF 1 : ℝ) * Cs *
            (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) := by
  classical
  dsimp only
  let A : Set (Ω × GridOffset U) := {a |
    CumulativeCellConstantBetween D hfinite M N a.1.2 U a.2 x a.1.1}
  let c := fun a : Ω × GridOffset U => cumulativeIntervalPhaseValue D hfinite M N
    a.1.2 (cellAnchor U a.2 x) a.1.1
  let J := potentialShearDatum P
  let old := fun a : Ω × GridOffset U => observableCoarse
    (cumulativeNormalizedPhaseObservable D hfinite M a.1.2) U ν hν a.2 x a.1.1
  let new := fun a : Ω × GridOffset U => observableCoarse
    (cumulativeNormalizedPhaseObservable D hfinite N a.1.2) U ν hν a.2 x a.1.1
  let d : (Ω × GridOffset U) → ℝ := A.indicator
    (fun a => inner ℝ P (new a P) - inner ℝ P (old a P))
  let q : (Ω × GridOffset U) → ℝ := A.indicator
    (fun a => c a ^ 2 * inner ℝ J (old a J))
  have hA : MeasurableSet A := measurableSet_fairCellConstantBetween_ae D hfinite M N U x
  have hd : Integrable d ((law D).prod (offsetLaw U)) := by
    apply Integrable.indicator _ hA
    apply ((integrable_fairInterval_mul_coarse_ae D hfinite M N N U x ν hν P P 0).sub
      (integrable_fairInterval_mul_coarse_ae D hfinite M N M U x ν hν P P 0)).congr
    filter_upwards [] with a
    simp only [pow_zero, one_mul, Pi.sub_apply]
    rfl
  have hq : Integrable q ((law D).prod (offsetLaw U)) :=
    (integrable_fairInterval_mul_coarse_ae D hfinite M N M U x ν hν J J 2).indicator hA
  have heq : (∫ a, d a ∂(law D).prod (offsetLaw U)) =
      ∫ a, q a ∂(law D).prod (offsetLaw U) := by
    rw [integral_fair_eq_offset_phase_ae D U d hd, integral_fair_eq_offset_phase_ae D U q hq]
    apply integral_congr_ae
    filter_upwards [] with θ
    apply integral_congr_ae
    filter_upwards [] with σ
    have hlin : Integrable ({ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}.indicator
        (fun ω => -2 * cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω *
          inner ℝ J (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
            U ν hν θ x ω P))) D.π := by
      apply Integrable.indicator _ (measurableSet_cumulativeCellConstantBetween
        D hfinite M N σ U θ x)
      simpa only [pow_one, mul_assoc] using
        (integrable_fixedInterval_mul_coarse_ae D hfinite M N M σ U θ x ν hν J P 1).const_mul (-2)
    have hquad : Integrable ({ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}.indicator
        (fun ω => cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω ^ 2 *
          inner ℝ J (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
            U ν hν θ x ω J))) D.π :=
      (integrable_fixedInterval_mul_coarse_ae D hfinite M N M σ U θ x ν hν J J 2).indicator
        (measurableSet_cumulativeCellConstantBetween D hfinite M N σ U θ x)
    exact integral_protective_coarse_difference_eq_quadratic_coherent
      D S hfinite hMN σ U θ x ν hν P hlin hquad
  have hqnon : ∀ a, 0 ≤ q a := by
    intro a
    by_cases ha : a ∈ A
    · simp only [q, Set.indicator_of_mem ha]
      exact mul_nonneg (sq_nonneg _) (CelisoDuality.cellCoarse_quadratic_nonneg U
        (cellFaceData U a.2 x (fun y => cumulativeNormalizedPhaseObservable D hfinite M a.1.2 y a.1.1))
        ν hν J)
    · simp [q, Set.indicator_of_notMem ha]
  have hq0 : 0 ≤ (∫ a, q a ∂(law D).prod (offsetLaw U)) := integral_nonneg hqnon
  refine ⟨heq, hq0, ?_⟩
  rw [integral_fair_eq_offset_phase_ae D U q hq]
  have hsection (σ : Phase) (θ : GridOffset U) :
      0 ≤ (∫ ω, q ((ω, σ), θ) ∂D.π) ∧
      (∫ ω, q ((ω, σ), θ) ∂D.π) ≤
        4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
          ((ComponentSigns.oddDF 1 : ℝ) * Cs *
            (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) := by
    exact integral_protective_quadraticShear_le_pureFlux_coherent_ae
      D E hcross S hfinite hMN σ U θ x ν hν P Cs hCs hsource
  calc
    (∫ θ, ∫ σ, ∫ ω, q ((ω, σ), θ) ∂D.π ∂phaseLaw ∂offsetLaw U) ≤
        ∫ _θ : GridOffset U, ∫ _σ : Phase,
          4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
            ((ComponentSigns.oddDF 1 : ℝ) * Cs *
              (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N)))
          ∂phaseLaw ∂offsetLaw U := by
      apply integral_mono_of_nonneg
      · filter_upwards [] with θ
        exact integral_nonneg (fun σ => (hsection σ θ).1)
      · exact integrable_const _
      · filter_upwards [] with θ
        have h := integral_mono_of_nonneg
          (μ := phaseLaw)
          (f := fun σ => ∫ ω, q ((ω, σ), θ) ∂D.π)
          (g := fun _ => 4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
            ((ComponentSigns.oddDF 1 : ℝ) * Cs *
              (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))))
          (ae_of_all _ (fun σ => (hsection σ θ).1)) (integrable_const _)
          (ae_of_all _ (fun σ => (hsection σ θ).2))
        simpa using h
    _ = 4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
          ((ComponentSigns.oddDF 1 : ℝ) * Cs *
            (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) := by simp

end SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison

namespace SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair

theorem exists_integral_cumulativeNativeCoarseResponse_abs_sub_compl_le_uniform_of_firstDefect_ae
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ E.beta))
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L)
    (M N : ℕ) (U : Rect) (x : Lattice)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hcutM : (M + 1 : ℝ) ≤ L * s ^ 2) (hcutN : (N + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hmR : U.m ≤ ⌊R⌋₊) (hnR : U.n ≤ ⌊R⌋₊)
    (hcircuit : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (σ : Phase) (θ : GridOffset U),
      (∫ ω, {ω | CumulativeCellConstantBetween D
        (actualOddFiniteField D E hradius) M N σ U θ x ω}ᶜ.indicator
          (fun ω => |cumulativeNativeCoarseResponse D
              (actualOddFiniteField D E hradius) N σ U θ x ν (by linarith) P ω -
            cumulativeNativeCoarseResponse D
              (actualOddFiniteField D E hradius) M σ U θ x ν (by linarith) P ω|) ω ∂D.π) ≤
        Real.sqrt (4 * (2 * (18 + 128 * C₀ * L ^ 2))) * s * Real.sqrt 2 *
          (r / R) ^ (E.beta / 2) := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨C₀, hC₀, hmoment⟩ :=
    exists_cumulativeOriginalNormalizedValue_fourth_quadratic_bound_coherent_ae
      D E hradius hcross S
  let C := 2 * (18 + 128 * C₀ * L ^ 2)
  refine ⟨C₀, hC₀, ?_⟩
  intro σ θ
  have hν0 : 0 < ν := by linarith
  have hs : 0 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  let qN : Environment → ℝ := cumulativeNativeCoarseResponse D hfinite N σ U θ x ν hν0 P
  let qM : Environment → ℝ := cumulativeNativeCoarseResponse D hfinite M σ U θ x ν hν0 P
  let A : Set Environment := {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}
  have hraw (K : ℕ) (hscale : (K + 1 : ℝ) ≤ L * s ^ 2) :
      (∫ ω, cumulativeNativeCoarseResponse D hfinite K σ U θ x ν hν0 P ω ^ 2 ∂D.π) ≤
        (18 + 128 * C₀ * L ^ 2) * s ^ 2 := by
    let G := cumulativeAugmentedFaceField D hfinite K
    have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
      cumulativeNormalized_finiteRange D hfinite K
    let F := phaseCellDataFixedMapOfFiniteRange G hrange σ U θ x
    have hface (z : Rect.Face U) : (∫ ω, F.toFun ω z ^ 4 ∂D.π) ≤
        C₀ * (K + 1 : ℝ) ^ 2 := by
      change (∫ ω, ((cumulativeNormalizedPhaseField D hfinite K).toFun σ ω
        (cellAnchor U θ x + ((z.1.val : ℤ), (z.2.val : ℤ)))) ^ (2 * 2) ∂D.π) ≤ _
      rw [integral_cumulativePhase_even_eq_original]
      exact (hmoment K _).2
    have hbase := integral_normalizedCoarse_sq_le
      D.π U F ν s hν hνs P hp hq hface
    have hK2 : (K + 1 : ℝ) ^ 2 ≤ (L * s ^ 2) ^ 2 :=
      (sq_le_sq₀ (by positivity) (mul_nonneg hL (sq_nonneg s))).mpr hscale
    change (∫ ω, (inner ℝ P (CelisoDuality.cellCoarse U
      (augmentedCellFaceData G U ((ω, σ), θ) x) ν hν0 P)) ^ 2 ∂D.π) ≤ _
    calc
      _ ≤ 18 * s ^ 2 + 128 * (s⁻¹) ^ 2 * (C₀ * (K + 1 : ℝ) ^ 2) := hbase
      _ ≤ 18 * s ^ 2 + 128 * (s⁻¹) ^ 2 * (C₀ * (L * s ^ 2) ^ 2) := by
        exact add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hK2 hC₀.le) (by positivity))
      _ = (18 + 128 * C₀ * L ^ 2) * s ^ 2 := by
        field_simp [hs0.ne']
  have hmomN : (∫ ω, qN ω ^ 2 ∂D.π) ≤ C * s ^ 2 := by
    apply (hraw N hcutN).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
    dsimp only [C]
    nlinarith [show 0 ≤ 18 + 128 * C₀ * L ^ 2 by positivity]
  have hmomM : (∫ ω, qM ω ^ 2 ∂D.π) ≤ C * s ^ 2 := by
    apply (hraw M hcutM).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
    dsimp only [C]
    nlinarith [show 0 ≤ 18 + 128 * C₀ * L ^ 2 by positivity]
  have hpair := integral_nativeCoarseResponse_abs_sub_sq_le
    D hfinite M N σ U θ x ν hν0 P
  have hQ : MemLp (fun ω => |qN ω - qM ω|) 2 D.π := hpair.1
  have hsecond : (∫ ω, |qN ω - qM ω| ^ 2 ∂D.π) ≤ (4 * C) * s ^ 2 := by
    calc
      _ ≤ 2 * ((∫ ω, qN ω ^ 2 ∂D.π) + (∫ ω, qM ω ^ 2 ∂D.π)) := hpair.2
      _ ≤ (4 * C) * s ^ 2 := by nlinarith
  have hA : MeasurableSet A := measurableSet_cumulativeCellConstantBetween
    D hfinite M N σ U θ x
  have hcs := integral_indicator_response_le_of_sq_bound hQ
    (fun ω => abs_nonneg (qN ω - qM ω)) hA.compl (by positivity : 0 ≤ 4 * C) hs hsecond
  have hfail : D.π.real Aᶜ ≤ 2 * (r / R) ^ E.beta :=
    CumulativeChangingCellFirstDefect.measureReal_cumulativeCellConstantBetween_compl_le_of_firstDefect
      D hfinite M N σ U θ x E.beta_pos hfirst hr hrR hmr hnr hmR hnR hcircuit
  have hR0 : 0 < R := by linarith
  have hr0 : 0 ≤ r := by linarith
  have ht : 0 ≤ r / R := div_nonneg hr0 hR0.le
  have hsqrt : Real.sqrt (2 * (r / R) ^ E.beta) =
      Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by
    calc
      Real.sqrt (2 * (r / R) ^ E.beta) =
          Real.sqrt 2 * Real.sqrt ((r / R) ^ E.beta) :=
        Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * ((r / R) ^ E.beta) ^ (1 / (2 : ℝ)) := by
        congr 1
        exact Real.sqrt_eq_rpow _
      _ = Real.sqrt 2 * (r / R) ^ (E.beta * (1 / (2 : ℝ))) := by
        rw [← Real.rpow_mul ht]
      _ = Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by ring_nf
  change (∫ ω, Aᶜ.indicator (fun ω => |qN ω - qM ω|) ω ∂D.π) ≤ _
  calc
    _ ≤ Real.sqrt (4 * C) * s * Real.sqrt (D.π.real Aᶜ) := hcs
    _ ≤ Real.sqrt (4 * C) * s * Real.sqrt (2 * (r / R) ^ E.beta) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfail)
        (mul_nonneg (Real.sqrt_nonneg _) hs)
    _ = _ := by rw [hsqrt]; ring







local instance aeFirstDefectNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance aeFirstDefectNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance aeFirstDefectOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance aeFirstDefectJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

theorem exists_integral_fair_cumulativeNativeCoarseResponse_sub_le_of_firstDefect_ae
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ E.beta))
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L)
    {M N : ℕ} (hMN : M ≤ N) (U : Rect) (x : Lattice)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hcutM : (M + 1 : ℝ) ≤ L * s ^ 2) (hcutN : (N + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hmR : U.m ≤ ⌊R⌋₊) (hnR : U.n ≤ ⌊R⌋₊)
    (hcircuit : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∫ a : Ω × GridOffset U,
        cumulativeNativeCoarseResponse D (actualOddFiniteField D E hradius)
          N a.1.2 U a.2 x ν (by linarith) P a.1.1 -
        cumulativeNativeCoarseResponse D (actualOddFiniteField D E hradius)
          M a.1.2 U a.2 x ν (by linarith) P a.1.1
        ∂(law D).prod (offsetLaw U)) ≤
        4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
          ((ComponentSigns.oddDF 1 : ℝ) * Cs *
            (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) +
        Real.sqrt (4 * (2 * (18 + 128 * C₀ * L ^ 2))) * s * Real.sqrt 2 *
          (r / R) ^ (E.beta / 2) := by
  let hfinite := actualOddFiniteField D E hradius
  have hν0 : 0 < ν := by linarith
  obtain ⟨C₀, hC₀, hbadSection⟩ :=
    exists_integral_cumulativeNativeCoarseResponse_abs_sub_compl_le_uniform_of_firstDefect_ae
      D E hradius hfirst hcross S L hL M N U x ν s hν hνs P
      hcutM hcutN hp hq hr hrR hmr hnr hmR hnR hcircuit
  let C := 2 * (18 + 128 * C₀ * L ^ 2)
  refine ⟨C₀, hC₀, ?_⟩
  let A : Set (Ω × GridOffset U) := {a |
    CumulativeCellConstantBetween D hfinite M N a.1.2 U a.2 x a.1.1}
  let c : (Ω × GridOffset U) → ℝ := fun a => cumulativeIntervalPhaseValue D hfinite M N
    a.1.2 (cellAnchor U a.2 x) a.1.1
  let J := potentialShearDatum P
  let qN : (Ω × GridOffset U) → ℝ := fun a =>
    cumulativeNativeCoarseResponse D hfinite N a.1.2 U a.2 x ν hν0 P a.1.1
  let qM : (Ω × GridOffset U) → ℝ := fun a =>
    cumulativeNativeCoarseResponse D hfinite M a.1.2 U a.2 x ν hν0 P a.1.1
  let old : (Ω × GridOffset U) → Datum2 →ₗ[ℝ] Datum2 := fun a => observableCoarse
    (cumulativeNormalizedPhaseObservable D hfinite M a.1.2) U ν hν0 a.2 x a.1.1
  let q : (Ω × GridOffset U) → ℝ := A.indicator
    (fun a => c a ^ 2 * inner ℝ J (old a J))
  have hA : MeasurableSet A := measurableSet_fairCellConstantBetween_initial
    D hfinite M N U x
  have hqN : Integrable qN ((law D).prod (offsetLaw U)) :=
    (memLp_fairCumulativeNativeCoarseResponse D hfinite N U x ν hν0 P 1).integrable
      (by norm_num)
  have hqM : Integrable qM ((law D).prod (offsetLaw U)) :=
    (memLp_fairCumulativeNativeCoarseResponse D hfinite M U x ν hν0 P 1).integrable
      (by norm_num)
  have hprotected := CumulativeChangingCellFairComparison.integral_fair_protective_cumulativeNormalized_twoCutoffs_sub_eq_quadratic_ae
    D E hcross S hfinite hMN U x ν hν0 P Cs hCs hsource
  have hgood : (∫ a, A.indicator (fun a => qN a - qM a) a
      ∂(law D).prod (offsetLaw U)) = ∫ a, q a ∂(law D).prod (offsetLaw U) := by
    simpa only [A, c, J, qN, qM, old, q,
      cumulativeNativeCoarseResponse_eq_observable] using hprotected.1
  have hgoodle : (∫ a, q a ∂(law D).prod (offsetLaw U)) ≤
      4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
        ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) := by
    simpa only [A, c, J, old, q] using hprotected.2.2
  have hsplit (a : Ω × GridOffset U) : qN a - qM a =
      A.indicator (fun a => qN a - qM a) a +
        Aᶜ.indicator (fun a => qN a - qM a) a := by
    by_cases ha : a ∈ A <;> simp [ha]
  have hdecomp : (∫ a, qN a - qM a ∂(law D).prod (offsetLaw U)) =
      (∫ a, q a ∂(law D).prod (offsetLaw U)) +
        ∫ a, Aᶜ.indicator (fun a => qN a - qM a) a
          ∂(law D).prod (offsetLaw U) := by
    calc
      _ = ∫ a, A.indicator (fun a => qN a - qM a) a +
          Aᶜ.indicator (fun a => qN a - qM a) a
          ∂(law D).prod (offsetLaw U) := integral_congr_ae (ae_of_all _ hsplit)
      _ = (∫ a, A.indicator (fun a => qN a - qM a) a
          ∂(law D).prod (offsetLaw U)) +
          ∫ a, Aᶜ.indicator (fun a => qN a - qM a) a
            ∂(law D).prod (offsetLaw U) :=
        integral_add ((hqN.sub hqM).indicator hA) ((hqN.sub hqM).indicator hA.compl)
      _ = _ := by rw [hgood]
  have hbadInt : Integrable (Aᶜ.indicator (fun a => qN a - qM a))
      ((law D).prod (offsetLaw U)) := (hqN.sub hqM).indicator hA.compl
  have habsInt : Integrable (Aᶜ.indicator (fun a => |qN a - qM a|))
      ((law D).prod (offsetLaw U)) := (hqN.sub hqM).abs.indicator hA.compl
  have hsigned : (∫ a, Aᶜ.indicator (fun a => qN a - qM a) a
      ∂(law D).prod (offsetLaw U)) ≤
      ∫ a, Aᶜ.indicator (fun a => |qN a - qM a|) a
        ∂(law D).prod (offsetLaw U) := by
    apply integral_mono hbadInt habsInt
    intro a
    by_cases ha : a ∈ Aᶜ
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
      exact le_abs_self _
    · simp only [Set.indicator_of_notMem ha, le_refl]
  have hbadFixed (σ : Phase) (θ : GridOffset U) :
      (∫ ω, Aᶜ.indicator (fun a => |qN a - qM a|) ((ω, σ), θ) ∂D.π) ≤
        Real.sqrt (4 * C) * s * Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by
    dsimp only [A, qN, qM, hfinite]
    exact hbadSection σ θ
  have hbad : (∫ a, Aᶜ.indicator (fun a => |qN a - qM a|) a
      ∂(law D).prod (offsetLaw U)) ≤
      Real.sqrt (4 * C) * s * Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by
    rw [integral_fair_initial_eq_offset_phase D U _ habsInt]
    calc
      _ ≤ ∫ _θ : GridOffset U, ∫ _σ : Phase,
          Real.sqrt (4 * C) * s * Real.sqrt 2 * (r / R) ^ (E.beta / 2)
          ∂phaseLaw ∂offsetLaw U := by
        apply integral_mono_of_nonneg
        · filter_upwards [] with θ
          exact integral_nonneg (fun σ => integral_nonneg (fun ω => by
            by_cases ha : ((ω, σ), θ) ∈ Aᶜ <;> simp [ha, abs_nonneg]))
        · exact integrable_const _
        · filter_upwards [] with θ
          have h := integral_mono_of_nonneg
            (μ := phaseLaw)
            (f := fun σ => ∫ ω, Aᶜ.indicator (fun a => |qN a - qM a|)
              ((ω, σ), θ) ∂D.π)
            (g := fun _ => Real.sqrt (4 * C) * s * Real.sqrt 2 *
              (r / R) ^ (E.beta / 2))
            (ae_of_all _ (fun σ => integral_nonneg (fun ω => by
              by_cases ha : ((ω, σ), θ) ∈ Aᶜ <;> simp [ha, abs_nonneg])))
            (integrable_const _)
            (ae_of_all _ (fun σ => hbadFixed σ θ))
          simpa using h
      _ = _ := by simp
  change (∫ a, qN a - qM a ∂(law D).prod (offsetLaw U)) ≤ _
  rw [hdecomp]
  exact add_le_add hgoodle (hsigned.trans hbad)





theorem exists_fairCelstart_dualCellEnergy_band_uniformFourthMoment_of_firstDefect_ae
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ E.beta))
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (L : ℝ) (hL : 0 ≤ L) {Ncut₀ Ncut : ℕ} (hMN : Ncut₀ ≤ Ncut)
    {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 1 ≤ ν) (t : ℝ)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
        hNcell ν (by linarith)))⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hcutM : (Ncut₀ + 1 : ℝ) ≤ L * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
        hNcell ν (by linarith))) ^ 2)
    (hcutN : (Ncut + 1 : ℝ) ≤ L * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
        hNcell ν (by linarith))) ^ 2)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : Ncell ≤ ⌊r⌋₊) (hnr : Ncell ≤ ⌊r⌋₊)
    (hmR : Ncell ≤ ⌊R⌋₊) (hnR : Ncell ≤ ⌊R⌋₊)
    (hcircuit : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (Ncut₀ + 1)) :
    let hfinite := actualOddFiniteField D E hradius
    let U := squareRect Ncell hNcell
    let M₀ := fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut₀) hNcell ν (by linarith)
    let s := meanCellInverseFlux M₀
    let P := datumDiagonalScale t (pair p p)
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∫ a, dualCellEnergy U
        (anchoredAugmentedCellFaceData
          (cumulativeAugmentedFaceField D hfinite Ncut) U a) ν (by linarith) P ∂law D) ≤
      meanCellDefect M₀ / 2 +
        (4 * ν⁻¹ * s⁻¹ * ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut))) +
        Real.sqrt (4 * (2 * (18 + 128 * C₀ * L ^ 2))) * s * Real.sqrt 2 *
          (r / R) ^ (E.beta / 2)) := by
  classical
  dsimp only
  let hfinite := actualOddFiniteField D E hradius
  let U := squareRect Ncell hNcell
  let G₀ := cumulativeAugmentedFaceField D hfinite Ncut₀
  let G₁ := cumulativeAugmentedFaceField D hfinite Ncut
  let M₀ := fairPhaseMeanCellMatrix D G₀ hNcell ν (by linarith)
  let s := meanCellInverseFlux M₀
  let P := datumDiagonalScale t (pair p p)
  have hν0 : 0 < ν := by linarith
  obtain ⟨hd₀, hq₀, hνs, hM₀⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D hfinite hreflect htrans hrev Ncut₀ hNcell ν hν0
  have hs : 0 < s := hν0.trans_le hνs
  have ht : t ≠ 0 := by
    intro ht
    subst t
    norm_num at hts
    have hpos : 0 < s⁻¹ := inv_pos.mpr hs
    change (0 : ℝ) = s at hts
    linarith
  have hPfst : ‖WithLp.fst P‖ ^ 2 = s⁻¹ := by
    rw [show WithLp.fst P = t • p from rfl, norm_smul, Real.norm_eq_abs,
      mul_pow, hp, mul_one, sq_abs]
    exact hts
  have hPsnd : ‖WithLp.snd P‖ ^ 2 = s := by
    rw [show WithLp.snd P = t⁻¹ • p from rfl, norm_smul, Real.norm_eq_abs,
      mul_pow, hp, mul_one, sq_abs, inv_pow]
    rw [hts, inv_inv]
  obtain ⟨C₀, hC₀, hinc⟩ :=
    exists_integral_fair_cumulativeNativeCoarseResponse_sub_le_of_firstDefect_ae
    D E hradius hfirst hcross S L hL hMN U 0 ν s hν hνs P
    (by simpa only [s, M₀, G₀] using hcutM)
    (by simpa only [s, M₀, G₀] using hcutN) hPfst.le hPsnd.le Cs hCs hsource
    hr hrR (by simpa only [U, squareRect] using hmr)
    (by simpa only [U, squareRect] using hnr)
    (by simpa only [U, squareRect] using hmR)
    (by simpa only [U, squareRect] using hnR) hcircuit
  have hqN : Integrable (fun a : Ω × GridOffset U => cumulativeNativeCoarseResponse
      D hfinite Ncut a.1.2 U a.2 0 ν hν0 P a.1.1) ((law D).prod (offsetLaw U)) :=
    (memLp_fairCumulativeNativeCoarseResponse D hfinite Ncut U 0 ν hν0 P 1).integrable
      (by norm_num)
  have hqM : Integrable (fun a : Ω × GridOffset U => cumulativeNativeCoarseResponse
      D hfinite Ncut₀ a.1.2 U a.2 0 ν hν0 P a.1.1) ((law D).prod (offsetLaw U)) :=
    (memLp_fairCumulativeNativeCoarseResponse D hfinite Ncut₀ U 0 ν hν0 P 1).integrable
      (by norm_num)
  rw [integral_sub hqN hqM] at hinc
  have hnew := integral_dualCellEnergy_add_two_eq_fairNativeResponse
    D hfinite Ncut hNcell ν hν0 ht p hp
  have holdResponse := integral_dualCellEnergy_add_two_eq_fairNativeResponse
    D hfinite Ncut₀ hNcell ν hν0 ht p hp
  dsimp only at hnew holdResponse
  have hold := integral_cumulativeNormalized_dualCellEnergy_eq_oldScaleEquatorResidual
    D hfinite hreflect htrans hrev Ncut₀ Ncut₀ hNcell hNcell ν hν0 t hts p hp
  dsimp only at hold
  have hsame : oldScaleEquatorResidual M₀ M₀ = meanCellDefect M₀ / 2 := by
    unfold oldScaleEquatorResidual oldScalePotential oldScaleFlux
    unfold meanCellDefect meanCellPressure
    rw [div_self hq₀.ne']
    ring
  have hE₀ : (∫ a, dualCellEnergy U (anchoredAugmentedCellFaceData G₀ U a)
      ν hν0 P ∂law D) = meanCellDefect M₀ / 2 := hold.trans hsame
  refine ⟨C₀, hC₀, ?_⟩
  simp only [hPfst] at hinc
  dsimp only [P, U, G₀, G₁, M₀, s] at hinc ⊢
  linarith

end SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair

end
