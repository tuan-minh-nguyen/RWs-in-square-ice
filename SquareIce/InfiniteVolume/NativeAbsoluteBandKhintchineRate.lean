/-
Grouped physical-component Khintchine control of the literal cumulative band.

The native level-zero band is retained separately. Levels one through N are
identified with the exact (1,2^N] cylinder, so the existing common-component
Khintchine estimate applies without assigning independent signs to odd-face
marks or factoring the joint geometry law.
-/
import SquareIce.InfiniteVolume.NativeAbsoluteBandResponseRate
import SquareIce.Components.Moments.ActualNormalizedArbitraryBandMoments

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.NativeAbsoluteBandKhintchineRate

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.MassiveResponse
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.FullMassiveAssembly
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate.ResponseRate
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

open Classical

/-- A native summand trimmed both by an arbitrary radius interval and by its
full native dyadic level. -/
noncomputable def nativeNormalizedTrim (R L t : ℝ) (s : Finset OddFaceIndex)
    (x : Lattice) (ω : Environment) : ℝ :=
  ∑ i ∈ s, if RadiusActiveBetween R L i x ω then
    if RadiusActiveAt t i x ω then normalizedSummand i x ω else 0 else 0

/-- The exact arbitrary-interval cylinder is the sum of its trimmed native
bands. The decomposition is pointwise and uses the original signed marks. -/
theorem normalizedBandBetween_eq_sum_nativeNormalizedTrim {R L : ℝ} (hR : 1 ≤ R)
    (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) :
    normalizedBandBetween R L s x ω =
      ∑ j ∈ BandMoments.bandIndices R L,
        nativeNormalizedTrim R L (dyadicScale (j + 1)) s x ω := by
  classical
  unfold normalizedBandBetween nativeNormalizedTrim
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _hi
  let z : ℝ := (oddSpin (normalizedHeight ω) i.1 : ℝ)
  have hs : normalizedSummand i x ω = z * unsignedNormalizedSummand i x ω := by
    dsimp only [z]
    unfold normalizedSummand unsignedNormalizedSummand AEActualBandData.saturatedSummand
    ring
  have hb : (if RadiusActiveBetween R L i x ω then normalizedSummand i x ω else 0) =
      z * markedTermBetween R L i x ω := by
    by_cases ha : RadiusActiveBetween R L i x ω <;>
      simp [ha, hs, markedTermBetween]
  have ht (j : ℕ) :
      (if RadiusActiveBetween R L i x ω then
        if RadiusActiveAt (dyadicScale (j + 1)) i x ω then
          normalizedSummand i x ω else 0 else 0) =
        z * markedTermTrim R L (dyadicScale (j + 1)) i x ω := by
    by_cases hbetween : RadiusActiveBetween R L i x ω
    · by_cases ha : RadiusActiveAt (dyadicScale (j + 1)) i x ω <;>
        simp [hbetween, hs, markedTermTrim, markedTerm]
    · simp [hbetween, markedTermTrim]
  rw [hb, ← sum_markedTermTrim (R := R) (L := L) hR i x ω, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  exact (ht j).symm

/-- A trim at native level zero vanishes on the interval `(1,L]`. -/
theorem nativeNormalizedTrim_one_zero (L : ℝ) (s : Finset OddFaceIndex)
    (x : Lattice) (ω : Environment) :
    nativeNormalizedTrim 1 L (dyadicScale 0) s x ω = 0 := by
  classical
  unfold nativeNormalizedTrim
  apply Finset.sum_eq_zero
  intro i _hi
  by_cases hb : RadiusActiveBetween 1 L i x ω
  · have hn : ¬ RadiusActiveAt (dyadicScale 0) i x ω := by
      obtain ⟨hC, hp, hL, _hu⟩ := hb
      rintro ⟨_hC, _hp, _hl, hu⟩
      norm_num [dyadicScale] at hu
      linarith
    rw [if_pos hb, if_neg hn]
  · rw [if_neg hb]

/-- On positive levels beyond the upper dyadic cutoff, a trim by `(1,2^N]`
vanishes. -/
theorem nativeNormalizedTrim_one_pow_zero_of_lt {N n : ℕ} (hn : N < n)
    (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) :
    nativeNormalizedTrim 1 ((2 : ℝ) ^ N) (dyadicScale n) s x ω = 0 := by
  classical
  have hnpos : 0 < n := Nat.zero_lt_of_lt hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hNk : N < k + 1 := hn
  unfold nativeNormalizedTrim
  apply Finset.sum_eq_zero
  intro i _hi
  by_cases hb : RadiusActiveBetween 1 ((2 : ℝ) ^ N) i x ω
  · have hnactive : ¬ RadiusActiveAt (dyadicScale (k + 1)) i x ω := by
      obtain ⟨hC, hp, hl, hu⟩ := hb
      rintro ⟨_hC, _hp, hlow, _hupp⟩
      rw [dyadicScale_succ] at hlow
      have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ k := by
        apply pow_le_pow_right₀ (by norm_num)
        omega
      linarith
    rw [if_pos hb, if_neg hnactive]
  · rw [if_neg hb]

/-- The common finite cylinder contains the candidates of every full native
level `1,...,N`. No marks are identified or independently re-signed. -/
def cumulativeTailCylinder (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (x : Lattice) : Finset OddFaceIndex :=
  (Finset.range (N + 1)).biUnion fun n ↦
    (AEActualBandData.dyadicBand D hfinite n).seedBoxCandidates x

lemma dyadicCandidates_subset_cumulativeTailCylinder (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {N n : ℕ} (hn : n ≤ N) (x : Lattice) :
    (AEActualBandData.dyadicBand D hfinite n).seedBoxCandidates x ⊆
      cumulativeTailCylinder D hfinite N x := by
  intro i hi
  exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), hi⟩

/-- A full native level `1,...,N` is unchanged by trimming to `(1,2^N]`. -/
theorem nativeNormalizedTrim_one_pow_eq_of_mem {N n : ℕ}
    (hn : n ∈ Finset.Ico 1 (N + 1)) (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (x : Lattice) (ω : Environment) :
    nativeNormalizedTrim 1 ((2 : ℝ) ^ N) (dyadicScale n)
        (cumulativeTailCylinder D hfinite N x) x ω =
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω := by
  classical
  obtain ⟨hn1, hnN⟩ := Finset.mem_Ico.mp hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [← normalizedRadiusCylinder_eq_normalizedValue D hfinite (k + 1) _ x ω
    (dyadicCandidates_subset_cumulativeTailCylinder D hfinite
      (N := N) (n := k + 1) (by omega) x)]
  unfold nativeNormalizedTrim normalizedRadiusCylinder
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases ha : RadiusActiveAt (dyadicScale (k + 1)) i x ω
  · have ha' := ha
    obtain ⟨hC, hp, hl, hu⟩ := ha'
    have hb : RadiusActiveBetween 1 ((2 : ℝ) ^ N) i x ω := by
      refine ⟨hC, hp, ?_, ?_⟩
      · rw [dyadicScale_succ] at hl
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
      · rw [two_mul_dyadicScale] at hu
        exact hu.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [if_pos hb, if_pos ha]
  · by_cases hb : RadiusActiveBetween 1 ((2 : ℝ) ^ N) i x ω
    · rw [if_pos hb, if_neg ha]
    · rw [if_neg hb, if_neg ha]

/-- The intersecting generic bands below `2^N`, relabelled by native level,
are exactly the full levels `1,...,N`. -/
theorem bandIndices_one_pow_image_succ (N : ℕ) :
    (BandMoments.bandIndices 1 ((2 : ℝ) ^ N)).image Nat.succ =
      Finset.Ico 1 (N + 1) := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have hp := BandMoments.two_pow_lt_of_mem_bandIndices (R := 1)
      (L := (2 : ℝ) ^ N) (by norm_num) hj
    have hjN : j < N := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hp
    exact Finset.mem_Ico.mpr ⟨Nat.succ_pos _, by omega⟩
  · intro hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Ico.mp hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hkN : k < N := by omega
    let r : ℝ := (2 : ℝ) ^ (k + 1)
    have hL : (1 : ℝ) < (2 : ℝ) ^ N := by
      have h0 : (0 : ℕ) < N := by omega
      simpa using pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) h0
    have hdr : r ∈ BandMoments.dyadicInterval k := by
      by_cases hk : k = 0
      · subst k
        simp [r, BandMoments.mem_dyadicInterval_zero]
      · exact (BandMoments.mem_dyadicInterval_of_ne_zero hk).mpr ⟨
          pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self k), le_rfl⟩
    have hrL : r ≤ (2 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hr : r ∈ BandMoments.bandInterval 1 ((2 : ℝ) ^ N) := by
      refine ⟨?_, hrL⟩
      have h1 : (1 : ℝ) < (2 : ℝ) ^ (k + 1) := by
        calc
          (1 : ℝ) = (2 : ℝ) ^ 0 := by norm_num
          _ < (2 : ℝ) ^ (k + 1) := pow_lt_pow_right₀ (by norm_num) (Nat.succ_pos k)
      exact h1
    have hkmem : k ∈ BandMoments.bandIndices 1 ((2 : ℝ) ^ N) :=
      BandMoments.mem_bandIndices.mpr ⟨
        BandMoments.indexBound_of_mem_bandIndices hL hdr hrL, ⟨r, hdr, hr⟩⟩
    exact Finset.mem_image.mpr ⟨k, hkmem, rfl⟩

/-- **Literal cumulative-tail dictionary.** The part of the cumulative
one-copy field at levels `1,...,N` is exactly the native `(1,2^N]` cylinder. -/
theorem normalizedBandBetween_one_pow_eq_cumulative_tail (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (x : Lattice) (ω : Environment) :
    normalizedBandBetween 1 ((2 : ℝ) ^ N)
        (cumulativeTailCylinder D hfinite N x) x ω =
      ∑ n ∈ Finset.Ico 1 (N + 1),
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω := by
  classical
  calc
    normalizedBandBetween 1 ((2 : ℝ) ^ N)
        (cumulativeTailCylinder D hfinite N x) x ω =
        ∑ j ∈ BandMoments.bandIndices 1 ((2 : ℝ) ^ N),
          nativeNormalizedTrim 1 ((2 : ℝ) ^ N) (dyadicScale (j + 1))
            (cumulativeTailCylinder D hfinite N x) x ω :=
      normalizedBandBetween_eq_sum_nativeNormalizedTrim (by norm_num) _ _ _
    _ = ∑ n ∈ Finset.Ico 1 (N + 1),
        nativeNormalizedTrim 1 ((2 : ℝ) ^ N) (dyadicScale n)
          (cumulativeTailCylinder D hfinite N x) x ω := by
      conv_rhs => rw [← bandIndices_one_pow_image_succ N]
      rw [Finset.sum_image]
      intro a _ha b _hb hab
      exact Nat.succ.inj hab
    _ = ∑ n ∈ Finset.Ico 1 (N + 1),
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω := by
      apply Finset.sum_congr rfl
      intro n hn
      exact nativeNormalizedTrim_one_pow_eq_of_mem hn D hfinite x ω

/-- The arbitrary-band candidate cylinder is contained in the common cylinder
of all full native levels through `N`. -/
theorem intervalCylinder_subset_cumulativeTailCylinder (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (x : Lattice) :
    intervalCylinder D hfinite 1 ((2 : ℝ) ^ N) x ⊆
      cumulativeTailCylinder D hfinite N x := by
  intro i hi
  obtain ⟨j, hj, hi⟩ := Finset.mem_biUnion.mp hi
  have hp := BandMoments.two_pow_lt_of_mem_bandIndices (R := 1)
    (L := (2 : ℝ) ^ N) (by norm_num) hj
  have hjN : j < N := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hp
  exact dyadicCandidates_subset_cumulativeTailCylinder D hfinite
    (N := N) (n := j + 1) (by omega) x hi

/-- The existing arbitrary-band moment carrier computes exactly the native
cumulative tail. -/
theorem normalizedBandBetween_one_pow_eq_cumulative_tail_interval (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (x : Lattice) (ω : Environment) :
    normalizedBandBetween 1 ((2 : ℝ) ^ N)
        (intervalCylinder D hfinite 1 ((2 : ℝ) ^ N) x) x ω =
      ∑ n ∈ Finset.Ico 1 (N + 1),
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω := by
  rw [normalizedBandBetween_eq_of_subset D hfinite (by norm_num) x
    (intervalCylinder_subset_cumulativeTailCylinder D hfinite N x) ω]
  exact normalizedBandBetween_one_pow_eq_cumulative_tail D hfinite N x ω

/-- The full literal cumulative field is its nonzero-projection `(1,2^N]`
part plus the retained level-zero band. -/
theorem cumulativeOriginalNormalizedValue_eq_interval_add_zero (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (x : Lattice) (ω : Environment) :
    cumulativeOriginalNormalizedValue D hfinite N x ω =
      normalizedBandBetween 1 ((2 : ℝ) ^ N)
          (intervalCylinder D hfinite 1 ((2 : ℝ) ^ N) x) x ω +
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite 0) x ω := by
  unfold cumulativeOriginalNormalizedValue
  rw [Finset.sum_range_succ']
  congr 1
  rw [normalizedBandBetween_one_pow_eq_cumulative_tail_interval]
  simp only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [Nat.add_comm 1 k]

/-- The generic logarithmic band count at a dyadic cutoff is exactly `N+2`. -/
theorem bandJ_one_pow (N : ℕ) : BandMoments.bandJ 1 ((2 : ℝ) ^ N) = N + 2 := by
  unfold BandMoments.bandJ
  have hlog : Real.logb 2 ((2 : ℝ) ^ N / 1) = (N : ℝ) := by
    rw [div_one, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  rw [hlog, Nat.ceil_natCast]
  omega

/-- **Quadratic cumulative fourth moment.** Grouped physical-component
Khintchine replaces the crude quartic cutoff estimate by a quadratic one.
The level-zero envelope is retained exactly; E3, hfinite, hradius and hcross
remain the actual statistical premises. -/
theorem exists_cumulativeOriginalNormalizedValue_fourth_quadratic_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (N : ℕ) (x : Lattice),
      0 ≤ (∫ ω, cumulativeOriginalNormalizedValue D
        (actualOddFiniteField D E hradius) N x ω ^ 4 ∂D.π) ∧
      (∫ ω, cumulativeOriginalNormalizedValue D
        (actualOddFiniteField D E hradius) N x ω ^ 4 ∂D.π) ≤
        Cp * (N + 1 : ℝ) ^ 2 := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨Cp, hCp, hbound⟩ :=
    exists_uniform_normalizedBandBetween_moment_bound D E hradius hcross S 2 (by omega)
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

/-- Transport a quadratic cumulative original-law fourth-moment envelope to
absolute face energy on the augmented/offset carrier. -/
theorem integral_nativeOldBandFaceSqSq_le_of_quadratic_cumulative
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (Cp : ℝ)
    (hbound : ∀ (M : ℕ) (x : Lattice),
      (∫ ω, cumulativeOriginalNormalizedValue D hfinite M x ω ^ 4 ∂D.π) ≤
        Cp * (M + 1 : ℝ) ^ 2) :
    (∫ a, bandFaceSquareSum (nativeOldCellData D hfinite N U a) ^ 2
      ∂(law D).prod (offsetLaw U)) ≤
        (U.m * U.n : ℝ) ^ 2 * (Cp * (N + 1 : ℝ) ^ 2) := by
  apply integral_augmented_bandFaceSquareSum_sq_le_of_env_sections
    D U (cumulativeAugmentedFaceField D hfinite N) (Cp * (N + 1 : ℝ) ^ 2)
  intro σ θ f
  change (∫ ω, ((cumulativeNormalizedPhaseField D hfinite N).toFun σ ω
    (cellAnchor U θ 0 + ((f.1.val : ℤ), (f.2.val : ℤ)))) ^ 4 ∂D.π) ≤ _
  rw [integral_cumulativeNormalizedPhaseValue_four]
  exact hbound N _

/-- One constant gives quadratic absolute-face second-moment growth for the
old cell and a uniform bound for the successor cell. -/
theorem exists_nativeAbsoluteFaceSqSq_quadratic_bounds
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ N : ℕ,
      ((∫ a, bandFaceSquareSum (nativeOldCellData D
          (actualOddFiniteField D E hradius) N U a) ^ 2
        ∂(law D).prod (offsetLaw U)) ≤
          (U.m * U.n : ℝ) ^ 2 * (Cp * (N + 1 : ℝ) ^ 2)) ∧
      ((∫ a, bandFaceSquareSum (nativeNextBandCellData D
          (actualOddFiniteField D E hradius) N U a) ^ 2
        ∂(law D).prod (offsetLaw U)) ≤ (U.m * U.n : ℝ) ^ 2 * Cp) := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨Cold, hCold, hOld⟩ :=
    exists_cumulativeOriginalNormalizedValue_fourth_quadratic_bound
      D E hradius hcross S
  obtain ⟨Cnew, hCnew, hNew⟩ :=
    exists_uniform_originalEvenMoment_allLevels_bound D E hradius hcross S 2
  let Cp := Cold + Cnew
  have hCp : 0 < Cp := by dsimp only [Cp]; positivity
  refine ⟨Cp, hCp, fun N ↦ ⟨?_, ?_⟩⟩
  · calc
      (∫ a, bandFaceSquareSum (nativeOldCellData D hfinite N U a) ^ 2
        ∂(law D).prod (offsetLaw U)) ≤
          (U.m * U.n : ℝ) ^ 2 * (Cold * (N + 1 : ℝ) ^ 2) := by
        apply integral_nativeOldBandFaceSqSq_le_of_quadratic_cumulative
          D hfinite N U Cold
        intro M x
        exact (hOld M x).2
      _ ≤ (U.m * U.n : ℝ) ^ 2 * (Cp * (N + 1 : ℝ) ^ 2) := by
        dsimp only [Cp]
        have hle : Cold * (N + 1 : ℝ) ^ 2 ≤ (Cold + Cnew) * (N + 1 : ℝ) ^ 2 := by
          have hpow : 0 ≤ (N + 1 : ℝ) ^ 2 := by positivity
          nlinarith [mul_nonneg hCnew.le hpow]
        exact mul_le_mul_of_nonneg_left hle (by positivity)
  · apply (integral_nativeNextBandFaceSqSq_le_of_uniform D hfinite N U Cnew ?_).trans
      (mul_le_mul_of_nonneg_left (show Cnew ≤ Cp by dsimp only [Cp]; linarith) (by positivity))
    intro n x
    simpa only [show 2 * 2 = 4 by norm_num] using (hNew n x).2

/-- **Linear absolute-band response rate.** The complete old-minimizer
statistic grows at most linearly in the retained number of levels. This
strictly improves the preceding quadratic estimate without discarding the old
unscaled residual or any joint-history correlation. -/
theorem exists_cumulativeAbsoluteBandSecondMoment_linear_cutoff_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      cumulativeAbsoluteBandSecondMoment D (actualOddFiniteField D E hradius)
        N U ν hν Q ≤ C * (N + 1 : ℝ) := by
  let : IsProbabilityMeasure (offsetLaw U) := by
    unfold offsetLaw
    infer_instance
  let : IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by infer_instance
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨Cp, hCp, hbudgets⟩ := exists_nativeAbsoluteFaceSqSq_quadratic_bounds
    D E hradius hcross S U
  let mn : ℝ := (U.m * U.n : ℝ)
  let c0 := ‖WithLp.fst Q‖ ^ 2 + 2 * (ν⁻¹) ^ 2 * ‖WithLp.snd Q‖ ^ 2
  let c1 := 8 * (ν⁻¹) ^ 2 * ‖WithLp.fst Q‖ ^ 2
  let C := 1 + c0 * (1 + mn ^ 2 * Cp) + c1 * (mn ^ 2 * Cp)
  have hmn : 0 ≤ mn := by dsimp only [mn]; positivity
  have hc0 : 0 ≤ c0 := by dsimp only [c0]; positivity
  have hc1 : 0 ≤ c1 := by dsimp only [c1]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun N ↦ ?_⟩
  let μ := (law D).prod (offsetLaw U)
  let Snew : Ω × GridOffset U → ℝ := fun a ↦
    bandFaceSquareSum (nativeNextBandCellData D hfinite N U a)
  let Xold : ℝ := ∫ a, bandFaceSquareSum (nativeOldCellData D hfinite N U a) ^ 2 ∂μ
  let Xnew : ℝ := ∫ a, Snew a ^ 2 ∂μ
  have hb := hbudgets N
  have hOldSq : Xold ≤ mn ^ 2 * (Cp * (N + 1 : ℝ) ^ 2) := hb.1
  have hNewSq : Xnew ≤ mn ^ 2 * Cp := hb.2
  have hRold : 0 ≤ mn * Real.sqrt Cp * (N + 1 : ℝ) := by positivity
  have hRnew : 0 ≤ mn * Real.sqrt Cp := by positivity
  have hSqrtOld : Real.sqrt Xold ≤ mn * Real.sqrt Cp * (N + 1 : ℝ) := by
    apply (Real.sqrt_le_left hRold).2
    calc
      Xold ≤ mn ^ 2 * (Cp * (N + 1 : ℝ) ^ 2) := hOldSq
      _ = (mn * Real.sqrt Cp * (N + 1 : ℝ)) ^ 2 := by
        symm
        calc
          (mn * Real.sqrt Cp * (N + 1 : ℝ)) ^ 2 =
              mn ^ 2 * (Real.sqrt Cp) ^ 2 * (N + 1 : ℝ) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hCp.le]; ring
  have hSqrtNew : Real.sqrt Xnew ≤ mn * Real.sqrt Cp := by
    apply (Real.sqrt_le_left hRnew).2
    calc
      Xnew ≤ mn ^ 2 * Cp := hNewSq
      _ = (mn * Real.sqrt Cp) ^ 2 := by
        symm
        calc
          (mn * Real.sqrt Cp) ^ 2 = mn ^ 2 * (Real.sqrt Cp) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hCp.le]
  have hSnewInt : Integrable Snew μ := by
    dsimp only [Snew]
    rw [nativeNextBandCellData_eq_augmentedCellFaceData D hfinite N U]
    have h := integrable_bandFaceSquareSum_pow_comp (α := Ω × GridOffset U) (μ := μ)
      (nativeNextBandAugmentedField D hfinite N) U id measurable_id 1
    simpa only [pow_one, id_eq] using h
  have hNewSqInt : Integrable (fun a ↦ Snew a ^ 2) μ := by
    dsimp only [Snew]
    rw [nativeNextBandCellData_eq_augmentedCellFaceData D hfinite N U]
    exact integrable_bandFaceSquareSum_pow_comp
      (nativeNextBandAugmentedField D hfinite N) U id measurable_id 2
  have hFirst : (∫ a, Snew a ∂μ) ≤ 1 + mn ^ 2 * Cp := by
    calc
      (∫ a, Snew a ∂μ) ≤ ∫ a, (1 + Snew a ^ 2) ∂μ := by
        apply integral_mono hSnewInt ((integrable_const 1).add hNewSqInt)
        intro a
        change Snew a ≤ 1 + Snew a ^ 2
        nlinarith [sq_nonneg (Snew a - 1)]
      _ = 1 + Xnew := by
        rw [integral_add (integrable_const 1) hNewSqInt]
        simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        rfl
      _ ≤ 1 + mn ^ 2 * Cp := add_le_add (le_refl 1) hNewSq
  have hbase := cumulativeAbsoluteBandSecondMoment_le_faceBudgets
    D hfinite N U ν hν Q
  change cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q ≤
    c0 * (∫ a, Snew a ∂μ) + c1 * (Real.sqrt Xold * Real.sqrt Xnew) at hbase
  have hfactor : (mn * Real.sqrt Cp * (N + 1 : ℝ)) * (mn * Real.sqrt Cp) =
      mn ^ 2 * Cp * (N + 1 : ℝ) := by
    calc
      _ = mn ^ 2 * (Real.sqrt Cp) ^ 2 * (N + 1 : ℝ) := by ring
      _ = _ := by rw [Real.sq_sqrt hCp.le]
  calc
    cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q ≤
        c0 * (∫ a, Snew a ∂μ) + c1 * (Real.sqrt Xold * Real.sqrt Xnew) := hbase
    _ ≤ c0 * (1 + mn ^ 2 * Cp) + c1 *
        ((mn * Real.sqrt Cp * (N + 1 : ℝ)) * (mn * Real.sqrt Cp)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hFirst hc0
      · apply mul_le_mul_of_nonneg_left _ hc1
        exact mul_le_mul hSqrtOld hSqrtNew (Real.sqrt_nonneg _) hRold
    _ = c0 * (1 + mn ^ 2 * Cp) + c1 * (mn ^ 2 * Cp) * (N + 1 : ℝ) := by
      rw [hfactor]
      ring
    _ ≤ C * (N + 1 : ℝ) := by
      have hN : (1 : ℝ) ≤ (N + 1 : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
      have hleft : 0 ≤ c0 * (1 + mn ^ 2 * Cp) := by positivity
      calc
        c0 * (1 + mn ^ 2 * Cp) + c1 * (mn ^ 2 * Cp) * (N + 1 : ℝ) ≤
            (c0 * (1 + mn ^ 2 * Cp)) * (N + 1 : ℝ) +
              c1 * (mn ^ 2 * Cp) * (N + 1 : ℝ) := by
          apply add_le_add _ le_rfl
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hN hleft
        _ = (c0 * (1 + mn ^ 2 * Cp) + c1 * (mn ^ 2 * Cp)) * (N + 1 : ℝ) := by ring
        _ ≤ C * (N + 1 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp only [C]
          linarith

/-- The inverse-cube logarithmic cutoff weight adapted to the linear rate. -/
noncomputable def logThirdCutoffWeight (N : ℕ) : ℝ :=
  ((1 + Real.logb 2 ((2 : ℝ) ^ N)) ^ 3)⁻¹

@[simp] theorem logThirdCutoffWeight_nonneg (N : ℕ) : 0 ≤ logThirdCutoffWeight N := by
  have hlog : Real.logb 2 ((2 : ℝ) ^ N) = (N : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  rw [logThirdCutoffWeight, hlog]
  positivity

/-- Domination transfers weighted summability to a nonnegative channel. -/
theorem summable_logThirdWeighted_of_nonneg_le (f g : ℕ → ℝ) (C : ℝ)
    (hf : Summable (fun N ↦ logThirdCutoffWeight N * f N))
    (hg : ∀ N, 0 ≤ g N) (hgf : ∀ N, g N ≤ C * f N) :
    Summable (fun N ↦ logThirdCutoffWeight N * g N) := by
  apply Summable.of_nonneg_of_le
    (fun N ↦ mul_nonneg (logThirdCutoffWeight_nonneg N) (hg N)) _
    (hf.mul_left C)
  intro N
  calc
    logThirdCutoffWeight N * g N ≤ logThirdCutoffWeight N * (C * f N) :=
      mul_le_mul_of_nonneg_left (hgf N) (logThirdCutoffWeight_nonneg N)
    _ = C * (logThirdCutoffWeight N * f N) := by ring

/-- **Inverse-third-log summability of the complete absolute statistic.** This
is a stronger weight than the earlier inverse-fourth-log result because the
unweighted statistic now has only linear cutoff growth. -/
theorem summable_logThirdWeighted_cumulativeAbsoluteBandSecondMoment
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) :
    Summable (fun N : ℕ ↦ logThirdCutoffWeight N *
      cumulativeAbsoluteBandSecondMoment D (actualOddFiniteField D E hradius)
        N U ν hν Q) := by
  obtain ⟨C, hC, hbound⟩ := exists_cumulativeAbsoluteBandSecondMoment_linear_cutoff_bound
    D E hradius hcross S U ν hν Q
  have hlog (N : ℕ) : Real.logb 2 ((2 : ℝ) ^ N) = (N : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hnonneg (N : ℕ) : 0 ≤ logThirdCutoffWeight N *
      cumulativeAbsoluteBandSecondMoment D (actualOddFiniteField D E hradius)
        N U ν hν Q :=
    mul_nonneg (logThirdCutoffWeight_nonneg N) (absoluteBandSecondMoment_nonneg U _ _ _ ν hν Q)
  have hdom (N : ℕ) : logThirdCutoffWeight N *
      cumulativeAbsoluteBandSecondMoment D (actualOddFiniteField D E hradius)
        N U ν hν Q ≤ C * ((N + 1 : ℝ) ^ 2)⁻¹ := by
    calc
      _ ≤ logThirdCutoffWeight N * (C * (N + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbound N) (logThirdCutoffWeight_nonneg N)
      _ = C * ((N + 1 : ℝ) ^ 2)⁻¹ := by
        rw [logThirdCutoffWeight, hlog]
        have hn : (N + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hn]
        ring
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  have hshiftNat : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1).2 hbase
  have hshift : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hshiftNat
  exact Summable.of_nonneg_of_le hnonneg hdom (hshift.mul_left C)

/-- The weighted complete absolute statistic has an explicit zero limit. -/
theorem tendsto_logThirdWeighted_cumulativeAbsoluteBandSecondMoment
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) :
    Tendsto (fun N : ℕ ↦ logThirdCutoffWeight N *
      cumulativeAbsoluteBandSecondMoment D (actualOddFiniteField D E hradius)
        N U ν hν Q) atTop (𝓝 0) :=
  (summable_logThirdWeighted_cumulativeAbsoluteBandSecondMoment
    D E hradius hcross S U ν hν Q).tendsto_atTop_zero

/-- Complete old/new band forcing with every retained `hB` premise is
inverse-third-log summable on the actual augmented/offset history. -/
theorem summable_logThirdWeighted_cumulativeAugmentedSuccessor_bandForcing
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2)
    (hB : ∀ N : ℕ, Integrable (fun a ↦ localBandForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U))) :
    Summable (fun N : ℕ ↦ logThirdCutoffWeight N *
      bandForcingIntegral U (nativeOldCellData D (actualOddFiniteField D E hradius) N U)
        (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U)
        ((law D).prod (offsetLaw U)) ν hν Q) := by
  let hfinite := actualOddFiniteField D E hradius
  let f : ℕ → ℝ := fun N ↦ cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q
  let g : ℕ → ℝ := fun N ↦ bandForcingIntegral U (nativeOldCellData D hfinite N U)
    (nativeNextBandCellData D hfinite N U) ((law D).prod (offsetLaw U)) ν hν Q
  have hf : Summable (fun N ↦ logThirdCutoffWeight N * f N) := by
    simpa only [f, hfinite] using summable_logThirdWeighted_cumulativeAbsoluteBandSecondMoment
      D E hradius hcross S U ν hν Q
  apply summable_logThirdWeighted_of_nonneg_le f g (4 * (U.m * U.n : ℝ)) hf
  · intro N
    exact bandForcingIntegral_nonneg' U _ _ _ ν hν Q
  · intro N
    exact cumulativeAugmentedSuccessor_bandForcing_le_absoluteBandSecondMoment
      D hfinite N U ν hν Q (hB N) (integrable_native_absoluteBandMoment D hfinite N U ν hν Q)

/-- The old-potential `B_F` channel retains both `hB` and `hF`. -/
theorem summable_logThirdWeighted_cumulativeAugmentedSuccessor_bandPotentialForcing
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2)
    (hB : ∀ N : ℕ, Integrable (fun a ↦ localBandForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U)))
    (hF : ∀ N : ℕ, Integrable (fun a ↦ localBandPotentialForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U))) :
    Summable (fun N : ℕ ↦ logThirdCutoffWeight N *
      bandPotentialForcingIntegral U (nativeOldCellData D (actualOddFiniteField D E hradius) N U)
        (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U)
        ((law D).prod (offsetLaw U)) ν hν Q) := by
  let hfinite := actualOddFiniteField D E hradius
  let f : ℕ → ℝ := fun N ↦ cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q
  let g : ℕ → ℝ := fun N ↦ bandPotentialForcingIntegral U (nativeOldCellData D hfinite N U)
    (nativeNextBandCellData D hfinite N U) ((law D).prod (offsetLaw U)) ν hν Q
  have hf : Summable (fun N ↦ logThirdCutoffWeight N * f N) := by
    simpa only [f, hfinite] using summable_logThirdWeighted_cumulativeAbsoluteBandSecondMoment
      D E hradius hcross S U ν hν Q
  apply summable_logThirdWeighted_of_nonneg_le f g (4 * (U.m * U.n : ℝ)) hf
  · intro N
    exact bandPotentialForcingIntegral_nonneg' U _ _ _ ν hν Q
  · intro N
    have hA := integrable_native_absoluteBandMoment D hfinite N U ν hν Q
    exact (bandPotentialForcingIntegral_le_bandForcingIntegral
      U (nativeOldCellData D hfinite N U) (nativeNextBandCellData D hfinite N U)
      ((law D).prod (offsetLaw U)) ν hν Q (hB N) (hF N)).trans
      (cumulativeAugmentedSuccessor_bandForcing_le_absoluteBandSecondMoment
        D hfinite N U ν hν Q (hB N) hA)

/-- The normalized residual retains its literal `hR`, `hB` and `hF` inputs. -/
theorem summable_logThirdWeighted_cumulativeAugmentedSuccessor_normalizedResidual
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2)
    (hR : ∀ N : ℕ, Integrable (fun a ↦ ‖localResidual U ν hν
      (nativeNewCellData D (actualOddFiniteField D E hradius) N U a) Q -
      localResidual U ν hν (nativeOldCellData D (actualOddFiniteField D E hradius) N U a) Q‖ ^ 2)
      ((law D).prod (offsetLaw U)))
    (hB : ∀ N : ℕ, Integrable (fun a ↦ localBandForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U)))
    (hF : ∀ N : ℕ, Integrable (fun a ↦ localBandPotentialForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U))) :
    Summable (fun N : ℕ ↦ logThirdCutoffWeight N *
      normalizedResidualDifferenceIntegral U (nativeOldCellData D (actualOddFiniteField D E hradius) N U)
        (nativeNewCellData D (actualOddFiniteField D E hradius) N U)
        ((law D).prod (offsetLaw U)) ν hν Q) := by
  let hfinite := actualOddFiniteField D E hradius
  let f : ℕ → ℝ := fun N ↦ cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q
  let g : ℕ → ℝ := fun N ↦ normalizedResidualDifferenceIntegral U
    (nativeOldCellData D hfinite N U) (nativeNewCellData D hfinite N U)
    ((law D).prod (offsetLaw U)) ν hν Q
  have hf : Summable (fun N ↦ logThirdCutoffWeight N * f N) := by
    simpa only [f, hfinite] using summable_logThirdWeighted_cumulativeAbsoluteBandSecondMoment
      D E hradius hcross S U ν hν Q
  apply summable_logThirdWeighted_of_nonneg_le f g
    (16 * (U.m * U.n : ℝ) * (ν⁻¹) ^ 2) hf
  · intro N
    exact normalizedResidualDifferenceIntegral_nonneg' U _ _ _ ν hν Q
  · intro N
    exact cumulativeAugmentedSuccessor_normalizedResidualDifference_le_absoluteBandSecondMoment
      D hfinite N U ν hν Q (hR N) (hB N) (hF N)
      (integrable_native_absoluteBandMoment D hfinite N U ν hν Q)

/-- The local `F-R` channel retains its literal mixed-gradient `hD` input. -/
theorem summable_logThirdWeighted_cumulativeAugmentedSuccessor_dualResidual
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2)
    (hD : ∀ N : ℕ, Integrable (fun a ↦ ‖(localGradient U ν hν
      (nativeNewCellData D (actualOddFiniteField D E hradius) N U a) Q -
      localResidual U ν hν (nativeNewCellData D (actualOddFiniteField D E hradius) N U a) Q) -
      (localGradient U ν hν (nativeOldCellData D (actualOddFiniteField D E hradius) N U a) Q -
      localResidual U ν hν (nativeOldCellData D (actualOddFiniteField D E hradius) N U a) Q)‖ ^ 2)
      ((law D).prod (offsetLaw U)))
    (hB : ∀ N : ℕ, Integrable (fun a ↦ localBandForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U)))
    (hF : ∀ N : ℕ, Integrable (fun a ↦ localBandPotentialForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U))) :
    Summable (fun N : ℕ ↦ logThirdCutoffWeight N *
      dualResidualDifferenceIntegral U (nativeOldCellData D (actualOddFiniteField D E hradius) N U)
        (nativeNewCellData D (actualOddFiniteField D E hradius) N U)
        ((law D).prod (offsetLaw U)) ν hν Q) := by
  let hfinite := actualOddFiniteField D E hradius
  let f : ℕ → ℝ := fun N ↦ cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q
  let g : ℕ → ℝ := fun N ↦ dualResidualDifferenceIntegral U
    (nativeOldCellData D hfinite N U) (nativeNewCellData D hfinite N U)
    ((law D).prod (offsetLaw U)) ν hν Q
  have hf : Summable (fun N ↦ logThirdCutoffWeight N * f N) := by
    simpa only [f, hfinite] using summable_logThirdWeighted_cumulativeAbsoluteBandSecondMoment
      D E hradius hcross S U ν hν Q
  apply summable_logThirdWeighted_of_nonneg_le f g
    (40 * (U.m * U.n : ℝ) * (ν⁻¹) ^ 2) hf
  · intro N
    exact dualResidualDifferenceIntegral_nonneg' U _ _ _ ν hν Q
  · intro N
    exact cumulativeAugmentedSuccessor_dualResidualDifference_le_absoluteBandSecondMoment
      D hfinite N U ν hν Q (hD N) (hB N) (hF N)
      (integrable_native_absoluteBandMoment D hfinite N U ν hν Q)

/-- The massive-primal difference retains `hVi`, `hGi`, `hB`, `ν` and the
physical `2λ` coefficient in its dominating integral. -/
theorem summable_logThirdWeighted_cumulativeAugmentedSuccessor_massivePrimal
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) {lambda : ℝ} (hlambda : 0 ≤ lambda)
    (hVi : ∀ N : ℕ, Integrable (fun a ↦ Rect.vertexInner U
      (localPotential U ν hν (nativeNewCellData D (actualOddFiniteField D E hradius) N U a) Q -
       localPotential U ν hν (nativeOldCellData D (actualOddFiniteField D E hradius) N U a) Q).1
      (localPotential U ν hν (nativeNewCellData D (actualOddFiniteField D E hradius) N U a) Q -
       localPotential U ν hν (nativeOldCellData D (actualOddFiniteField D E hradius) N U a) Q).1)
      ((law D).prod (offsetLaw U)))
    (hGi : ∀ N : ℕ, Integrable (fun a ↦ ‖Rect.dirichletGradient U
      (localPotential U ν hν (nativeNewCellData D (actualOddFiniteField D E hradius) N U a) Q -
       localPotential U ν hν (nativeOldCellData D (actualOddFiniteField D E hradius) N U a) Q)‖ ^ 2)
      ((law D).prod (offsetLaw U)))
    (hB : ∀ N : ℕ, Integrable (fun a ↦ localBandForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U))) :
    Summable (fun N : ℕ ↦ logThirdCutoffWeight N *
      cellMassivePrimalDifferenceIntegral U
        (nativeOldCellData D (actualOddFiniteField D E hradius) N U)
        (nativeNewCellData D (actualOddFiniteField D E hradius) N U)
        ((law D).prod (offsetLaw U)) ν hν Q lambda) := by
  let hfinite := actualOddFiniteField D E hradius
  let f : ℕ → ℝ := fun N ↦ cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q
  let g : ℕ → ℝ := fun N ↦ cellMassivePrimalDifferenceIntegral U
    (nativeOldCellData D hfinite N U) (nativeNewCellData D hfinite N U)
    ((law D).prod (offsetLaw U)) ν hν Q lambda
  have hf : Summable (fun N ↦ logThirdCutoffWeight N * f N) := by
    simpa only [f, hfinite] using summable_logThirdWeighted_cumulativeAbsoluteBandSecondMoment
      D E hradius hcross S U ν hν Q
  apply summable_logThirdWeighted_of_nonneg_le f g
    ((2 * lambda * (U.m : ℝ) ^ 2 + ν) * (ν⁻¹) ^ 2 * (4 * (U.m * U.n : ℝ))) hf
  · intro N
    exact cellMassivePrimalDifferenceIntegral_nonneg' U _ _ _ ν hν Q hlambda
  · intro N
    simpa only [g, f, mul_assoc] using
      (cumulativeAugmentedSuccessor_massivePrimalDifference_le_absoluteBandSecondMoment
        D hfinite N U ν hν Q hlambda (hVi N) (hGi N) (hB N)
        (integrable_native_absoluteBandMoment D hfinite N U ν hν Q))

end

end SquareIce.InfiniteVolume.NativeAbsoluteBandKhintchineRate
