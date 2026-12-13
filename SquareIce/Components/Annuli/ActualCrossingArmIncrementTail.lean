import SquareIce.Components.Heights.ActualFullPlaneComponentStatistics
import SquareIce.Components.Radius.ComponentNormalizedProtectiveTail

set_option maxHeartbeats 800000

/-!
# Actual normalized increments from crossing-arm tails

This module joins the literal full-plane radius estimate to the native
protective-event estimate.  An active seed in a dyadic band belongs to the
literal component-radius tail at the band's lower endpoint.  Consequently the
complement of the full two-endpoint protective event is covered by finitely
many such tails at the two endpoint candidate boxes.

The dyadic fourth-moment box loss is retained.  With `A = 2*32^β + 64^β` and
`M` the existing capped-radius fourth-moment bound, the normalized increment
has second moment at most
`128 * sqrt M * sqrt (2*A*2^β) * (32*sqrt(2^(-β)))^j`.
The series is therefore summable when `10 < β`.  No uniform fourth-moment
hypothesis, independence, conditional-sign law, or circuit probability is
added.  The only premises are the supplied `CrossingArmTails` and the native
`ActualRadiusCircuitInterface`; neither the published DKKLM theorem nor
`qhtail` is claimed.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open SquareIce Environment

namespace SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm

open Components InfiniteVolume ComponentBandBridge ComponentNormalized
open SquareIce.TorusLimit

noncomputable section

/-- The prefactor obtained directly from the quadratic alternating-arm tail. -/
noncomputable def radiusTailPrefactor (β : ℝ) : ℝ := 2 * (32 : ℝ) ^ β

/-- The all-positive-scale prefactor, including the source regime below 64. -/
noncomputable def radiusAllScalePrefactor (β : ℝ) : ℝ :=
  radiusTailPrefactor β + (64 : ℝ) ^ β

/-- The existing uniform fourth capped-radius moment at the arm exponent. -/
noncomputable def radiusFourthMoment (β : ℝ) : ℝ :=
  componentRadiusMomentBound (radiusTailPrefactor β) β 4

/-- Constant in the actual normalized dyadic-increment second-moment bound. -/
noncomputable def dyadicIncrementSecondFactor (β : ℝ) : ℝ :=
  128 * Real.sqrt (radiusFourthMoment β) *
    Real.sqrt (2 * radiusAllScalePrefactor β * (2 : ℝ) ^ β)

/-- Geometric rate in the actual normalized dyadic-increment bound. -/
noncomputable def dyadicIncrementSecondRate (β : ℝ) : ℝ :=
  32 * Real.sqrt ((2 : ℝ) ^ (-β))

private lemma radiusTailPrefactor_nonneg (β : ℝ) : 0 ≤ radiusTailPrefactor β := by
  unfold radiusTailPrefactor
  positivity

private lemma radiusAllScalePrefactor_nonneg (β : ℝ) :
    0 ≤ radiusAllScalePrefactor β := by
  unfold radiusAllScalePrefactor
  exact add_nonneg (radiusTailPrefactor_nonneg β) (Real.rpow_nonneg (by norm_num) _)

private lemma radiusFourthMoment_nonneg {β : ℝ} :
    0 ≤ radiusFourthMoment β := by
  unfold radiusFourthMoment componentRadiusMomentBound
  have hsum : 0 ≤ ∑' n : ℕ,
      (radiusTailPrefactor β + (64 : ℝ) ^ β) * (2 : ℝ) ^ ((n + 1) * 4) *
        ((2 : ℝ) ^ n) ^ (-β) := by
    apply tsum_nonneg
    intro n
    exact mul_nonneg
      (mul_nonneg (radiusAllScalePrefactor_nonneg β) (by positivity))
      (Real.rpow_nonneg (by norm_num) _)
  linarith

/-- A positive-scale form of the actual arm-to-radius transport.  The small
scales use only the probability-one bound and the `64^β` loss. -/
private lemma componentRadiusTail_pos_of_crossingArmTails (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (seed : Lattice) (L : ℝ)
    (hL : 0 < L) :
    D.π (componentRadiusTail seed L) ≤
      ENNReal.ofReal (radiusAllScalePrefactor E.beta * L ^ (-E.beta)) := by
  by_cases h64 : 64 ≤ L
  · apply (componentRadiusTop_tail_of_crossingArmTails D E hradius seed L h64).trans
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg hL.le _)
  · have hL64 : L ≤ 64 := (lt_of_not_ge h64).le
    have hprob : D.π (componentRadiusTail seed L) ≤ 1 := by
      calc
        D.π (componentRadiusTail seed L) ≤ D.π Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    apply hprob.trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hbase : 1 ≤ (64 : ℝ) / L := (one_le_div hL).mpr hL64
    have hr : 1 ≤ ((64 : ℝ) / L) ^ E.beta := Real.one_le_rpow hbase E.beta_pos.le
    have hCpow : 0 ≤ (64 : ℝ) ^ E.beta := Real.rpow_nonneg (by norm_num) _
    have htailpow : 0 ≤ 2 * (32 : ℝ) ^ E.beta := by positivity
    calc
      (1 : ℝ) ≤ ((64 : ℝ) / L) ^ E.beta := hr
      _ = (64 : ℝ) ^ E.beta * L ^ (-E.beta) := by
        rw [Real.div_rpow (by norm_num) hL.le, Real.rpow_neg hL.le]
        simp only [div_eq_mul_inv]
      _ ≤ radiusAllScalePrefactor E.beta * L ^ (-E.beta) := by
        exact mul_le_mul_of_nonneg_right
          (by unfold radiusAllScalePrefactor radiusTailPrefactor; linarith)
          (Real.rpow_nonneg hL.le _)

private lemma measureReal_componentRadiusTail_le (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (seed : Lattice) (L : ℝ)
    (hL : 0 < L) :
    D.π.real (componentRadiusTail seed L) ≤
      radiusAllScalePrefactor E.beta * L ^ (-E.beta) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (componentRadiusTail_pos_of_crossingArmTails D E hradius seed L hL)
  change D.π.real (componentRadiusTail seed L) ≤ _ at h
  rwa [ENNReal.toReal_ofReal
    (mul_nonneg (radiusAllScalePrefactor_nonneg _) (Real.rpow_nonneg hL.le _))] at h

/-- A deliberately stronger, purely geometric quiet event.  It is used only
as a subset of the full protective event when estimating the latter's mass. -/
private def QuietAt {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) (ω : Environment) : Prop :=
  (∀ i ∈ B.seedBoxCandidates x, ¬ B.IsActiveAt i x ω) ∧
    (∀ i ∈ B.seedBoxCandidates 0, ¬ B.IsActiveAt i 0 ω)

private lemma quietAt_subset_shellConstantAt {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) :
    {ω | QuietAt B x ω} ⊆ {ω | ShellConstantAt B x ω} := by
  intro ω hω i hi
  rcases hi with hi | hi
  · exact (hω.1 i (B.mem_seedBoxCandidates_of_active hi) hi).elim
  · exact (hω.2 i (B.mem_seedBoxCandidates_of_active hi) hi).elim

private lemma mem_componentRadiusTail_of_isActiveAt {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {i : ι} {x : Lattice} {ω : Environment}
    (hi : B.IsActiveAt i x ω) :
    ω ∈ componentRadiusTail (B.seed i) B.scale := by
  obtain ⟨hC, _hp, hl, _hu⟩ := hi
  change ENNReal.ofReal B.scale < componentRadiusTop (normalizedHeight ω) (B.seed i)
  rw [componentRadiusTop_of_finite hC]
  have hr : 0 < dualRadius (normalizedHeight ω) (B.seed i) hC :=
    lt_of_lt_of_le zero_lt_one (one_le_dualRadius _ _ hC)
  exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hl

/-- Finite union of literal radius tails covering failure of the quiet event. -/
private def radiusCover {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) : Set Environment :=
  (⋃ i ∈ B.seedBoxCandidates x, componentRadiusTail (B.seed i) B.scale) ∪
    (⋃ i ∈ B.seedBoxCandidates 0, componentRadiusTail (B.seed i) B.scale)

private lemma shellConstantAt_compl_subset_radiusCover {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) :
    {ω | ShellConstantAt B x ω}ᶜ ⊆ radiusCover B x := by
  intro ω hω
  have hnquiet : ¬ QuietAt B x ω := fun hq => hω (quietAt_subset_shellConstantAt B x hq)
  by_cases hx : ∀ i ∈ B.seedBoxCandidates x, ¬ B.IsActiveAt i x ω
  · have hy : ¬ ∀ i ∈ B.seedBoxCandidates 0, ¬ B.IsActiveAt i 0 ω :=
      fun hy => hnquiet ⟨hx, hy⟩
    push Not at hy
    obtain ⟨i, hi, hactive⟩ := hy
    apply Set.mem_union_right
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
      ⟨hi, mem_componentRadiusTail_of_isActiveAt B hactive⟩⟩
  · push Not at hx
    obtain ⟨i, hi, hactive⟩ := hx
    apply Set.mem_union_left
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
      ⟨hi, mem_componentRadiusTail_of_isActiveAt B hactive⟩⟩

private lemma measureReal_shellConstantAt_compl_le (D : StationaryModel) {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hQ : ∀ i, D.π.real (componentRadiusTail (B.seed i) B.scale) ≤ Q) :
    D.π.real {ω | ShellConstantAt B x ω}ᶜ ≤
      2 * ((((2 * ⌈2 * B.scale - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ)) * Q := by
  let N : ℝ := (((2 * ⌈2 * B.scale - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ)
  have hbox (y : Lattice) : ((B.seedBoxCandidates y).card : ℝ) ≤ N := by
    dsimp only [N]
    exact_mod_cast B.card_seedBoxCandidates_le_box y
  have hleft : D.π.real (⋃ i ∈ B.seedBoxCandidates x,
      componentRadiusTail (B.seed i) B.scale) ≤
      ((B.seedBoxCandidates x).card : ℝ) * Q := by
    calc
      _ ≤ ∑ i ∈ B.seedBoxCandidates x,
          D.π.real (componentRadiusTail (B.seed i) B.scale) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ B.seedBoxCandidates x, Q :=
        Finset.sum_le_sum (fun i _hi => hQ i)
      _ = ((B.seedBoxCandidates x).card : ℝ) * Q := by simp
  have hzero : D.π.real (⋃ i ∈ B.seedBoxCandidates 0,
      componentRadiusTail (B.seed i) B.scale) ≤
      ((B.seedBoxCandidates 0).card : ℝ) * Q := by
    calc
      _ ≤ ∑ i ∈ B.seedBoxCandidates 0,
          D.π.real (componentRadiusTail (B.seed i) B.scale) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ B.seedBoxCandidates 0, Q :=
        Finset.sum_le_sum (fun i _hi => hQ i)
      _ = ((B.seedBoxCandidates 0).card : ℝ) * Q := by simp
  calc
    D.π.real {ω | ShellConstantAt B x ω}ᶜ ≤ D.π.real (radiusCover B x) :=
      measureReal_mono (shellConstantAt_compl_subset_radiusCover B x)
    _ ≤ D.π.real (⋃ i ∈ B.seedBoxCandidates x,
          componentRadiusTail (B.seed i) B.scale) +
        D.π.real (⋃ i ∈ B.seedBoxCandidates 0,
          componentRadiusTail (B.seed i) B.scale) := measureReal_union_le _ _
    _ ≤ ((B.seedBoxCandidates x).card : ℝ) * Q +
        ((B.seedBoxCandidates 0).card : ℝ) * Q := add_le_add hleft hzero
    _ ≤ N * Q + N * Q := add_le_add
      (mul_le_mul_of_nonneg_right (hbox x) hQ0)
      (mul_le_mul_of_nonneg_right (hbox 0) hQ0)
    _ = 2 * N * Q := by ring

private lemma actual_dyadic_candidateBox_side_eq (j : ℕ) :
    2 * ⌈2 * dyadicScale j - 1⌉₊ + 1 = 2 ^ (j + 1) - 1 := by
  rw [two_mul_dyadicScale]
  have hcast : (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) := by norm_num
  rw [hcast, Nat.ceil_sub_one, Nat.ceil_natCast]
  have hpos : 0 < 2 ^ j := pow_pos (by omega) _
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by
    calc
      2 ^ (j + 1) = 2 ^ j * 2 := pow_succ _ _
      _ = 2 * 2 ^ j := Nat.mul_comm _ _
  omega

private lemma actual_dyadic_candidateBox_card_eq (j : ℕ) :
    (2 * ⌈2 * dyadicScale j - 1⌉₊ + 1) ^ 2 = (2 ^ (j + 1) - 1) ^ 2 := by
  rw [actual_dyadic_candidateBox_side_eq]

private lemma dyadicBoxCard_le_four_pow (j : ℕ) :
    ((((2 ^ (j + 1) - 1) ^ 2 : ℕ) : ℝ)) ≤ (4 : ℝ) ^ (j + 1) := by
  calc
    ((((2 ^ (j + 1) - 1) ^ 2 : ℕ) : ℝ)) ≤ (((2 ^ (j + 1)) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le _ _) 2
    _ = (4 : ℝ) ^ (j + 1) := by
      push_cast
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      ring

private lemma dyadicScale_neg_rpow (β : ℝ) (j : ℕ) :
    (dyadicScale j) ^ (-β) = (2 : ℝ) ^ β * ((2 : ℝ) ^ (-β)) ^ j := by
  unfold dyadicScale
  rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j) (by norm_num : (0 : ℝ) ≤ 2)]
  have hj : ((2 : ℝ) ^ j) ^ (-β) = ((2 : ℝ) ^ (-β)) ^ j := by
    calc
      ((2 : ℝ) ^ j) ^ (-β) = (2 : ℝ) ^ ((j : ℝ) * (-β)) :=
        (Real.rpow_natCast_mul (by norm_num) j (-β)).symm
      _ = (2 : ℝ) ^ ((-β) * (j : ℝ)) := by rw [mul_comm]
      _ = ((2 : ℝ) ^ (-β)) ^ j := Real.rpow_mul_natCast (by norm_num) (-β) j
  have htwo : (2 : ℝ) ^ (-β) = ((2 : ℝ) ^ β)⁻¹ := Real.rpow_neg (by norm_num) β
  nth_rewrite 1 [htwo]
  rw [hj, div_eq_mul_inv, inv_inv]
  ring

/-- Explicit failure-mass bound for the full native two-endpoint protective
event, obtained from the actual crossing-arm/radius input. -/
theorem measureReal_dyadicShellConstantAt_compl_le (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (x : Lattice) (j : ℕ) :
    D.π.real {ω | ShellConstantAt
      (AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) j) x ω}ᶜ ≤
      (2 * radiusAllScalePrefactor E.beta * (2 : ℝ) ^ E.beta) *
        (4 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (-E.beta)) ^ j := by
  let B := AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) j
  have hQ : ∀ i, D.π.real (componentRadiusTail (B.seed i) B.scale) ≤
      radiusAllScalePrefactor E.beta * B.scale ^ (-E.beta) := by
    intro i
    exact measureReal_componentRadiusTail_le D E hradius (B.seed i) B.scale
      (by dsimp [B]; exact dyadicScale_pos j)
  have hbase := measureReal_shellConstantAt_compl_le D B x
    (radiusAllScalePrefactor E.beta * B.scale ^ (-E.beta))
    (mul_nonneg (radiusAllScalePrefactor_nonneg _) (Real.rpow_nonneg (dyadicScale_pos j).le _))
    hQ
  have hB : ((((2 * ⌈2 * B.scale - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ)) ≤ (4 : ℝ) ^ (j + 1) := by
    dsimp only [B]
    rw [AEActualBandData.dyadicBand_scale, actual_dyadic_candidateBox_card_eq]
    exact dyadicBoxCard_le_four_pow j
  change D.π.real {ω | ShellConstantAt B x ω}ᶜ ≤ _
  calc
    _ ≤ 2 * ((((2 * ⌈2 * B.scale - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ)) *
        (radiusAllScalePrefactor E.beta * B.scale ^ (-E.beta)) := hbase
    _ ≤ 2 * (4 : ℝ) ^ (j + 1) *
        (radiusAllScalePrefactor E.beta * B.scale ^ (-E.beta)) := by
      gcongr
      exact mul_nonneg (radiusAllScalePrefactor_nonneg _) (Real.rpow_nonneg (dyadicScale_pos j).le _)
    _ = (2 * radiusAllScalePrefactor E.beta * (2 : ℝ) ^ E.beta) *
        (4 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (-E.beta)) ^ j := by
      change 2 * (4 : ℝ) ^ (j + 1) *
        (radiusAllScalePrefactor E.beta * dyadicScale j ^ (-E.beta)) = _
      rw [dyadicScale_neg_rpow]
      ring

/-- Fourth-moment bound for the literal normalized dyadic increment, with the
actual candidate-box loss and the arm-supplied radius moment explicit. -/
theorem integral_dyadicIncrement_four_le_of_crossingArmTails (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 4 < E.beta)
    (x : Lattice) (j : ℕ) :
    (∫ ω, dyadicIncrement D (actualOddFiniteField D E hradius) j x ω ^ 4 ∂D.π) ≤
      16 * ((4 : ℝ) ^ (j + 1)) ^ 4 * radiusFourthMoment E.beta := by
  let hfinite := actualOddFiniteField D E hradius
  have hM0 : 0 ≤ radiusFourthMoment E.beta := radiusFourthMoment_nonneg
  have hM : ∀ (y : Lattice) (i : OddFaceIndex),
      i ∈ (AEActualBandData.dyadicBand D hfinite j).seedBoxCandidates y →
        (∫ ω, cappedComponentRadius i.1
          (2 * (AEActualBandData.dyadicBand D hfinite j).scale) ω ^ 4 ∂D.π) ≤
            radiusFourthMoment E.beta := by
    intro y i _hi
    rw [AEActualBandData.dyadicBand_scale, two_mul_dyadicScale]
    exact integral_cappedComponentRadius_pow_le_momentBound_of_large_tail
      i.1 i.2 (radiusTailPrefactor E.beta) E.beta (radiusTailPrefactor_nonneg _)
      4 (by exact_mod_cast hβ)
      (componentRadiusTop_tail_of_crossingArmTails D E hradius i.1) j
  have hfour := integral_dyadicIncrement_four_le_box_pow_mul D hfinite x j hM0 hM
  change (∫ ω, dyadicIncrement D hfinite j x ω ^ 4 ∂D.π) ≤ _
  rw [AEActualBandData.dyadicBand_scale, actual_dyadic_candidateBox_card_eq] at hfour
  calc
    _ ≤ 16 * (((((2 ^ (j + 1) - 1) ^ 2 : ℕ) : ℝ))) ^ 4 *
        radiusFourthMoment E.beta := by norm_num at hfour ⊢; exact hfour
    _ ≤ 16 * ((4 : ℝ) ^ (j + 1)) ^ 4 * radiusFourthMoment E.beta := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (dyadicBoxCard_le_four_pow j) 4) (by norm_num)) hM0


private lemma fourth_prefactor_eq (j : ℕ) :
    (16 : ℝ) * ((4 : ℝ) ^ (j + 1)) ^ 4 = ((4 : ℝ) ^ (2 * j + 3)) ^ 2 := by
  calc
    (16 : ℝ) * ((4 : ℝ) ^ (j + 1)) ^ 4 = (4 : ℝ) ^ 2 * (4 : ℝ) ^ ((j + 1) * 4) := by
      rw [pow_mul]
      norm_num
    _ = (4 : ℝ) ^ (2 + (j + 1) * 4) := (pow_add _ _ _).symm
    _ = (4 : ℝ) ^ ((2 * j + 3) * 2) := by congr 1; ring
    _ = ((4 : ℝ) ^ (2 * j + 3)) ^ 2 := pow_mul _ _ _

private lemma fourth_and_two_pow (j : ℕ) :
    (4 : ℝ) ^ (2 * j + 3) * (2 : ℝ) ^ (j + 1) = 128 * (32 : ℝ) ^ j := by
  rw [pow_add, pow_add, pow_mul]
  norm_num
  rw [show (32 : ℝ) = 2 * 16 by norm_num, mul_pow]
  ring

private lemma sqrt_nat_pow {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    Real.sqrt (r ^ j) = (Real.sqrt r) ^ j := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr]
  congr 1
  ring

private lemma sqrt_failure_product {K r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) (j : ℕ) :
    Real.sqrt (K * (4 : ℝ) ^ (j + 1) * r ^ j) =
      Real.sqrt K * (2 : ℝ) ^ (j + 1) * (Real.sqrt r) ^ j := by
  have h4 : (4 : ℝ) ^ (j + 1) = ((2 : ℝ) ^ (j + 1)) ^ 2 := by
    calc
      (4 : ℝ) ^ (j + 1) = (2 * 2 : ℝ) ^ (j + 1) := by norm_num
      _ = (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (j + 1) := mul_pow _ _ _
      _ = ((2 : ℝ) ^ (j + 1)) ^ 2 := (pow_two _).symm
  rw [Real.sqrt_mul (mul_nonneg hK (by positivity)), Real.sqrt_mul hK, h4,
    Real.sqrt_sq (by positivity), sqrt_nat_pow hr]

/-- The actual second-moment tail for literal one-copy normalized dyadic
increments.  Both the radius moment and all candidate-box factors are explicit. -/
theorem integral_dyadicIncrement_sq_le_of_crossingArmTails (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 4 < E.beta)
    (x : Lattice) (j : ℕ) :
    (∫ ω, dyadicIncrement D (actualOddFiniteField D E hradius) j x ω ^ 2 ∂D.π) ≤
      dyadicIncrementSecondFactor E.beta * (dyadicIncrementSecondRate E.beta) ^ j := by
  let hfinite := actualOddFiniteField D E hradius
  let B := AEActualBandData.dyadicBand D hfinite j
  let M := radiusFourthMoment E.beta
  let K := 2 * radiusAllScalePrefactor E.beta * (2 : ℝ) ^ E.beta
  let r := (2 : ℝ) ^ (-E.beta)
  have hM0 : 0 ≤ M := radiusFourthMoment_nonneg
  have hK0 : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg
      (mul_nonneg (by norm_num) (radiusAllScalePrefactor_nonneg _))
      (Real.rpow_nonneg (by norm_num) _)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hsecond :
      (∫ ω, dyadicIncrement D hfinite j x ω ^ 2 ∂D.π) ≤
        Real.sqrt (16 * ((4 : ℝ) ^ (j + 1)) ^ 4 * M) *
          Real.sqrt (K * (4 : ℝ) ^ (j + 1) * r ^ j) := by
    exact integral_normalizedIncrement_sq_le_of_bounds B x
      (measurableSet_shellConstantAt B x) (fun _ h => h)
      (integral_dyadicIncrement_four_le_of_crossingArmTails D E hradius hβ x j)
      (measureReal_dyadicShellConstantAt_compl_le D E hradius x j)
  have hsqrtFour : Real.sqrt (16 * ((4 : ℝ) ^ (j + 1)) ^ 4 * M) =
      (4 : ℝ) ^ (2 * j + 3) * Real.sqrt M := by
    rw [fourth_prefactor_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsqrtFailure : Real.sqrt (K * (4 : ℝ) ^ (j + 1) * r ^ j) =
      Real.sqrt K * (2 : ℝ) ^ (j + 1) * (Real.sqrt r) ^ j :=
    sqrt_failure_product hK0 hr0 j
  change (∫ ω, dyadicIncrement D hfinite j x ω ^ 2 ∂D.π) ≤ _
  calc
    _ ≤ Real.sqrt (16 * ((4 : ℝ) ^ (j + 1)) ^ 4 * M) *
        Real.sqrt (K * (4 : ℝ) ^ (j + 1) * r ^ j) := hsecond
    _ = ((4 : ℝ) ^ (2 * j + 3) * Real.sqrt M) *
        (Real.sqrt K * (2 : ℝ) ^ (j + 1) * (Real.sqrt r) ^ j) := by
      rw [hsqrtFour, hsqrtFailure]
    _ = ((4 : ℝ) ^ (2 * j + 3) * (2 : ℝ) ^ (j + 1)) *
        Real.sqrt M * Real.sqrt K * (Real.sqrt r) ^ j := by ring
    _ = (128 * (32 : ℝ) ^ j) * Real.sqrt M * Real.sqrt K * (Real.sqrt r) ^ j := by
      rw [fourth_and_two_pow]
    _ = dyadicIncrementSecondFactor E.beta * (dyadicIncrementSecondRate E.beta) ^ j := by
      unfold dyadicIncrementSecondFactor dyadicIncrementSecondRate
      dsimp [K, M, r]
      rw [mul_pow]
      ring

private lemma dyadicIncrementSecondRate_pos_parts (β : ℝ) :
    0 ≤ dyadicIncrementSecondRate β := by
  unfold dyadicIncrementSecondRate
  positivity

private lemma dyadicIncrementSecondRate_lt_one {β : ℝ} (hβ : 10 < β) :
    dyadicIncrementSecondRate β < 1 := by
  have hr : (2 : ℝ) ^ (-β) < (1 / 1024 : ℝ) := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show -β < (-10 : ℝ) by linarith)
    norm_num at h ⊢
    exact h
  have hs : Real.sqrt ((2 : ℝ) ^ (-β)) < (1 / 32 : ℝ) := by
    rw [Real.sqrt_lt (Real.rpow_nonneg (by norm_num) _) (by norm_num)]
    convert hr using 1
    norm_num
  unfold dyadicIncrementSecondRate
  linarith

/-- **Actual dyadic increment summability.**  A supplied crossing-arm law and
native radius/circuit interface give a summable sequence of second moments of
the literal normalized height increments whenever `10 < E.beta`. -/
theorem summable_integral_dyadicIncrement_sq_of_crossingArmTails (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (x : Lattice) :
    Summable (fun j => ∫ ω,
      dyadicIncrement D (actualOddFiniteField D E hradius) j x ω ^ 2 ∂D.π) := by
  have hβ4 : 4 < E.beta := by linarith
  have hfactor : 0 ≤ dyadicIncrementSecondFactor E.beta := by
    unfold dyadicIncrementSecondFactor
    positivity
  have hsum : Summable (fun j : ℕ => dyadicIncrementSecondFactor E.beta *
      (dyadicIncrementSecondRate E.beta) ^ j) :=
    (summable_geometric_of_lt_one (dyadicIncrementSecondRate_pos_parts E.beta)
      (dyadicIncrementSecondRate_lt_one hβ)).mul_left _
  apply Summable.of_nonneg_of_le (g := fun j => ∫ ω,
    dyadicIncrement D (actualOddFiniteField D E hradius) j x ω ^ 2 ∂D.π)
    (fun j => integral_nonneg (fun ω => sq_nonneg _)) _ hsum
  intro j
  exact integral_dyadicIncrement_sq_le_of_crossingArmTails D E hradius hβ4 x j

end

end SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
