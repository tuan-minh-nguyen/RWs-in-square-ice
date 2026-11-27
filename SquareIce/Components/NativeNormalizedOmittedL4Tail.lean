/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.NativeNormalizedOmittedL2Tail

/-!
# Absolute `L⁴` tails of native normalized dyadic increments

The crossing-arm second-moment argument is strengthened at the level of the
actual normalized increments.  The increments vanish on their native
protective event; Cauchy--Schwarz on that event's complement converts the
explicit eighth capped-radius moment and the arm-supplied failure mass into a
fourth-moment bound.  The candidate-box loss is retained exactly.  Its
`2^(16*j)` growth and the failure bound's `2^((2-beta)*j)` decay give an
absolute `L⁴` tail for `18 < beta`.

This is a native component-band theorem.  It does not identify the increments
with a finite-range stream face or with `celmass2N4`.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open SquareIce Environment

namespace SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4

open Components InfiniteVolume ComponentBandBridge ComponentNormalized
open SquareIce.TorusLimit
open ActualCrossingArm

set_option maxHeartbeats 800000

noncomputable section

local instance nativeOmittedFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Every native normalized increment has an eighth moment by its uniform
same-scale geometric bound. -/
theorem memLp_normalizedIncrement_eight {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) :
    MemLp (normalizedIncrement B x) 8 D.π := by
  exact (memLp_normalizedValue B x 8).sub (memLp_normalizedValue B 0 8)

/-- The literal one-copy normalized increment in real `L⁴`. -/
noncomputable def normalizedIncrementLp4 {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) : Lp ℝ 4 D.π :=
  (memLp_normalizedIncrement_four B x).toLp (normalizedIncrement B x)

lemma coeFn_normalizedIncrementLp4 {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) :
    normalizedIncrementLp4 B x =ᵐ[D.π] normalizedIncrement B x := by
  exact MemLp.coeFn_toLp _

/-- The fourth power of the native L⁴ norm is the physical fourth
moment. -/
theorem norm_normalizedIncrementLp4_pow_four {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) :
    ‖normalizedIncrementLp4 B x‖ ^ 4 =
      ∫ ω, normalizedIncrement B x ω ^ 4 ∂D.π := by
  let f := normalizedIncrement B x
  let hf := memLp_normalizedIncrement_four B x
  change ‖hf.toLp f‖ ^ 4 = ∫ ω, f ω ^ 4 ∂D.π
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm
    (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  let I : ℝ := ∫ ω, ‖f ω‖ ^ 4 ∂D.π
  have hI : 0 ≤ I := integral_nonneg fun ω => by positivity
  have hr : 0 ≤ I ^ (4 : ℝ)⁻¹ := Real.rpow_nonneg hI _
  change (ENNReal.ofReal (I ^ (4 : ℝ)⁻¹)).toReal ^ 4 = ∫ ω, f ω ^ 4 ∂D.π
  rw [ENNReal.toReal_ofReal hr, ← Real.rpow_natCast, ← Real.rpow_mul hI]
  norm_num
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]

/-- A squared increment on the same protective event.  Applying the existing
failure-indicator estimate to its square produces the `L⁴`/`L⁸` bridge. -/
theorem integral_four_le_sqrt_integral_eight_mul_sqrt_measureReal_compl
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Δ : Ω → ℝ} (hΔ : MemLp Δ 8 μ) {G : Set Ω} (hG : MeasurableSet G)
    (hzero : ∀ ω ∈ G, Δ ω = 0) :
    (∫ ω, Δ ω ^ 4 ∂μ) ≤
      Real.sqrt (∫ ω, Δ ω ^ 8 ∂μ) * Real.sqrt (μ.real Gᶜ) := by
  let _ : ENNReal.HolderTriple (8 : ℝ≥0∞) 8 4 := ⟨by
    have h : (8 : ℝ≥0∞)⁻¹ = 2⁻¹ * 4⁻¹ := by
      calc
        (8 : ℝ≥0∞)⁻¹ = (4 * 2)⁻¹ := by norm_num
        _ = 4⁻¹ * 2⁻¹ := ENNReal.mul_inv (by norm_num) (by norm_num)
        _ = 2⁻¹ * 4⁻¹ := mul_comm _ _
    rw [h, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩
  have hsq : MemLp (fun ω => Δ ω ^ 2) 4 μ := by
    have h := hΔ.mul' hΔ (r := 4)
    simpa only [Pi.mul_apply, pow_two] using h
  have hbase := integral_sq_le_sqrt_integral_four_mul_sqrt_measureReal_compl
    hsq hG (fun ω hω => by simp [hzero ω hω])
  have heq4 : (fun ω => (Δ ω ^ 2) ^ 2) = fun ω => Δ ω ^ 4 := by
    funext ω
    ring
  have heq8 : (fun ω => (Δ ω ^ 2) ^ 4) = fun ω => Δ ω ^ 8 := by
    funext ω
    ring
  rw [heq4, heq8] at hbase
  exact hbase

/-- Quantitative protective-failure fourth-moment estimate for the actual
normalized increment. -/
theorem integral_normalizedIncrement_four_le_of_eighth_and_failure_bounds
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (x : Lattice) {G : Set Environment} (hG : MeasurableSet G)
    (hprotect : G ⊆ {ω | ShellConstantAt B x ω})
    {M q : ℝ} (hM : (∫ ω, normalizedIncrement B x ω ^ 8 ∂D.π) ≤ M)
    (hq : D.π.real Gᶜ ≤ q) :
    (∫ ω, normalizedIncrement B x ω ^ 4 ∂D.π) ≤
      Real.sqrt M * Real.sqrt q := by
  apply (integral_four_le_sqrt_integral_eight_mul_sqrt_measureReal_compl
    (memLp_normalizedIncrement_eight B x) hG
      (fun ω hω => normalizedIncrement_eq_zero_of_shellConstantAt B (hprotect hω))).trans
  exact mul_le_mul (Real.sqrt_le_sqrt hM) (Real.sqrt_le_sqrt hq)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Uniform eighth capped-radius moment at the crossing-arm exponent. -/
noncomputable def radiusEighthMoment (β : ℝ) : ℝ :=
  componentRadiusMomentBound (radiusTailPrefactor β) β 8

lemma radiusTailPrefactor_nonneg_l4 (β : ℝ) : 0 ≤ radiusTailPrefactor β := by
  unfold radiusTailPrefactor
  positivity

lemma radiusAllScalePrefactor_nonneg_l4 (β : ℝ) :
    0 ≤ radiusAllScalePrefactor β := by
  unfold radiusAllScalePrefactor
  exact add_nonneg (radiusTailPrefactor_nonneg_l4 β)
    (Real.rpow_nonneg (by norm_num) _)

lemma radiusEighthMoment_nonneg (β : ℝ) : 0 ≤ radiusEighthMoment β := by
  unfold radiusEighthMoment componentRadiusMomentBound
  have hsum : 0 ≤ ∑' n : ℕ,
      (radiusTailPrefactor β + (64 : ℝ) ^ β) * (2 : ℝ) ^ ((n + 1) * 8) *
        ((2 : ℝ) ^ n) ^ (-β) := by
    apply tsum_nonneg
    intro n
    exact mul_nonneg
      (mul_nonneg (radiusAllScalePrefactor_nonneg_l4 β) (by positivity))
      (Real.rpow_nonneg (by norm_num) _)
  linarith

private lemma actual_dyadic_candidateBox_side_eq_l4 (j : ℕ) :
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

private lemma actual_dyadic_candidateBox_card_eq_l4 (j : ℕ) :
    (2 * ⌈2 * dyadicScale j - 1⌉₊ + 1) ^ 2 = (2 ^ (j + 1) - 1) ^ 2 := by
  rw [actual_dyadic_candidateBox_side_eq_l4]

private lemma dyadicBoxCard_le_four_pow_l4 (j : ℕ) :
    ((((2 ^ (j + 1) - 1) ^ 2 : ℕ) : ℝ)) ≤ (4 : ℝ) ^ (j + 1) := by
  calc
    ((((2 ^ (j + 1) - 1) ^ 2 : ℕ) : ℝ)) ≤ (((2 ^ (j + 1)) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le _ _) 2
    _ = (4 : ℝ) ^ (j + 1) := by
      push_cast
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      ring

/-- Eighth-moment bound for the literal normalized dyadic increment.  The
candidate box is raised to its full eighth power. -/
theorem integral_dyadicIncrement_eight_le_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 8 < E.beta)
    (x : Lattice) (j : ℕ) :
    (∫ ω, dyadicIncrement D (actualOddFiniteField D E hradius) j x ω ^ 8 ∂D.π) ≤
      (2 : ℝ) ^ 8 * ((4 : ℝ) ^ (j + 1)) ^ 8 * radiusEighthMoment E.beta := by
  let hfinite := actualOddFiniteField D E hradius
  let B := AEActualBandData.dyadicBand D hfinite j
  have hM0 : 0 ≤ radiusEighthMoment E.beta := radiusEighthMoment_nonneg _
  have hM : ∀ (y : Lattice) (i : OddFaceIndex),
      i ∈ B.seedBoxCandidates y →
        (∫ ω, cappedComponentRadius i.1 (2 * B.scale) ω ^ (7 + 1) ∂D.π) ≤
          radiusEighthMoment E.beta := by
    intro y i _hi
    dsimp only [B]
    rw [AEActualBandData.dyadicBand_scale, two_mul_dyadicScale]
    simpa only [show 7 + 1 = 8 by decide, radiusEighthMoment] using
      (integral_cappedComponentRadius_pow_le_momentBound_of_large_tail
        i.1 i.2 (radiusTailPrefactor E.beta) E.beta
        (radiusTailPrefactor_nonneg_l4 _) 8 (by exact_mod_cast hβ)
        (componentRadiusTop_tail_of_crossingArmTails D E hradius i.1) j)
  have hscale : 0 ≤ B.scale := by
    change 0 ≤ dyadicScale j
    exact (dyadicScale_pos j).le
  have heighth := integral_abs_normalizedIncrement_pow_le_box_pow_mul
    B x 7 hscale hM0 hM
  have heq : (fun ω => |normalizedIncrement B x ω| ^ (7 + 1)) =
      (fun ω => normalizedIncrement B x ω ^ 8) := by
    funext ω
    rw [show 7 + 1 = 8 by decide, show 8 = 2 * 4 by norm_num,
      pow_mul, pow_mul, sq_abs]
  rw [heq] at heighth
  change (∫ ω, dyadicIncrement D hfinite j x ω ^ 8 ∂D.π) ≤ _
  dsimp only [B] at heighth
  rw [AEActualBandData.dyadicBand_scale, actual_dyadic_candidateBox_card_eq_l4] at heighth
  calc
    _ ≤ (2 : ℝ) ^ (7 + 1) *
        (((((2 ^ (j + 1) - 1) ^ 2 : ℕ) : ℝ))) ^ (7 + 1) *
          radiusEighthMoment E.beta := heighth
    _ ≤ (2 : ℝ) ^ 8 * ((4 : ℝ) ^ (j + 1)) ^ 8 * radiusEighthMoment E.beta := by
      norm_num only [show 7 + 1 = 8 by decide]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (dyadicBoxCard_le_four_pow_l4 j) 8)
          (by positivity)) hM0

/-- Fourth moment of the same increment, with both the eighth-radius budget
and the literal crossing-arm failure mass retained. -/
theorem integral_dyadicIncrement_four_le_sqrt_eighth_failure
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 8 < E.beta)
    (x : Lattice) (j : ℕ) :
    (∫ ω, dyadicIncrement D (actualOddFiniteField D E hradius) j x ω ^ 4 ∂D.π) ≤
      Real.sqrt ((2 : ℝ) ^ 8 * ((4 : ℝ) ^ (j + 1)) ^ 8 *
          radiusEighthMoment E.beta) *
        Real.sqrt ((2 * radiusAllScalePrefactor E.beta * (2 : ℝ) ^ E.beta) *
          (4 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (-E.beta)) ^ j) := by
  let B := AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) j
  exact integral_normalizedIncrement_four_le_of_eighth_and_failure_bounds
    B x (measurableSet_shellConstantAt B x) Subset.rfl
    (integral_dyadicIncrement_eight_le_of_crossingArmTails D E hradius hβ x j)
    (measureReal_dyadicShellConstantAt_compl_le D E hradius x j)


/-- The literal changing normalized dyadic increment in real `L⁴`. -/
noncomputable def dyadicIncrementLp4 (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x : Lattice) : Lp ℝ 4 D.π :=
  normalizedIncrementLp4 (AEActualBandData.dyadicBand D hfinite j) x

lemma coeFn_dyadicIncrementLp4 (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x : Lattice) :
    dyadicIncrementLp4 D hfinite j x =ᵐ[D.π]
      dyadicIncrement D hfinite j x := by
  exact coeFn_normalizedIncrementLp4 _ _

/-- Exact native fourth-moment identity for the changing-band family. -/
theorem norm_dyadicIncrementLp4_pow_four (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x : Lattice) :
    ‖dyadicIncrementLp4 D hfinite j x‖ ^ 4 =
      ∫ ω, dyadicIncrement D hfinite j x ω ^ 4 ∂D.π := by
  exact norm_normalizedIncrementLp4_pow_four _ _

private lemma le_eighthRoot_of_pow_four_le_sqrt {x P : ℝ}
    (hx : 0 ≤ x) (hP : 0 ≤ P) (h : x ^ 4 ≤ Real.sqrt P) :
    x ≤ P ^ ((1 : ℝ) / 8) := by
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have hexp : 0 ≤ (4 : ℝ)⁻¹ := by norm_num
  calc
    x = (x ^ 4) ^ (4 : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      norm_num
    _ ≤ (Real.sqrt P) ^ (4 : ℝ)⁻¹ :=
      Real.rpow_le_rpow hx4 h hexp
    _ = P ^ ((1 : ℝ) / 8) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hP]
      norm_num

private lemma eighth_failure_product (M K r : ℝ) (j : ℕ) :
    ((2 : ℝ) ^ 8 * ((4 : ℝ) ^ (j + 1)) ^ 8 * M) *
      (K * (4 : ℝ) ^ (j + 1) * r ^ j) =
    ((2 : ℝ) ^ 26 * M * K) * (((2 : ℝ) ^ 18 * r) ^ j) := by
  simp only [pow_succ (4 : ℝ) j, mul_pow]
  rw [show ((2 : ℝ) ^ 18) = 4 ^ 9 by norm_num]
  simp only [← pow_mul]
  ring

/-- Constant in the native `L⁴` geometric bound.  It is the eighth root of
the full stationary budget; no candidate-box or all-scale arm factor is
hidden. -/
noncomputable def dyadicIncrementFourthFactor (β : ℝ) : ℝ :=
  ((2 : ℝ) ^ 26 * radiusEighthMoment β *
    (2 * radiusAllScalePrefactor β * (2 : ℝ) ^ β)) ^ ((1 : ℝ) / 8)

/-- Rate in the native `L⁴` bound.  Algebraically it is
`2^((18-beta)/8)`. -/
noncomputable def dyadicIncrementFourthRate (β : ℝ) : ℝ :=
  ((2 : ℝ) ^ 18 * (2 : ℝ) ^ (-β)) ^ ((1 : ℝ) / 8)

lemma dyadicIncrementFourthFactor_nonneg (β : ℝ) :
    0 ≤ dyadicIncrementFourthFactor β := by
  unfold dyadicIncrementFourthFactor
  apply Real.rpow_nonneg
  exact mul_nonneg
    (mul_nonneg (by positivity) (radiusEighthMoment_nonneg _))
    (mul_nonneg
      (mul_nonneg (by norm_num) (radiusAllScalePrefactor_nonneg_l4 _))
      (Real.rpow_nonneg (by norm_num) _))

lemma dyadicIncrementFourthRate_nonneg (β : ℝ) :
    0 ≤ dyadicIncrementFourthRate β := by
  unfold dyadicIncrementFourthRate
  exact Real.rpow_nonneg (by positivity) _

/-- The arm exponent beats the complete candidate-box loss exactly when it
exceeds eighteen. -/
theorem dyadicIncrementFourthRate_lt_one {β : ℝ} (hβ : 18 < β) :
    dyadicIncrementFourthRate β < 1 := by
  have hq0 : 0 ≤ (2 : ℝ) ^ 18 * (2 : ℝ) ^ (-β) := by positivity
  have hq1 : (2 : ℝ) ^ 18 * (2 : ℝ) ^ (-β) < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1 : ℝ) < 2)
      (show 18 + -β < (0 : ℝ) by linarith)
    simpa only [← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_zero, Nat.cast_ofNat] using h
  exact Real.rpow_lt_one hq0 hq1 (by norm_num)

/-- Exact closed form of the geometric rate. -/
theorem dyadicIncrementFourthRate_eq_two_rpow (β : ℝ) :
    dyadicIncrementFourthRate β = (2 : ℝ) ^ ((18 - β) / 8) := by
  have hq : (2 : ℝ) ^ 18 * (2 : ℝ) ^ (-β) =
      (2 : ℝ) ^ (18 + -β) := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  unfold dyadicIncrementFourthRate
  rw [hq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- Pointwise native `L⁴` norm bound.  The displayed rate incorporates the
full eighth candidate-box power and the actual arm-tail exponent. -/
theorem norm_dyadicIncrementLp4_le_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 8 < E.beta)
    (x : Lattice) (j : ℕ) :
    ‖dyadicIncrementLp4 D (actualOddFiniteField D E hradius) j x‖ ≤
      dyadicIncrementFourthFactor E.beta * (dyadicIncrementFourthRate E.beta) ^ j := by
  let hfinite := actualOddFiniteField D E hradius
  let M : ℝ := (2 : ℝ) ^ 8 * ((4 : ℝ) ^ (j + 1)) ^ 8 * radiusEighthMoment E.beta
  let Q : ℝ := (2 * radiusAllScalePrefactor E.beta * (2 : ℝ) ^ E.beta) *
    (4 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (-E.beta)) ^ j
  let A : ℝ := (2 : ℝ) ^ 26 * radiusEighthMoment E.beta *
    (2 * radiusAllScalePrefactor E.beta * (2 : ℝ) ^ E.beta)
  let q : ℝ := (2 : ℝ) ^ 18 * (2 : ℝ) ^ (-E.beta)
  have hM0 : 0 ≤ M := by
    dsimp [M]
    exact mul_nonneg (by positivity) (radiusEighthMoment_nonneg _)
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg
      (mul_nonneg (by positivity) (radiusEighthMoment_nonneg _))
      (mul_nonneg
        (mul_nonneg (by norm_num) (radiusAllScalePrefactor_nonneg_l4 _))
        (Real.rpow_nonneg (by norm_num) _))
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hfour := integral_dyadicIncrement_four_le_sqrt_eighth_failure
    D E hradius hβ x j
  rw [← norm_dyadicIncrementLp4_pow_four] at hfour
  change ‖dyadicIncrementLp4 D hfinite j x‖ ^ 4 ≤
    Real.sqrt M * Real.sqrt Q at hfour
  rw [← Real.sqrt_mul hM0] at hfour
  have hprod : M * Q = A * q ^ j := by
    dsimp [M, Q, A, q]
    exact eighth_failure_product _ _ _ _
  rw [hprod] at hfour
  calc
    ‖dyadicIncrementLp4 D hfinite j x‖ ≤ (A * q ^ j) ^ ((1 : ℝ) / 8) :=
      le_eighthRoot_of_pow_four_le_sqrt (norm_nonneg _)
        (mul_nonneg hA0 (by positivity)) hfour
    _ = A ^ ((1 : ℝ) / 8) * (q ^ ((1 : ℝ) / 8)) ^ j := by
      rw [Real.mul_rpow hA0 (by positivity), ← Real.rpow_natCast_mul hq0 j,
        show (j : ℝ) * (1 / 8) = (1 / 8) * (j : ℝ) by ring,
        Real.rpow_mul_natCast hq0]
    _ = dyadicIncrementFourthFactor E.beta *
        (dyadicIncrementFourthRate E.beta) ^ j := rfl

/-- Absolute `L⁴` summability of the actual normalized dyadic increments. -/
theorem summable_norm_dyadicIncrementLp4_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (x : Lattice) :
    Summable (fun j => ‖dyadicIncrementLp4 D
      (actualOddFiniteField D E hradius) j x‖) := by
  have hβ8 : 8 < E.beta := by linarith
  have hmajor : Summable (fun j : ℕ => dyadicIncrementFourthFactor E.beta *
      (dyadicIncrementFourthRate E.beta) ^ j) :=
    (summable_geometric_of_lt_one (dyadicIncrementFourthRate_nonneg E.beta)
      (dyadicIncrementFourthRate_lt_one hβ)).mul_left _
  apply hmajor.of_nonneg_of_le
  · intro j
    exact norm_nonneg _
  · intro j
    exact norm_dyadicIncrementLp4_le_of_crossingArmTails D E hradius hβ8 x j

/-- The increments themselves converge absolutely in real `L⁴`. -/
theorem summable_dyadicIncrementLp4_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (x : Lattice) :
    Summable (fun j => dyadicIncrementLp4 D
      (actualOddFiniteField D E hradius) j x) := by
  exact (summable_norm_dyadicIncrementLp4_of_crossingArmTails
    D E hradius hβ x).of_norm

/-- Quantitative shifted-series bound for the native omitted-band `L⁴`
budget. -/
theorem summable_and_tsum_norm_dyadicIncrementLp4_tail_le_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (x : Lattice) (N : ℕ) :
    Summable (fun j => ‖dyadicIncrementLp4 D
        (actualOddFiniteField D E hradius) (N + j) x‖) ∧
      (∑' j, ‖dyadicIncrementLp4 D
        (actualOddFiniteField D E hradius) (N + j) x‖) ≤
      (dyadicIncrementFourthFactor E.beta *
        (dyadicIncrementFourthRate E.beta) ^ N) /
        (1 - dyadicIncrementFourthRate E.beta) := by
  have hβ8 : 8 < E.beta := by linarith
  let f := fun j => ‖dyadicIncrementLp4 D
    (actualOddFiniteField D E hradius) j x‖
  let A := dyadicIncrementFourthFactor E.beta
  let q := dyadicIncrementFourthRate E.beta
  have hq0 : 0 ≤ q := dyadicIncrementFourthRate_nonneg _
  have hq1 : q < 1 := dyadicIncrementFourthRate_lt_one hβ
  have hnorm := summable_norm_dyadicIncrementLp4_of_crossingArmTails
    D E hradius hβ x
  have hshift : Summable (fun j => f (N + j)) := by
    simpa only [f, Nat.add_comm] using
      (summable_nat_add_iff (f := f) N).2 hnorm
  have hmajor : Summable (fun j : ℕ => (A * q ^ N) * q ^ j) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hpoint : ∀ j, f (N + j) ≤ (A * q ^ N) * q ^ j := by
    intro j
    change ‖dyadicIncrementLp4 D (actualOddFiniteField D E hradius)
      (N + j) x‖ ≤ _
    calc
      _ ≤ A * q ^ (N + j) :=
        norm_dyadicIncrementLp4_le_of_crossingArmTails D E hradius hβ8 x (N + j)
      _ = (A * q ^ N) * q ^ j := by rw [pow_add]; ring
  refine ⟨hshift, ?_⟩
  calc
    (∑' j, ‖dyadicIncrementLp4 D (actualOddFiniteField D E hradius)
        (N + j) x‖) = ∑' j, f (N + j) := rfl
    _ ≤ ∑' j, (A * q ^ N) * q ^ j :=
      hshift.tsum_le_tsum hpoint hmajor
    _ = (A * q ^ N) * (1 - q)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ = (dyadicIncrementFourthFactor E.beta *
        (dyadicIncrementFourthRate E.beta) ^ N) /
        (1 - dyadicIncrementFourthRate E.beta) := by
      dsimp [A, q]
      ring

/-- The norm of the actual L⁴-space tail has the same explicit
geometric majorant. -/
theorem norm_tsum_dyadicIncrementLp4_tail_le_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (x : Lattice) (N : ℕ) :
    ‖∑' j, dyadicIncrementLp4 D (actualOddFiniteField D E hradius)
        (N + j) x‖ ≤
      (dyadicIncrementFourthFactor E.beta *
        (dyadicIncrementFourthRate E.beta) ^ N) /
        (1 - dyadicIncrementFourthRate E.beta) := by
  obtain ⟨hshift, hbound⟩ :=
    summable_and_tsum_norm_dyadicIncrementLp4_tail_le_of_crossingArmTails
      D E hradius hβ x N
  exact (norm_tsum_le_tsum_norm hshift).trans hbound

/-- The actual omitted `L⁴` tail tends to zero in the same source regime. -/
theorem tendsto_norm_tsum_dyadicIncrementLp4_tail_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (x : Lattice) :
    Tendsto (fun N => ‖∑' j, dyadicIncrementLp4 D
      (actualOddFiniteField D E hradius) (N + j) x‖) atTop (𝓝 0) := by
  let A := dyadicIncrementFourthFactor E.beta
  let q := dyadicIncrementFourthRate E.beta
  have hq0 : 0 ≤ q := dyadicIncrementFourthRate_nonneg _
  have hq1 : q < 1 := dyadicIncrementFourthRate_lt_one hβ
  have hmajor : Tendsto (fun N : ℕ => (A * q ^ N) / (1 - q)) atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul A
    have hd := hp.div_const (1 - q)
    simpa using hd
  apply squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hmajor
  exact norm_tsum_dyadicIncrementLp4_tail_le_of_crossingArmTails
    D E hradius hβ x N


/-- The three face directions occurring in the literal omitted-stream
operator, evaluated for the native normalized dyadic increment.  This is not
asserted to equal `celmass2N4`; it is the quantitative native quantity to
which a future finite-range dictionary may be applied. -/
noncomputable def nativeOmittedThreeFaceL4 (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (j : ℕ) : ℝ :=
  ‖dyadicIncrementLp4 D hfinite j (-step 1)‖ +
    ‖dyadicIncrementLp4 D hfinite j (-step 0)‖ +
    ‖dyadicIncrementLp4 D hfinite j (-(step 0 + step 1))‖

lemma nativeOmittedThreeFaceL4_nonneg (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (j : ℕ) :
    0 ≤ nativeOmittedThreeFaceL4 D hfinite j := by
  unfold nativeOmittedThreeFaceL4
  positivity

/-- The same geometric factor controls all three omitted directions. -/
theorem nativeOmittedThreeFaceL4_le_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 8 < E.beta) (j : ℕ) :
    nativeOmittedThreeFaceL4 D (actualOddFiniteField D E hradius) j ≤
      3 * dyadicIncrementFourthFactor E.beta * (dyadicIncrementFourthRate E.beta) ^ j := by
  unfold nativeOmittedThreeFaceL4
  have hy := norm_dyadicIncrementLp4_le_of_crossingArmTails D E hradius hβ (-step 1) j
  have hx := norm_dyadicIncrementLp4_le_of_crossingArmTails D E hradius hβ (-step 0) j
  have hd := norm_dyadicIncrementLp4_le_of_crossingArmTails D E hradius hβ
    (-(step 0 + step 1)) j
  nlinarith [norm_nonneg (dyadicIncrementLp4 D
    (actualOddFiniteField D E hradius) j (-step 1)),
    norm_nonneg (dyadicIncrementLp4 D
      (actualOddFiniteField D E hradius) j (-step 0)),
    norm_nonneg (dyadicIncrementLp4 D
      (actualOddFiniteField D E hradius) j (-(step 0 + step 1)))]

/-- Absolute summability of the native three-direction omitted amplitude. -/
theorem summable_nativeOmittedThreeFaceL4_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta) :
    Summable (fun j => nativeOmittedThreeFaceL4 D
      (actualOddFiniteField D E hradius) j) := by
  have hy := summable_norm_dyadicIncrementLp4_of_crossingArmTails
    D E hradius hβ (-step 1)
  have hx := summable_norm_dyadicIncrementLp4_of_crossingArmTails
    D E hradius hβ (-step 0)
  have hd := summable_norm_dyadicIncrementLp4_of_crossingArmTails
    D E hradius hβ (-(step 0 + step 1))
  simpa only [nativeOmittedThreeFaceL4, add_assoc] using hy.add (hx.add hd)

end
end SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4

#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.memLp_normalizedIncrement_eight
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.normalizedIncrementLp4
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.coeFn_normalizedIncrementLp4
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.norm_normalizedIncrementLp4_pow_four
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.integral_four_le_sqrt_integral_eight_mul_sqrt_measureReal_compl
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.integral_normalizedIncrement_four_le_of_eighth_and_failure_bounds
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.radiusEighthMoment
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.radiusTailPrefactor_nonneg_l4
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.radiusAllScalePrefactor_nonneg_l4
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.radiusEighthMoment_nonneg
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.integral_dyadicIncrement_eight_le_of_crossingArmTails
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.integral_dyadicIncrement_four_le_sqrt_eighth_failure
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.dyadicIncrementLp4
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.coeFn_dyadicIncrementLp4
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.norm_dyadicIncrementLp4_pow_four
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.dyadicIncrementFourthFactor
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.dyadicIncrementFourthRate
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.dyadicIncrementFourthFactor_nonneg
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.dyadicIncrementFourthRate_nonneg
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.dyadicIncrementFourthRate_lt_one
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.dyadicIncrementFourthRate_eq_two_rpow
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.norm_dyadicIncrementLp4_le_of_crossingArmTails
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.summable_norm_dyadicIncrementLp4_of_crossingArmTails
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.summable_dyadicIncrementLp4_of_crossingArmTails
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.summable_and_tsum_norm_dyadicIncrementLp4_tail_le_of_crossingArmTails
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.norm_tsum_dyadicIncrementLp4_tail_le_of_crossingArmTails
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.tendsto_norm_tsum_dyadicIncrementLp4_tail_of_crossingArmTails
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.nativeOmittedThreeFaceL4
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.nativeOmittedThreeFaceL4_nonneg
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.nativeOmittedThreeFaceL4_le_of_crossingArmTails
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.summable_nativeOmittedThreeFaceL4_of_crossingArmTails
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.memLp_normalizedIncrement_eight
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.normalizedIncrementLp4
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.coeFn_normalizedIncrementLp4
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.norm_normalizedIncrementLp4_pow_four
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.integral_four_le_sqrt_integral_eight_mul_sqrt_measureReal_compl
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.integral_normalizedIncrement_four_le_of_eighth_and_failure_bounds
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.radiusEighthMoment
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.radiusTailPrefactor_nonneg_l4
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.radiusAllScalePrefactor_nonneg_l4
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.radiusEighthMoment_nonneg
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.integral_dyadicIncrement_eight_le_of_crossingArmTails
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.integral_dyadicIncrement_four_le_sqrt_eighth_failure
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.dyadicIncrementLp4
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.coeFn_dyadicIncrementLp4
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.norm_dyadicIncrementLp4_pow_four
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.dyadicIncrementFourthFactor
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.dyadicIncrementFourthRate
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.dyadicIncrementFourthFactor_nonneg
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.dyadicIncrementFourthRate_nonneg
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.dyadicIncrementFourthRate_lt_one
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.dyadicIncrementFourthRate_eq_two_rpow
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.norm_dyadicIncrementLp4_le_of_crossingArmTails
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.summable_norm_dyadicIncrementLp4_of_crossingArmTails
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.summable_dyadicIncrementLp4_of_crossingArmTails
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.summable_and_tsum_norm_dyadicIncrementLp4_tail_le_of_crossingArmTails
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.norm_tsum_dyadicIncrementLp4_tail_le_of_crossingArmTails
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.tendsto_norm_tsum_dyadicIncrementLp4_tail_of_crossingArmTails
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.nativeOmittedThreeFaceL4
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.nativeOmittedThreeFaceL4_nonneg
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.nativeOmittedThreeFaceL4_le_of_crossingArmTails
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.summable_nativeOmittedThreeFaceL4_of_crossingArmTails
