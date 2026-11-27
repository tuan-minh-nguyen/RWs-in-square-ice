/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeCelmass2N4Bridge
import SquareIce.InfiniteVolume.NativeN2DyadicBudget

/-!
# Explicit native fourth-moment budget at a common dyadic cutoff

For `q = dyadicIncrementFourthRate β`, the exact native shifted `L⁴` tail is
`(F*q/(1-q))*q^N`.  The fourth common-scale budget therefore uses the scale
condition `r*s^2 ≤ (q⁻¹)^N`, not the stronger second-moment condition
`r*s^2 ≤ 2^N` unless `q ≤ 1/2`.  Its explicit constant is
`(2304/ν)*(F*q/(1-q))^2`; the `ν` dependence and the blow-up as `β ↓ 18` are
retained.

A single deterministic cutoff works for both native budgets.  Its scale base
is `min 2 q⁻¹`, which is strictly greater than one whenever `18 < β`.  The
actual component-radius cutoff remains the dyadic band index `N`.  No changing
field, `celiso`, or potential `hU4` premise is introduced or discharged.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget

open SquareIce SquareIce.Environment CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget

noncomputable section

/-- The native fourth-moment geometric rate is strictly positive for every
real arm exponent. -/
theorem dyadicIncrementFourthRate_pos (β : ℝ) :
    0 < dyadicIncrementFourthRate β := by
  rw [dyadicIncrementFourthRate_eq_two_rpow]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- The explicit finite eighth-radius budget is strictly positive; the `1`
in `componentRadiusMomentBound` already prevents empty normalization. -/
theorem radiusEighthMoment_pos (β : ℝ) : 0 < radiusEighthMoment β := by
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

/-- The full native fourth prefactor is nonzero. -/
theorem dyadicIncrementFourthFactor_pos (β : ℝ) :
    0 < dyadicIncrementFourthFactor β := by
  have hall : 0 < radiusAllScalePrefactor β := by
    unfold radiusAllScalePrefactor radiusTailPrefactor
    positivity
  unfold dyadicIncrementFourthFactor
  apply Real.rpow_pos_of_pos
  exact mul_pos
    (mul_pos (by norm_num) (radiusEighthMoment_pos β))
    (mul_pos (mul_pos (by norm_num) hall)
      (Real.rpow_pos_of_pos (by norm_num) _))

/-- Exact amplitude after removing one factor of the geometric rate from the
native shifted tail.  At `N = 0` this amplitude is the tail itself. -/
noncomputable def nativeFourthDyadicAmplitude (β : ℝ) : ℝ :=
  dyadicIncrementFourthFactor β * dyadicIncrementFourthRate β /
    (1 - dyadicIncrementFourthRate β)

theorem nativeFourthDyadicAmplitude_pos {β : ℝ} (hβ : 18 < β) :
    0 < nativeFourthDyadicAmplitude β := by
  unfold nativeFourthDyadicAmplitude
  exact div_pos
    (mul_pos (dyadicIncrementFourthFactor_pos β) (dyadicIncrementFourthRate_pos β))
    (sub_pos.mpr (dyadicIncrementFourthRate_lt_one hβ))

theorem nativeFourthDyadicAmplitude_nonneg {β : ℝ} (hβ : 18 < β) :
    0 ≤ nativeFourthDyadicAmplitude β :=
  (nativeFourthDyadicAmplitude_pos hβ).le

/-- Exact geometric normalization of the native tail. -/
theorem nativeShiftedTailBound4_eq_dyadicAmplitude_mul_rate_pow
    {β : ℝ} (hβ : 18 < β) (N : ℕ) :
    nativeShiftedTailBound4 β N =
      nativeFourthDyadicAmplitude β * dyadicIncrementFourthRate β ^ N := by
  have hden : 1 - dyadicIncrementFourthRate β ≠ 0 := by
    have h := dyadicIncrementFourthRate_lt_one hβ
    linarith
  unfold nativeShiftedTailBound4 nativeFourthDyadicAmplitude
  rw [pow_succ]
  field_simp

/-- The explicit `B4` constant needed by the literal `hN4` statement. -/
noncomputable def nativeFourthBudgetConstant (ν β : ℝ) : ℝ :=
  (2304 / ν) * (nativeFourthDyadicAmplitude β) ^ 2

theorem nativeFourthBudgetConstant_pos {ν β : ℝ} (hν : 0 < ν) (hβ : 18 < β) :
    0 < nativeFourthBudgetConstant ν β := by
  unfold nativeFourthBudgetConstant
  exact mul_pos (div_pos (by norm_num) hν)
    (sq_pos_of_pos (nativeFourthDyadicAmplitude_pos hβ))

theorem nativeFourthBudgetConstant_nonneg {ν β : ℝ} (hν : 0 < ν) (hβ : 18 < β) :
    0 ≤ nativeFourthBudgetConstant ν β :=
  (nativeFourthBudgetConstant_pos hν hβ).le

/-- Scalar common-scale estimate.  The condition `r*s^2 ≤ R` gives
`r*s/R ≤ 1/s`; squaring the three-face fourth-moment amplitude produces the
numerator `256*3^2 = 2304`. -/
theorem nativeFourth_amplitude_sq_le_of_dyadic_scale
    {ν r s d R K B4 : ℝ} (hν : 0 < ν) (hr : 0 < r) (hs : 1 ≤ s)
    (hd : 0 ≤ d) (hR : 0 < R) (hK : 0 ≤ K)
    (hscale : r * s ^ 2 ≤ R)
    (hB4 : (2304 / ν) * K ^ 2 ≤ B4) :
    (256 / ν) * (r * s * (3 * (K / R))) ^ 2 ≤ B4 * (s * d + s⁻¹) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hC0 : 0 ≤ (2304 / ν) * K ^ 2 := by positivity
  have hB40 : 0 ≤ B4 := hC0.trans hB4
  have hrs : r * s / R ≤ 1 / s := by
    apply (div_le_div_iff₀ hR hs0).2
    nlinarith [hscale]
  let a := r * s * (3 * (K / R))
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha : a ≤ 3 * K / s := by
    calc
      a = (3 * K) * (r * s / R) := by dsimp [a]; field_simp
      _ ≤ (3 * K) * (1 / s) :=
        mul_le_mul_of_nonneg_left hrs (by positivity)
      _ = 3 * K / s := by ring
  have hsq : a ^ 2 ≤ (3 * K / s) ^ 2 :=
    (sq_le_sq₀ ha0 (by positivity)).mpr ha
  have hs_s : s ≤ s ^ 2 := by nlinarith
  have hinv : (s ^ 2)⁻¹ ≤ s⁻¹ := inv_anti₀ hs0 hs_s
  have hT : s⁻¹ ≤ s * d + s⁻¹ :=
    le_add_of_nonneg_left (mul_nonneg hs0.le hd)
  calc
    (256 / ν) * (r * s * (3 * (K / R))) ^ 2 = (256 / ν) * a ^ 2 := rfl
    _ ≤ (256 / ν) * (3 * K / s) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (div_nonneg (by norm_num) hν.le)
    _ = ((2304 / ν) * K ^ 2) / s ^ 2 := by
      field_simp [hν.ne', hs0.ne']
      ring
    _ ≤ B4 / s ^ 2 := by gcongr
    _ = B4 * (s ^ 2)⁻¹ := by ring
    _ ≤ B4 * s⁻¹ := mul_le_mul_of_nonneg_left hinv hB40
    _ ≤ B4 * (s * d + s⁻¹) := mul_le_mul_of_nonneg_left hT hB40

/-- Native scalar `hN4` budget at the geometric scale `(q⁻¹)^N`. -/
theorem nativeFourth_hbudget_of_rate_scale
    {β ν r s d B4 : ℝ} (hβ : 18 < β) (hν : 0 < ν)
    (N : ℕ) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d)
    (hscale : r * s ^ 2 ≤ ((dyadicIncrementFourthRate β)⁻¹) ^ N)
    (hB4 : nativeFourthBudgetConstant ν β ≤ B4) :
    (256 / ν) * (r * s * (3 * nativeShiftedTailBound4 β N)) ^ 2 ≤
      B4 * (s * d + s⁻¹) := by
  let q := dyadicIncrementFourthRate β
  let K := nativeFourthDyadicAmplitude β
  have hq : 0 < q := dyadicIncrementFourthRate_pos β
  have hR : 0 < (q⁻¹) ^ N := pow_pos (inv_pos.mpr hq) N
  have htail : nativeShiftedTailBound4 β N = K / (q⁻¹) ^ N := by
    rw [nativeShiftedTailBound4_eq_dyadicAmplitude_mul_rate_pow hβ]
    simp only [K, q, div_eq_mul_inv, inv_pow, inv_inv]
  rw [htail]
  exact nativeFourth_amplitude_sq_le_of_dyadic_scale
    hν hr hs hd hR (nativeFourthDyadicAmplitude_nonneg hβ) hscale hB4

/-- The actual three-face `hN4` bound, retaining the crossing-arm, radius and
cumulative-cutoff dictionary arguments of the native bridge. -/
theorem celmass2_hN4_of_rate_scale
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N)
    {ν r s d B4 : ℝ} (hν : 0 < ν) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d)
    (hscale : r * s ^ 2 ≤ ((dyadicIncrementFourthRate E.beta)⁻¹) ^ N)
    (hB4 : nativeFourthBudgetConstant ν E.beta ≤ B4) :
    (256 / ν) * (r * s * celmass2N4 D G) ^ 2 ≤ B4 * (s * d + s⁻¹) := by
  apply celmass2_hN4_of_native_budget D E hradius hβ N G C hν
    (mul_nonneg hr.le (zero_le_one.trans hs))
  exact nativeFourth_hbudget_of_rate_scale hβ hν N hr hs hd hscale hB4

/-- The slower of the native second- and fourth-moment inverse rates. -/
noncomputable def nativeCommonDyadicBase (β : ℝ) : ℝ :=
  min (2 : ℝ) (dyadicIncrementFourthRate β)⁻¹

theorem one_lt_nativeCommonDyadicBase {β : ℝ} (hβ : 18 < β) :
    1 < nativeCommonDyadicBase β := by
  unfold nativeCommonDyadicBase
  exact lt_min (by norm_num)
    ((one_lt_inv₀ (dyadicIncrementFourthRate_pos β)).2
      (dyadicIncrementFourthRate_lt_one hβ))

theorem nativeCommonDyadicBase_pos {β : ℝ} (hβ : 18 < β) :
    0 < nativeCommonDyadicBase β :=
  zero_lt_one.trans (one_lt_nativeCommonDyadicBase hβ)

/-- Archimedean existence for one cutoff satisfying both native scales. -/
theorem exists_nativeCommonDyadicCutoff {β : ℝ} (hβ : 18 < β) (r s : ℝ) :
    ∃ N : ℕ, r * s ^ 2 < nativeCommonDyadicBase β ^ N :=
  pow_unbounded_of_one_lt _ (one_lt_nativeCommonDyadicBase hβ)

/-- Least band index whose common scale power strictly exceeds `r*s^2`. -/
noncomputable def leastNativeCommonDyadicCutoff {β : ℝ} (hβ : 18 < β)
    (r s : ℝ) : ℕ :=
  Nat.find (exists_nativeCommonDyadicCutoff hβ r s)

theorem leastNativeCommonDyadicCutoff_spec {β : ℝ} (hβ : 18 < β) (r s : ℝ) :
    r * s ^ 2 < nativeCommonDyadicBase β ^ leastNativeCommonDyadicCutoff hβ r s :=
  Nat.find_spec (exists_nativeCommonDyadicCutoff hβ r s)

theorem leastNativeCommonDyadicCutoff_second_scale {β : ℝ} (hβ : 18 < β)
    (r s : ℝ) :
    r * s ^ 2 ≤ (2 : ℝ) ^ leastNativeCommonDyadicCutoff hβ r s := by
  exact (leastNativeCommonDyadicCutoff_spec hβ r s).le.trans
    (pow_le_pow_left₀ (nativeCommonDyadicBase_pos hβ).le
      (min_le_left _ _) _)

theorem leastNativeCommonDyadicCutoff_fourth_scale {β : ℝ} (hβ : 18 < β)
    (r s : ℝ) :
    r * s ^ 2 ≤ ((dyadicIncrementFourthRate β)⁻¹) ^
      leastNativeCommonDyadicCutoff hβ r s := by
  exact (leastNativeCommonDyadicCutoff_spec hβ r s).le.trans
    (pow_le_pow_left₀ (nativeCommonDyadicBase_pos hβ).le
      (min_le_right _ _) _)

/-- Deterministic common-cutoff specialization of the native `hN4` budget. -/
theorem celmass2_hN4_of_leastNativeCommonDyadicCutoff
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    {ν r s d : ℝ} (G : FiniteRangeFaceField)
    (C : CumulativeCutoffDictionary D G (leastNativeCommonDyadicCutoff hβ r s))
    (hν : 0 < ν) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d) :
    (256 / ν) * (r * s * celmass2N4 D G) ^ 2 ≤
      nativeFourthBudgetConstant ν E.beta * (s * d + s⁻¹) := by
  exact celmass2_hN4_of_rate_scale D E hradius hβ _ G C hν hr hs hd
    (leastNativeCommonDyadicCutoff_fourth_scale hβ r s) le_rfl

/-- Both omitted-stream budgets at one and the same dictionary and cutoff.
The second component is new here; the first is the verified native `hN2`
budget.  This theorem has no `hU4`, `hN2`, `hN4`, or `celiso` premise. -/
theorem celmass2_hN2_hN4_of_leastNativeCommonDyadicCutoff
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    {ν r s d : ℝ} (G : FiniteRangeFaceField)
    (C : CumulativeCutoffDictionary D G (leastNativeCommonDyadicCutoff hβ r s))
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hν : 0 < ν) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d) :
    (4 * (r * s * celmass2N2xi D G (FiniteCell.pair p (s • p))) ^ 2 ≤
      (40 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹)) ∧
    ((256 / ν) * (r * s * celmass2N4 D G) ^ 2 ≤
      nativeFourthBudgetConstant ν E.beta * (s * d + s⁻¹)) := by
  constructor
  · apply celmass2_hN2_of_dyadic_scale D E hradius (by linarith) _ G C p hr hs hd
      (leastNativeCommonDyadicCutoff_second_scale hβ r s)
    have hF : 0 ≤ dyadicIncrementSecondFactor E.beta :=
      dyadicIncrementSecondFactor_nonneg _
    have hweight := datumWeight_sq_le_ten hp
    nlinarith [mul_le_mul_of_nonneg_right hweight hF]
  · exact celmass2_hN4_of_leastNativeCommonDyadicCutoff
      D E hradius hβ G C hν hr hs hd

/-- At arm exponent twenty-six, the native fourth rate is exactly one half. -/
theorem dyadicIncrementFourthRate_twentySix :
    dyadicIncrementFourthRate 26 = (1 / 2 : ℝ) := by
  rw [dyadicIncrementFourthRate_eq_two_rpow]
  norm_num [Real.rpow_neg_one]

/-- The fourth amplitude at exponent twenty-six is exactly the old factor. -/
theorem nativeFourthDyadicAmplitude_twentySix :
    nativeFourthDyadicAmplitude 26 = dyadicIncrementFourthFactor 26 := by
  unfold nativeFourthDyadicAmplitude
  rw [dyadicIncrementFourthRate_twentySix]
  norm_num

/-- Exact tail formula at exponent twenty-six. -/
theorem nativeShiftedTailBound4_twentySix (N : ℕ) :
    nativeShiftedTailBound4 26 N = dyadicIncrementFourthFactor 26 / (2 : ℝ) ^ N := by
  rw [nativeShiftedTailBound4_eq_dyadicAmplitude_mul_rate_pow (by norm_num),
    nativeFourthDyadicAmplitude_twentySix, dyadicIncrementFourthRate_twentySix]
  simp [div_eq_mul_inv, inv_pow]

/-- Endpoint normalization test: at `N=0`, `r=s=1`, `d=0`, the explicit native
scalar budget is an equality, not an inequality with a hidden spare factor. -/
theorem nativeFourth_hbudget_twentySix_zero {ν : ℝ} (hν : 0 < ν) :
    (256 / ν) * ((1 : ℝ) * 1 * (3 * nativeShiftedTailBound4 26 0)) ^ 2 =
      nativeFourthBudgetConstant ν 26 * (1 * 0 + (1 : ℝ)⁻¹) := by
  rw [nativeShiftedTailBound4_twentySix]
  unfold nativeFourthBudgetConstant
  rw [nativeFourthDyadicAmplitude_twentySix]
  norm_num
  field_simp [hν.ne']
  ring

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget

#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.dyadicIncrementFourthRate_pos
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.radiusEighthMoment_pos
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.dyadicIncrementFourthFactor_pos
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourthDyadicAmplitude
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourthDyadicAmplitude_pos
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourthDyadicAmplitude_nonneg
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeShiftedTailBound4_eq_dyadicAmplitude_mul_rate_pow
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourthBudgetConstant
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourthBudgetConstant_pos
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourthBudgetConstant_nonneg
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourth_amplitude_sq_le_of_dyadic_scale
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourth_hbudget_of_rate_scale
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.celmass2_hN4_of_rate_scale
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeCommonDyadicBase
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.one_lt_nativeCommonDyadicBase
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeCommonDyadicBase_pos
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.exists_nativeCommonDyadicCutoff
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.leastNativeCommonDyadicCutoff
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.leastNativeCommonDyadicCutoff_spec
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.leastNativeCommonDyadicCutoff_second_scale
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.leastNativeCommonDyadicCutoff_fourth_scale
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.celmass2_hN4_of_leastNativeCommonDyadicCutoff
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.celmass2_hN2_hN4_of_leastNativeCommonDyadicCutoff
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.dyadicIncrementFourthRate_twentySix
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourthDyadicAmplitude_twentySix
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeShiftedTailBound4_twentySix
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourth_hbudget_twentySix_zero
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.dyadicIncrementFourthRate_pos
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.radiusEighthMoment_pos
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.dyadicIncrementFourthFactor_pos
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourthDyadicAmplitude
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourthDyadicAmplitude_pos
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourthDyadicAmplitude_nonneg
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeShiftedTailBound4_eq_dyadicAmplitude_mul_rate_pow
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourthBudgetConstant
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourthBudgetConstant_pos
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourthBudgetConstant_nonneg
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourth_amplitude_sq_le_of_dyadic_scale
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourth_hbudget_of_rate_scale
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.celmass2_hN4_of_rate_scale
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeCommonDyadicBase
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.one_lt_nativeCommonDyadicBase
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeCommonDyadicBase_pos
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.exists_nativeCommonDyadicCutoff
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.leastNativeCommonDyadicCutoff
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.leastNativeCommonDyadicCutoff_spec
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.leastNativeCommonDyadicCutoff_second_scale
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.leastNativeCommonDyadicCutoff_fourth_scale
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.celmass2_hN4_of_leastNativeCommonDyadicCutoff
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.celmass2_hN2_hN4_of_leastNativeCommonDyadicCutoff
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.dyadicIncrementFourthRate_twentySix
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourthDyadicAmplitude_twentySix
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeShiftedTailBound4_twentySix
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.nativeFourth_hbudget_twentySix_zero
