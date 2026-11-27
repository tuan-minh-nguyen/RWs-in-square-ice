/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeCelmass2N2xiBridge
import SquareIce.InfiniteVolume.Celmass2LocalStatistics

/-!
# An explicit dyadic cutoff for the native `celmass2N2xi` budget

For the actual datum `pair p (s • p)`, the omitted-face weights depend only on
`p`. If `14 ≤ β`, the exported native shifted-tail bound is at most
`sqrt (dyadicIncrementSecondFactor β) / 2^N`. We choose the least dyadic `N`
with `r*s^2 < 2^N`. The resulting native `hN2` budget has explicit constant
`40 * dyadicIncrementSecondFactor β` for a unit datum vector.

This is a conditional native comparison: the finite-range cutoff dictionary
remains an argument, as do the radius/crossing inputs. No changing-cell
`celiso`, `hU4`, `hN4`, logarithmic response or QIP statement is asserted.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget

open SquareIce SquareIce.Environment CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi

noncomputable section

/-- The two-axis datum weight appearing in the exact native budget. -/
noncomputable def datumWeight (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * |p.ofLp 0 + p.ofLp 1| + |p.ofLp 0 - p.ofLp 1|

lemma datumWeight_nonneg (p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ datumWeight p := by
  unfold datumWeight
  positivity

/-- The sharp Cauchy--Schwarz quadratic bound for the datum weight. The
nonnegative deficit is `(u-2*v)^2`, where `u=|p0+p1|` and `v=|p0-p1|`. -/
theorem datumWeight_sq_le_ten_mul_norm_sq (p : EuclideanSpace ℝ (Fin 2)) :
    datumWeight p ^ 2 ≤ 10 * ‖p‖ ^ 2 := by
  let u := |p.ofLp 0 + p.ofLp 1|
  let v := |p.ofLp 0 - p.ofLp 1|
  have hu : u ^ 2 = (p.ofLp 0 + p.ofLp 1) ^ 2 := sq_abs _
  have hv : v ^ 2 = (p.ofLp 0 - p.ofLp 1) ^ 2 := sq_abs _
  have hnorm : ‖p‖ ^ 2 = ‖p.ofLp 0‖ ^ 2 + ‖p.ofLp 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact Real.sq_sqrt (by positivity)
  change (2 * u + v) ^ 2 ≤ 10 * ‖p‖ ^ 2
  rw [hnorm]
  norm_num [Real.norm_eq_abs] at *
  nlinarith [sq_nonneg (u - 2 * v)]

/-- Unit-data form of the explicit weight bound. -/
theorem datumWeight_sq_le_ten {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ^ 2 = 1) :
    datumWeight p ^ 2 ≤ 10 := by
  simpa only [hp, mul_one] using datumWeight_sq_le_ten_mul_norm_sq p

/-- At exponent at least fourteen, the native shifted-tail amplitude is
bounded by the simpler dyadic amplitude `sqrt(F)/2^N`. -/
theorem nativeShiftedTailBound_le_sqrtFactor_div_two_pow {β : ℝ}
    (hβ : 14 ≤ β) (N : ℕ) :
    nativeShiftedTailBound β N ≤
      Real.sqrt (dyadicIncrementSecondFactor β) / (2 : ℝ) ^ N := by
  have hβ10 : 10 < β := by linarith
  have hpow : (2 : ℝ) ^ (-β) ≤ (2 : ℝ) ^ (-14 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hrate : dyadicIncrementSecondRate β ≤ (1 / 4 : ℝ) := by
    unfold dyadicIncrementSecondRate
    have hsqrt : Real.sqrt ((2 : ℝ) ^ (-β)) ≤ (1 / 128 : ℝ) := by
      have h := Real.sqrt_le_sqrt hpow
      norm_num [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)] at h ⊢
      convert h using 1
    linarith
  let q := Real.sqrt (dyadicIncrementSecondRate β)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := sqrt_dyadicIncrementSecondRate_lt_one hβ10
  have hqhalf : q ≤ (1 / 2 : ℝ) := by
    have h := Real.sqrt_le_sqrt hrate
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    simpa only [q, hsqrt] using h
  have hden : (1 / 2 : ℝ) ≤ 1 - q := by linarith
  have hnum : 0 ≤ Real.sqrt (dyadicIncrementSecondFactor β) *
      (1 / 2 : ℝ) ^ (N + 1) := by positivity
  unfold nativeShiftedTailBound
  change (Real.sqrt (dyadicIncrementSecondFactor β) * q ^ (N + 1)) / (1 - q) ≤ _
  calc
    _ ≤ (Real.sqrt (dyadicIncrementSecondFactor β) *
        (1 / 2 : ℝ) ^ (N + 1)) / (1 - q) := by
      gcongr
    _ ≤ (Real.sqrt (dyadicIncrementSecondFactor β) *
        (1 / 2 : ℝ) ^ (N + 1)) / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left hnum (by norm_num) hden
    _ = Real.sqrt (dyadicIncrementSecondFactor β) / (2 : ℝ) ^ N := by
      rw [pow_succ]
      field_simp
      rw [mul_assoc, ← mul_pow]
      norm_num

/-- Archimedean existence used by the deterministic cutoff. -/
theorem exists_dyadicCutoff (r s : ℝ) :
    ∃ N : ℕ, r * s ^ 2 < (2 : ℝ) ^ N :=
  pow_unbounded_of_one_lt _ (by norm_num)

/-- The least natural index whose dyadic power strictly exceeds `r*s^2`.
The Archimedean existence theorem needs no positivity assumption on `r*s^2`. -/
noncomputable def leastDyadicCutoff (r s : ℝ) : ℕ :=
  Nat.find (exists_dyadicCutoff r s)

theorem leastDyadicCutoff_spec (r s : ℝ) :
    r * s ^ 2 < (2 : ℝ) ^ leastDyadicCutoff r s := by
  exact Nat.find_spec (exists_dyadicCutoff r s)

/-- Minimality makes the cutoff a deterministic dyadic choice, rather than an
unspecified sufficiently-large index. -/
theorem two_pow_pred_le_of_leastDyadicCutoff_pos {r s : ℝ}
    (hN : 0 < leastDyadicCutoff r s) :
    (2 : ℝ) ^ (leastDyadicCutoff r s - 1) ≤ r * s ^ 2 := by
  have hlt : leastDyadicCutoff r s - 1 < leastDyadicCutoff r s := by omega
  exact le_of_not_gt (Nat.find_min _ hlt)

/-- Scalar estimate behind the explicit native `hN2` choice. Here `K` is the
nonnegative square-root prefactor in the dyadic tail bound. -/
theorem four_amplitude_sq_le_of_dyadic_scale
    {r s d R W K C2 : ℝ} (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d)
    (hR : 0 < R) (hW : 0 ≤ W) (hK : 0 ≤ K)
    (hscale : r * s ^ 2 ≤ R) (hC2 : 4 * W ^ 2 * K ^ 2 ≤ C2) :
    4 * (r * s * (W * (K / R))) ^ 2 ≤ C2 * (s * d + s⁻¹) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hC20 : 0 ≤ C2 := (by positivity : 0 ≤ 4 * W ^ 2 * K ^ 2).trans hC2
  have hrs : r * s / R ≤ 1 / s := by
    apply (div_le_div_iff₀ hR hs0).2
    nlinarith [hscale]
  let a := r * s * (W * (K / R))
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha : a ≤ W * K / s := by
    calc
      a = W * K * (r * s / R) := by dsimp [a]; field_simp
      _ ≤ W * K * (1 / s) :=
        mul_le_mul_of_nonneg_left hrs (mul_nonneg hW hK)
      _ = W * K / s := by ring
  have hsq : a ^ 2 ≤ (W * K / s) ^ 2 := by
    exact (sq_le_sq₀ ha0 (by positivity)).mpr ha
  have hs_s : s ≤ s ^ 2 := by nlinarith
  have hinv : (s ^ 2)⁻¹ ≤ s⁻¹ := inv_anti₀ hs0 hs_s
  have hT : s⁻¹ ≤ s * d + s⁻¹ :=
    le_add_of_nonneg_left (mul_nonneg hs0.le hd)
  calc
    4 * (r * s * (W * (K / R))) ^ 2 = 4 * a ^ 2 := rfl
    _ ≤ 4 * (W * K / s) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = (4 * W ^ 2 * K ^ 2) / s ^ 2 := by field_simp
    _ ≤ C2 / s ^ 2 := by gcongr
    _ = C2 * (s ^ 2)⁻¹ := by ring
    _ ≤ C2 * s⁻¹ := mul_le_mul_of_nonneg_left hinv hC20
    _ ≤ C2 * (s * d + s⁻¹) := mul_le_mul_of_nonneg_left hT hC20

/-- hN2 with any dyadic radius at least `r*s^2`. The constant is explicit;
`C2` may still be enlarged to absorb other common-scale budgets. -/
theorem celmass2_hN2_of_dyadic_scale
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 14 ≤ E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N)
    (p : EuclideanSpace ℝ (Fin 2)) {r s d C2 : ℝ}
    (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d)
    (hscale : r * s ^ 2 ≤ (2 : ℝ) ^ N)
    (hC2 : 4 * datumWeight p ^ 2 * dyadicIncrementSecondFactor E.beta ≤ C2) :
    4 * (r * s * celmass2N2xi D G (FiniteCell.pair p (s • p))) ^ 2 ≤
      C2 * (s * d + s⁻¹) := by
  have hβ10 : 10 < E.beta := by linarith
  have ht := nativeShiftedTailBound_le_sqrtFactor_div_two_pow hβ N
  apply celmass2_hN2_of_native_budget D E hradius hβ10 N G C
    (FiniteCell.pair p (s • p)) (hrs := mul_nonneg hr.le (zero_le_one.trans hs))
  let W := datumWeight p
  let K := Real.sqrt (dyadicIncrementSecondFactor E.beta)
  let A := nativeShiftedTailBound E.beta N
  let R := (2 : ℝ) ^ N
  have hA0 : 0 ≤ A := nativeShiftedTailBound_nonneg hβ10 N
  have hR : 0 < R := by dsimp [R]; positivity
  have hW : 0 ≤ W := datumWeight_nonneg p
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hK_sq : K ^ 2 = dyadicIncrementSecondFactor E.beta :=
    Real.sq_sqrt (dyadicIncrementSecondFactor_nonneg E.beta)
  have htail : r * s * (W * A) ≤ r * s * (W * (K / R)) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hr.le (zero_le_one.trans hs))
    exact mul_le_mul_of_nonneg_left ht hW
  have hb := four_amplitude_sq_le_of_dyadic_scale hr hs hd hR hW hK hscale
    (show 4 * W ^ 2 * K ^ 2 ≤ C2 by simpa only [hK_sq] using hC2)
  have hmono := (sq_le_sq₀ (by positivity : 0 ≤ r * s * (W * A))
    (by positivity : 0 ≤ r * s * (W * (K / R)))).mpr htail
  change 4 * (r * s * (W * A)) ^ 2 ≤ C2 * (s * d + s⁻¹)
  exact (mul_le_mul_of_nonneg_left hmono (by norm_num)).trans hb

/-- The deterministic least-dyadic specialization. For a unit datum we may
use the displayed universal constant `40 * F(β)`. -/
theorem celmass2_hN2_of_leastDyadicCutoff
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 14 ≤ E.beta)
    {r s d : ℝ} (G : FiniteRangeFaceField)
    (C : CumulativeCutoffDictionary D G (leastDyadicCutoff r s))
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d) :
    4 * (r * s * celmass2N2xi D G (FiniteCell.pair p (s • p))) ^ 2 ≤
      (40 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹) := by
  apply celmass2_hN2_of_dyadic_scale D E hradius hβ _ G C p hr hs hd
    (leastDyadicCutoff_spec r s).le
  have hF : 0 ≤ dyadicIncrementSecondFactor E.beta :=
    dyadicIncrementSecondFactor_nonneg _
  have hweight := datumWeight_sq_le_ten hp
  nlinarith [mul_le_mul_of_nonneg_right hweight hF]

/-- Instantiation of the existing local-statistics/common-scale consumer.
Only hN2 is discharged here. The `celiso`, `hU4`, and `hN4` arguments and the
actual radius/dictionary hypotheses are unchanged and remain visible. -/
theorem abs_scaledMassiveResponse_sub_celiso_le_celmass2_commonScale_leastDyadicBudget
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 14 ≤ E.beta)
    {lambda r s d CU4 B4 : ℝ} (G : FiniteRangeFaceField)
    (C : CumulativeCutoffDictionary D G (leastDyadicCutoff r s))
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (hνs : ν ≤ s) (hs : 1 ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hlambda : 0 < lambda) (hr : 0 < r)
    (hscale : lambda * r ^ 2 * s ^ 2 = 1) (hmr : (U.m : ℝ) = r)
    (hCU4 : 0 ≤ CU4) (hB4 : 0 ≤ B4)
    (hU4 : ‖augmentedTiledTrialL4 D G U ν hν (FiniteCell.pair p (s • p))‖ ^ 2 /
      (r ^ 2 * s ^ 2) ≤ CU4)
    (hN4 : (256 / ν) * (r * s * celmass2N4 D G) ^ 2 ≤ B4 * (s * d + s⁻¹))
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (CellGrid.Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (CellGrid.Rect.potZero U) (CellGrid.Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    |D.scaledMassiveResponse hν.le hlambda
        (D.driftXi (fun i => (WithLp.fst (FiniteCell.pair p (s • p))).ofLp i)) -
      (s - ν)| ≤
      (1 + 2 * (2 * ν⁻¹) +
        (4 * (2 * ν⁻¹) + 8 + CU4 * B4 + 40 * dyadicIncrementSecondFactor E.beta) +
        2 * Real.sqrt (((2 + ν) * (2 * ν⁻¹)) *
          (4 * (2 * ν⁻¹) + 8 + CU4 * B4 + 40 * dyadicIncrementSecondFactor E.beta))) *
        (s * Real.sqrt d + 1) := by
  have hN2 := celmass2_hN2_of_leastDyadicCutoff D E hradius hβ G C p hp hr hs hd
  exact Celmass2LocalStatistics.abs_scaledMassiveResponse_sub_celiso_le_celmass2_commonScale_localStatistics
    D G U ν hν hνs hs hd hd1 p hp hlambda hr hscale hmr hCU4 hB4
    (mul_nonneg (by norm_num) (dyadicIncrementSecondFactor_nonneg E.beta) :
      0 ≤ 40 * dyadicIncrementSecondFactor E.beta)
    hU4 hN4 hN2 hceliso

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget

#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.datumWeight
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.datumWeight_nonneg
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.datumWeight_sq_le_ten_mul_norm_sq
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.datumWeight_sq_le_ten
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.nativeShiftedTailBound_le_sqrtFactor_div_two_pow
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.exists_dyadicCutoff
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.leastDyadicCutoff
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.leastDyadicCutoff_spec
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.two_pow_pred_le_of_leastDyadicCutoff_pos
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.four_amplitude_sq_le_of_dyadic_scale
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.celmass2_hN2_of_dyadic_scale
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.celmass2_hN2_of_leastDyadicCutoff
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.abs_scaledMassiveResponse_sub_celiso_le_celmass2_commonScale_leastDyadicBudget

#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.datumWeight
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.datumWeight_nonneg
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.datumWeight_sq_le_ten_mul_norm_sq
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.datumWeight_sq_le_ten
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.nativeShiftedTailBound_le_sqrtFactor_div_two_pow
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.exists_dyadicCutoff
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.leastDyadicCutoff
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.leastDyadicCutoff_spec
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.two_pow_pred_le_of_leastDyadicCutoff_pos
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.four_amplitude_sq_le_of_dyadic_scale
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.celmass2_hN2_of_dyadic_scale
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.celmass2_hN2_of_leastDyadicCutoff
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.abs_scaledMassiveResponse_sub_celiso_le_celmass2_commonScale_leastDyadicBudget
