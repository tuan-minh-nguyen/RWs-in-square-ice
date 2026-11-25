/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ChangingFieldRealPathMaxJump

/-!
# All-horizon Whitt jump conditions from integer-horizon annealed budgets

The Wave 87 real-path dictionary identifies the squared strict-left path jump
with the realized-arrival maximum.  This module uses monotonicity in the raw
clock horizon to combine the integer-horizon common events.  Thus the same
integer-horizon annealed input gives the literal expected process-jump
condition at every positive real horizon, together with all shifted pathwise
real-path tails on one common event.  Full strict-left intervals and terminal
arrivals are retained throughout.

No bracket, tightness, corrector-removal, FCLT or QIP conclusion is made.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

set_option maxHeartbeats 1000000

namespace SquareIce.FullPlaneWalk.ChangingFieldWhittJumpCondition

open InfiniteVolume
open InfiniteVolume.StationaryModel
open RealizedTrajectory RealizedTrajectory.Canonical
open SquareIce.FullPlaneWalk.CorrectedMaximalSquaredJump
open SquareIce.FullPlaneWalk.WhittCorrectedContinuousJump
open SquareIce.FullPlaneWalk.WhittCoordinateJump
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
open SquareIce.FullPlaneWalk.ChangingFieldMaximalJump
open SquareIce.FullPlaneWalk.ChangingFieldRealPathMaxJump

noncomputable section

/-- The realized-arrival coordinate maximum is monotone in the raw horizon. -/
private lemma continuousMaxSquaredCoordinateJump_mono_of_le
    (u : Environment → WithLp 2 (ℝ × ℝ)) (clock : JumpClock)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (i : Axis)
    {s t : ℝ} (hst : s ≤ t) :
    continuousMaxSquaredCoordinateJump u clock ω start C s i ≤
      continuousMaxSquaredCoordinateJump u clock ω start C t i := by
  unfold continuousMaxSquaredCoordinateJump
  norm_cast
  apply Finset.sup_le
  intro k hk
  exact Finset.le_sup
    (f := fun k => ‖planarCoordinate i (continuousCorrectedVectorJump u ω start C k)‖₊ ^ 2)
    (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (clock.monotone_count hst)))

/-- Normalization does not change horizon monotonicity, including at zero. -/
private lemma canonicalNormalizedContinuousMaxSquaredCoordinateJump_mono_of_le
    (u : Environment → WithLp 2 (ℝ × ℝ)) (ω : Environment) (start : Lattice)
    {s t a : ℝ} (hst : s ≤ t) (z : RateTwoClockSpace × (ℕ → Choice)) (i : Axis) :
    canonicalNormalizedContinuousMaxSquaredCoordinateJump u ω start s a z i ≤
      canonicalNormalizedContinuousMaxSquaredCoordinateJump u ω start t a z i := by
  unfold canonicalNormalizedContinuousMaxSquaredCoordinateJump
  exact div_le_div_of_nonneg_right
    (continuousMaxSquaredCoordinateJump_mono_of_le u (realizedJumpClock z.1)
      ω start z.2 i hst) (sq_nonneg a)

/-- At a nonpositive raw time the realized clock has not had its first
arrival, so the coordinate maximum is exactly zero. -/
private lemma canonicalNormalizedContinuousMaxSquaredCoordinateJump_of_nonpos
    (u : Environment → WithLp 2 (ℝ × ℝ)) (ω : Environment) (start : Lattice)
    {t : ℝ} (ht : t ≤ 0) (a : ℝ) (z : RateTwoClockSpace × (ℕ → Choice)) (i : Axis) :
    canonicalNormalizedContinuousMaxSquaredCoordinateJump u ω start t a z i = 0 := by
  have hcount : (realizedJumpClock z.1).count t = 0 :=
    ((realizedJumpClock z.1).count_eq_zero_iff t).2
      (lt_of_le_of_lt ht (realizedJumpClock z.1).first_pos)
  simp [canonicalNormalizedContinuousMaxSquaredCoordinateJump,
    continuousMaxSquaredCoordinateJump, hcount]

/-- The literal strict-left path maximum is monotone in its accelerated
horizon.  The proof passes through the exact arrival dictionary rather than
restricting either jump supremum to a grid. -/
private lemma realPathMaxJump_mono_of_le
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) (i : Axis)
    {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) :
    realPathMaxJump (normalizedAcceleratedCorrectedRealPath u H T a ω start z i) s ≤
      realPathMaxJump (normalizedAcceleratedCorrectedRealPath u H T a ω start z i) t := by
  rw [realPathMaxJump_normalizedAcceleratedCorrectedRealPath_eq_sqrt
      u hH hT a ω start z i hs,
    realPathMaxJump_normalizedAcceleratedCorrectedRealPath_eq_sqrt
      u hH hT a ω start z i ht]
  apply Real.sqrt_le_sqrt
  apply canonicalNormalizedContinuousMaxSquaredCoordinateJump_mono_of_le
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hst) hT.le

/-- Whitt's process-jump input written directly with the literal strict-left
real-path maximum.  Squaring is the same squared expected-jump normalization
as `CorrectedProcessJumpCondition`. -/
def CorrectedRealPathJumpCondition
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ))
    (H : ℕ → ℝ → WithLp 2 (ℝ × ℝ)) (T a : ℕ → ℝ)
    (ω : Environment) (start : Lattice) : Prop :=
  (∀ n i s, 0 < s → Integrable (fun z =>
      (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) s) ^ 2)
      (independentQuenchedLaw ω start)) ∧
    ∀ (i : Axis) (s : ℝ≥0), 0 < s → Tendsto (fun n => ∫ z,
      (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) s) ^ 2
      ∂independentQuenchedLaw ω start) atTop (𝓝 0)

/-- The literal real-path formulation is exactly the existing Whitt process
condition.  Positive acceleration and a continuous compensator are the only
path-dictionary hypotheses. -/
theorem correctedRealPathJumpCondition_iff
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ))
    (H : ℕ → ℝ → WithLp 2 (ℝ × ℝ)) (T a : ℕ → ℝ)
    (hT : ∀ n, 0 < T n) (hH : ∀ n, Continuous (H n))
    (ω : Environment) (start : Lattice) :
    CorrectedRealPathJumpCondition U H T a ω start ↔
      CorrectedProcessJumpCondition U T a ω start := by
  constructor
  · rintro ⟨hInt, hLim⟩
    constructor
    · intro n i s _hs
      by_cases hs : 0 < s
      · let sr : ℝ≥0 := ⟨s, hs.le⟩
        rw [show (fun z => canonicalNormalizedContinuousMaxSquaredCoordinateJump
            (U n) ω start (T n * s) (a n) z i) = (fun z =>
            (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
              (U n) (H n) (T n) (a n) ω start z i) sr) ^ 2) from by
          funext z
          exact (realPathMaxJump_normalizedAcceleratedCorrectedRealPath_sq
            (U n) (hH n) (hT n) (a n) ω start z i (s := sr) (by exact_mod_cast hs)).symm]
        exact hInt n i sr (by exact_mod_cast hs)
      · have hs0 : s ≤ 0 := le_of_not_gt hs
        have hraw : T n * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hT n).le hs0
        rw [show (fun z => canonicalNormalizedContinuousMaxSquaredCoordinateJump
            (U n) ω start (T n * s) (a n) z i) = (fun _ => 0) from by
          funext z
          exact canonicalNormalizedContinuousMaxSquaredCoordinateJump_of_nonpos
            (U n) ω start hraw (a n) z i]
        exact integrable_const 0
    · intro i s hs
      rw [show (fun n => ∫ z, canonicalNormalizedContinuousMaxSquaredCoordinateJump
          (U n) ω start (T n * (s : ℝ)) (a n) z i
          ∂independentQuenchedLaw ω start) = (fun n => ∫ z,
          (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
            (U n) (H n) (T n) (a n) ω start z i) s) ^ 2
          ∂independentQuenchedLaw ω start) from by
        funext n
        apply integral_congr_ae
        filter_upwards with z
        exact (realPathMaxJump_normalizedAcceleratedCorrectedRealPath_sq
          (U n) (hH n) (hT n) (a n) ω start z i hs).symm]
      exact hLim i s hs
  · rintro ⟨hInt, hLim⟩
    constructor
    · intro n i s hs
      rw [show (fun z => (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
          (U n) (H n) (T n) (a n) ω start z i) s) ^ 2) = (fun z =>
          canonicalNormalizedContinuousMaxSquaredCoordinateJump
            (U n) ω start (T n * (s : ℝ)) (a n) z i) from by
        funext z
        exact realPathMaxJump_normalizedAcceleratedCorrectedRealPath_sq
          (U n) (hH n) (hT n) (a n) ω start z i hs]
      exact hInt n i s hs
    · intro i s hs
      rw [show (fun n => ∫ z, (realPathMaxJump
          (normalizedAcceleratedCorrectedRealPath
            (U n) (H n) (T n) (a n) ω start z i) s) ^ 2
          ∂independentQuenchedLaw ω start) = (fun n => ∫ z,
          canonicalNormalizedContinuousMaxSquaredCoordinateJump
            (U n) ω start (T n * (s : ℝ)) (a n) z i
          ∂independentQuenchedLaw ω start) from by
        funext n
        apply integral_congr_ae
        filter_upwards with z
        exact realPathMaxJump_normalizedAcceleratedCorrectedRealPath_sq
          (U n) (hH n) (hT n) (a n) ω start z i hs]
      exact hLim i s hs

/-- **All-horizon literal Whitt process-jump condition.**  At each integer
raw horizon the annealed expected maximal-squared-jump sequence is summable.
On one common environment event, every quenched coordinate then has the
required integrability and expectation limit at every positive real horizon.
The next integer horizon supplies the domination; no uncountable AE
intersection or finite-grid jump approximation is used. -/
theorem ae_correctedProcessJumpCondition_of_annealed_integer_horizons
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (T a : ℕ → ℝ) (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n) (hT : ∀ n, 0 < T n)
    (start : Lattice)
    (hsum : ∀ q : ℕ, Summable (fun n => annealedNormalizedMaxSquaredJump
      D (U n) start (T n * (q : ℝ)) (a n))) :
    ∀ᵐ ω ∂D.π, CorrectedProcessJumpCondition U T a ω start := by
  have htransfer (q : ℕ) := ae_quenchedMaxSquaredJump_summable_and_tendsto_of_annealed
    D U B hu hB hbound start (fun n => T n * (q : ℝ)) a
    (fun n => mul_nonneg (hT n).le (Nat.cast_nonneg q)) (hsum q)
  filter_upwards [ae_all_iff.2 htransfer] with ω hω
  have hInt (n : ℕ) (i : Axis) (s : ℝ≥0) :
      Integrable (fun z => canonicalNormalizedContinuousMaxSquaredCoordinateJump
        (U n) ω start (T n * (s : ℝ)) (a n) z i)
        (independentQuenchedLaw ω start) := by
    exact (integrable_and_integral_canonicalNormalizedContinuousMaxSquaredCoordinateJump_le
      (hu n) ω start (T n * (s : ℝ)) (a n)
      (mul_nonneg (hT n).le s.2)
      (integrable_correctorFourthJumpEnergy_of_bounded
        (hu n) (hB n) (hbound n) ω start (T n * (s : ℝ))) i).1
  constructor
  · intro n i s _hs
    by_cases hs : 0 < s
    · exact (integrable_and_integral_canonicalNormalizedContinuousMaxSquaredCoordinateJump_le
        (hu n) ω start (T n * s) (a n) (mul_nonneg (hT n).le hs.le)
        (integrable_correctorFourthJumpEnergy_of_bounded
          (hu n) (hB n) (hbound n) ω start (T n * s)) i).1
    · have hs0 : s ≤ 0 := le_of_not_gt hs
      have hraw : T n * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hT n).le hs0
      rw [show (fun z => canonicalNormalizedContinuousMaxSquaredCoordinateJump
          (U n) ω start (T n * s) (a n) z i) = (fun _ => 0) from by
        funext z
        exact canonicalNormalizedContinuousMaxSquaredCoordinateJump_of_nonpos
          (U n) ω start hraw (a n) z i]
      exact integrable_const 0
  · intro i s hs
    obtain ⟨q, hq⟩ := exists_nat_gt (s : ℝ)
    have hvec : Tendsto (fun n => ∫ z, canonicalNormalizedContinuousMaxSquaredJump
        (U n) ω start (T n * (q : ℝ)) (a n) z
        ∂independentQuenchedLaw ω start) atTop (𝓝 0) := by
      have hsums : Summable (fun n => ∫ z, canonicalNormalizedMaxSquaredJump
          (U n) ω start (T n * (q : ℝ)) (a n) z
          ∂independentQuenchedLaw ω start) := by
        simpa using (hω q).1 0
      rw [show (fun n => ∫ z, canonicalNormalizedContinuousMaxSquaredJump
          (U n) ω start (T n * (q : ℝ)) (a n) z
          ∂independentQuenchedLaw ω start) = (fun n => ∫ z,
          canonicalNormalizedMaxSquaredJump (U n) ω start (T n * (q : ℝ)) (a n) z
          ∂independentQuenchedLaw ω start) from by
        funext n
        exact integral_congr_ae
          (ae_canonicalNormalizedContinuousMaxSquaredJump_eq_skeleton
            (U n) ω start (T n * (q : ℝ)) (a n))]
      exact hsums.tendsto_atTop_zero
    apply squeeze_zero (fun n => integral_nonneg fun z =>
      canonicalNormalizedContinuousMaxSquaredCoordinateJump_nonneg
        (U n) ω start (T n * (s : ℝ)) (a n) z i) (fun n => ?_) hvec
    calc
      (∫ z, canonicalNormalizedContinuousMaxSquaredCoordinateJump
          (U n) ω start (T n * (s : ℝ)) (a n) z i
          ∂independentQuenchedLaw ω start) ≤
          ∫ z, canonicalNormalizedContinuousMaxSquaredCoordinateJump
            (U n) ω start (T n * (q : ℝ)) (a n) z i
            ∂independentQuenchedLaw ω start := by
        apply integral_mono (hInt n i s) (hInt n i q)
        intro z
        apply canonicalNormalizedContinuousMaxSquaredCoordinateJump_mono_of_le
        exact mul_le_mul_of_nonneg_left hq.le (hT n).le
      _ ≤ ∫ z, canonicalNormalizedContinuousMaxSquaredJump
          (U n) ω start (T n * (q : ℝ)) (a n) z
          ∂independentQuenchedLaw ω start := by
        exact (integrable_and_integral_canonicalNormalizedContinuousMaxSquaredCoordinateJump_le
          (hu n) ω start (T n * (q : ℝ)) (a n)
          (mul_nonneg (hT n).le (Nat.cast_nonneg q))
          (integrable_correctorFourthJumpEnergy_of_bounded
            (hu n) (hB n) (hbound n) ω start (T n * (q : ℝ))) i).2

/-- **Common all-horizon real-path tail event.**  Every shifted squared
strict-left path-jump tail is summable at every positive real horizon, and
both the path maximum and its square tend to zero.  The path theorem at
integer horizons is intersected over the countable index set; monotonicity
then gives the statement at arbitrary real horizons, including terminal
arrivals through the exact Wave 87 identity. -/
theorem ae_quenchedRealPathMaxJump_all_horizons_of_annealed
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (H : ℕ → ℝ → WithLp 2 (ℝ × ℝ)) (T a : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (hT : ∀ n, 0 < T n) (hH : ∀ n, Continuous (H n)) (start : Lattice)
    (hsum : ∀ q : ℕ, Summable (fun n => annealedNormalizedMaxSquaredJump
      D (U n) start (T n * (q : ℝ)) (a n))) :
    ∀ᵐ ω ∂D.π, ∀ᵐ z ∂independentQuenchedLaw ω start,
      ∀ (i : Axis) (s : ℝ≥0), 0 < s →
        (∀ j : ℕ, Summable (fun n =>
          (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
            (U (n + j)) (H (n + j)) (T (n + j)) (a (n + j)) ω start z i) s) ^ 2)) ∧
        Tendsto (fun n => realPathMaxJump (normalizedAcceleratedCorrectedRealPath
          (U n) (H n) (T n) (a n) ω start z i) s) atTop (𝓝 0) ∧
        Tendsto (fun n => (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
          (U n) (H n) (T n) (a n) ω start z i) s) ^ 2) atTop (𝓝 0) := by
  have hpath (q : ℕ) (i : Axis) := ae_quenchedRealPathMaxJump_of_annealed
    D U B H T a hu hB hbound hT hH start i
    (s := (q + 1 : ℕ)) (by exact_mod_cast Nat.succ_pos q) (by
      simpa using hsum (q + 1))
  filter_upwards [ae_all_iff.2 (fun q => ae_all_iff.2 (fun i => hpath q i))] with ω hω
  filter_upwards [ae_all_iff.2 (fun q => ae_all_iff.2 (fun i => hω q i))] with z hz
  intro i s hs
  obtain ⟨q, hq⟩ := exists_nat_gt (s : ℝ)
  have hq0 : q ≠ 0 := by
    intro hq0
    subst q
    norm_num only [Nat.cast_zero] at hq
    exact (not_lt_of_ge s.2) hq
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
  have hsq : s < (r + 1 : ℕ) := by exact_mod_cast hq
  have hmajor := hz r i
  have hmono (n : ℕ) :
      realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) s ≤
      realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) (r + 1 : ℕ) :=
    realPathMaxJump_mono_of_le (U n) (hH n) (hT n) (a n) ω start z i hs
      (by exact_mod_cast Nat.succ_pos r) hsq.le
  have hsqmono (n : ℕ) :
      (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) s) ^ 2 ≤
      (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) (r + 1 : ℕ)) ^ 2 := by
    rw [realPathMaxJump_normalizedAcceleratedCorrectedRealPath_sq
        (U n) (hH n) (hT n) (a n) ω start z i hs,
      realPathMaxJump_normalizedAcceleratedCorrectedRealPath_sq
        (U n) (hH n) (hT n) (a n) ω start z i (by exact_mod_cast Nat.succ_pos r)]
    apply canonicalNormalizedContinuousMaxSquaredCoordinateJump_mono_of_le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsq.le) (hT n).le
  have hnonneg (n : ℕ) : 0 ≤ realPathMaxJump (normalizedAcceleratedCorrectedRealPath
      (U n) (H n) (T n) (a n) ω start z i) s := by
    rw [realPathMaxJump_normalizedAcceleratedCorrectedRealPath_eq_sqrt
      (U n) (hH n) (hT n) (a n) ω start z i hs]
    exact Real.sqrt_nonneg _
  refine ⟨fun j => ?_, squeeze_zero hnonneg (fun n => hmono n) hmajor.2.1,
    squeeze_zero (fun n => sq_nonneg _) (fun n => hsqmono n) hmajor.2.2⟩
  apply (hmajor.1 j).of_nonneg_of_le (fun n => sq_nonneg _)
  intro n
  exact hsqmono (n + j)

/-- The integer-horizon annealed budget also gives the literal real-path
expected-jump formulation on one common environment event. -/
theorem ae_correctedRealPathJumpCondition_of_annealed_integer_horizons
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (H : ℕ → ℝ → WithLp 2 (ℝ × ℝ)) (T a : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (hT : ∀ n, 0 < T n) (hH : ∀ n, Continuous (H n)) (start : Lattice)
    (hsum : ∀ q : ℕ, Summable (fun n => annealedNormalizedMaxSquaredJump
      D (U n) start (T n * (q : ℝ)) (a n))) :
    ∀ᵐ ω ∂D.π, CorrectedRealPathJumpCondition U H T a ω start := by
  filter_upwards [ae_correctedProcessJumpCondition_of_annealed_integer_horizons
    D U B T a hu hB hbound hT start hsum] with ω hω
  exact (correctedRealPathJumpCondition_iff U H T a hT hH ω start).2 hω

end

end SquareIce.FullPlaneWalk.ChangingFieldWhittJumpCondition
