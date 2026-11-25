/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ChangingFieldWhittBoundedHorizon

/-!
# Nonzero-corrector client for bounded varying jump horizons

For a measurable observable `u` bounded by `B`, the existing corrected
fourth-jump budget is bounded by
`(16 + 256 * environmentFourthMoment D u) * t`. With dyadic raw time
`2^n*q` and paper normalization at scale `2^n`, the maximal normalized squared
jump is therefore dominated by a constant times `(1 / sqrt 2)^n`. This includes
a nonconstant horizontal-arrow corrector and still has the original nonzero
raw-walk jumps. The compensator in the explicit application is zero and continuous.

The alternating horizons `1/3,2,1/3,2,...` are a genuine nonconstant bounded
positive sequence. The application proves all shifted square-tail summability
and both path-jump limits along that sequence. One fixed arrow observable is not the unresolved changing-cell corrector,
and no tightness or FCLT is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

set_option maxHeartbeats 1000000

namespace SquareIce.FullPlaneWalk.ChangingFieldWhittBoundedHorizon

open InfiniteVolume
open InfiniteVolume.StationaryModel
open RealizedTrajectory RealizedTrajectory.Canonical
open SquareIce.FullPlaneWalk.CorrectedMaximalSquaredJump
open SquareIce.FullPlaneWalk.WhittCorrectedContinuousJump
open SquareIce.FullPlaneWalk.WhittCoordinateJump
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
open SquareIce.FullPlaneWalk.ChangingFieldMaximalJump
open SquareIce.FullPlaneWalk.ChangingFieldRealPathMaxJump
open SquareIce.FullPlaneWalk.ChangingFieldWhittJumpCondition

noncomputable section

/-- Fixed-time annealed jump bound for any measurable bounded corrector, with
its fourth moment retained. The raw-walk contribution `16*t` is not set to zero. -/
theorem annealedNormalizedMaxSquaredJump_bounded_corrector_scaled_le_of_nonneg_time
    (D : StationaryModel) (u : Environment → WithLp 2 (ℝ × ℝ)) {B : ℝ}
    (hu : Measurable u) (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (start : Lattice) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) :
    annealedNormalizedMaxSquaredJump D u start t (qpaperNormalization 1 s) ≤
      Real.sqrt ((16 + 256 * environmentFourthMoment D u) * t) / s := by
  have hmax := (integrable_and_annealedNormalizedMaxSquaredJump_le_sqrt
    D hu hB hbound start t (qpaperNormalization 1 s) ht).2
  have hmoment := fullPlaneAnnealedCorrectedFourthJumpMoment_le
    D hu hB hbound start t
  have hE : 0 ≤ environmentFourthMoment D u := environmentFourthMoment_nonneg D u
  have hC : 0 ≤ 16 + 256 * environmentFourthMoment D u := by positivity
  rw [TorusWalk.timeCut_of_nonneg ht] at hmoment
  rw [qpaperNormalization_pow_four zero_le_one hs.le, one_mul] at hmax
  calc
    _ ≤ Real.sqrt (fullPlaneAnnealedCorrectedFourthJumpMoment D u start t / s ^ 2) := hmax
    _ ≤ Real.sqrt (((16 + 256 * environmentFourthMoment D u) * t) / s ^ 2) := by
      apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_right _ (sq_nonneg s)
      calc
        _ ≤ 16 * t + 256 * t * environmentFourthMoment D u := hmoment
        _ = (16 + 256 * environmentFourthMoment D u) * t := by ring
    _ = Real.sqrt ((16 + 256 * environmentFourthMoment D u) * t) / s := by
      rw [Real.sqrt_div (mul_nonneg hC ht), Real.sqrt_sq hs.le]

private lemma sqrt_two_pow_div_two_pow_bounded_horizon (n : ℕ) :
    Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ n = (1 / Real.sqrt 2) ^ n := by
  have hsqrt : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hpos := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
    field_simp [ne_of_gt hpos]
    nlinarith
  induction n with
  | zero => norm_num
  | succ n ih =>
      simp only [pow_succ]
      rw [Real.sqrt_mul (pow_nonneg (by norm_num) n)]
      calc
        Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt 2 / ((2 : ℝ) ^ n * 2) =
            (Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ n) * (Real.sqrt 2 / 2) := by ring
        _ = (1 / Real.sqrt 2) ^ n * (Real.sqrt 2 / 2) := by rw [ih]
        _ = (1 / Real.sqrt 2) ^ n * (1 / Real.sqrt 2) := by rw [hsqrt]

/-- The exact geometric annealed majorant remains summable for every measurable
bounded corrector and every integer raw horizon. -/
theorem summable_annealedNormalizedMaxSquaredJump_bounded_corrector_dyadicTime_dyadicScale
    (D : StationaryModel) (u : Environment → WithLp 2 (ℝ × ℝ)) {B : ℝ}
    (hu : Measurable u) (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (start : Lattice) (q : ℕ) :
    Summable (fun n : ℕ => annealedNormalizedMaxSquaredJump D u
      start ((2 : ℝ) ^ n * (q : ℝ)) (qpaperNormalization 1 ((2 : ℝ) ^ n))) := by
  let C : ℝ := 16 + 256 * environmentFourthMoment D u
  have hE : 0 ≤ environmentFourthMoment D u := environmentFourthMoment_nonneg D u
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hlt : 1 < Real.sqrt (2 : ℝ) := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hnorm : ‖1 / Real.sqrt (2 : ℝ)‖ < 1 := by
    simp only [norm_div, norm_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg (2 : ℝ))]
    exact (div_lt_one hpos).2 hlt
  have hmajor : Summable (fun n : ℕ =>
      Real.sqrt (C * (q : ℝ)) * (1 / Real.sqrt 2) ^ n) :=
    (summable_geometric_of_norm_lt_one hnorm).mul_left _
  apply hmajor.of_nonneg_of_le
  · intro n
    exact annealedNormalizedMaxSquaredJump_nonneg _ _ _ _ _
  · intro n
    calc
      _ ≤ Real.sqrt (C * ((2 : ℝ) ^ n * (q : ℝ))) / (2 : ℝ) ^ n :=
        annealedNormalizedMaxSquaredJump_bounded_corrector_scaled_le_of_nonneg_time
          D u hu hB hbound start
            (mul_nonneg (pow_nonneg (by norm_num) n) (Nat.cast_nonneg q))
            (pow_pos (by norm_num) n)
      _ = Real.sqrt (C * (q : ℝ)) *
          (Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ n) := by
        rw [show C * ((2 : ℝ) ^ n * (q : ℝ)) = C * (q : ℝ) * (2 : ℝ) ^ n by ring,
          Real.sqrt_mul (mul_nonneg hC (Nat.cast_nonneg q))]
        ring
      _ = Real.sqrt (C * (q : ℝ)) * (1 / Real.sqrt 2) ^ n := by
        rw [sqrt_two_pow_div_two_pow_bounded_horizon]

/-- An actual environment observable: the first horizontal arrow at `x`, in
the first planar coordinate. It is nonconstant on every reversal pair. -/
def wave89ArrowCorrector (x : Lattice) (ω : Environment) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 ((arrow 0 ω x : ℝ), 0)

theorem measurable_wave89ArrowCorrector (x : Lattice) :
    Measurable (wave89ArrowCorrector x) := by
  apply (WithLp.measurable_toLp 2 (ℝ × ℝ)).comp
  exact (Int.cast_continuous.measurable.comp (measurable_arrow 0 x)).prodMk measurable_const

/-- The exact unit bound for the literal arrow observable. -/
theorem norm_wave89ArrowCorrector (x : Lattice) (ω : Environment) :
    ‖wave89ArrowCorrector x ω‖ = 1 := by
  change ‖WithLp.toLp 2 ((arrow 0 ω x : ℝ), (0 : ℝ))‖ = 1
  rw [WithLp.norm_toLp_fst, Real.norm_eq_abs]
  rcases arrow_pm 0 ω x with h | h <;> simp [h]

/-- Reversal changes this corrector's value at every environment: the client
is not a constant-observable/zero-corrector-increment specialization. -/
theorem wave89ArrowCorrector_reverse_ne (x : Lattice) (ω : Environment) :
    wave89ArrowCorrector x (reverse ω) ≠ wave89ArrowCorrector x ω := by
  intro h
  have hf := congrArg (fun y : WithLp 2 (ℝ × ℝ) => y.ofLp.fst) h
  change (arrow 0 (reverse ω) x : ℝ) = (arrow 0 ω x : ℝ) at hf
  rw [arrow_reverse] at hf
  have hz : (arrow 0 ω x : ℝ) = 0 := by
    norm_num only [Int.cast_neg] at hf
    linarith
  rcases arrow_pm 0 ω x with hpm | hpm <;> rw [hpm] at hz <;> norm_num at hz

/-- The explicit two-value accelerated horizon used in the client. -/
def wave89AlternatingHorizon : ℕ → ℝ≥0 :=
  fun n => if n % 2 = 0 then 1 / 3 else 2

@[simp] theorem wave89AlternatingHorizon_zero : wave89AlternatingHorizon 0 = 1 / 3 := by
  norm_num [wave89AlternatingHorizon]

@[simp] theorem wave89AlternatingHorizon_one : wave89AlternatingHorizon 1 = 2 := by
  norm_num [wave89AlternatingHorizon]

/-- **Nonzero-corrector bounded varying-horizon client.** At raw acceleration
`2^n`, paper normalization `qpaperNormalization 1 (2^n)`, zero continuous
compensator and the nonconstant horizontal-arrow corrector, the alternating horizons
`1/3,2,1/3,2,...` have all shifted squared path-jump tails summable and both
jump limits zero on the common AE event. -/
theorem ae_quenchedRealPathMaxJump_arrow_corrector_alternating_horizon
    (D : StationaryModel) (start : Lattice) :
    ∀ᵐ ω ∂D.π, ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ i : Axis,
      (∀ j : ℕ, Summable (fun n =>
        (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
          (wave89ArrowCorrector (0, 0)) (fun _ => 0)
          ((2 : ℝ) ^ (n + j)) (qpaperNormalization 1 ((2 : ℝ) ^ (n + j)))
          ω start z i) (wave89AlternatingHorizon (n + j))) ^ 2)) ∧
      Tendsto (fun n => realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (wave89ArrowCorrector (0, 0)) (fun _ => 0) ((2 : ℝ) ^ n)
        (qpaperNormalization 1 ((2 : ℝ) ^ n)) ω start z i)
        (wave89AlternatingHorizon n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (wave89ArrowCorrector (0, 0)) (fun _ => 0) ((2 : ℝ) ^ n)
        (qpaperNormalization 1 ((2 : ℝ) ^ n)) ω start z i)
        (wave89AlternatingHorizon n)) ^ 2) atTop (𝓝 0) := by
  let u : Environment → WithLp 2 (ℝ × ℝ) := wave89ArrowCorrector (0, 0)
  have hpos : ∀ n, 0 < wave89AlternatingHorizon n := by
    intro n
    simp only [wave89AlternatingHorizon]
    split <;> norm_num
  have hbound : ∀ n, wave89AlternatingHorizon n ≤ (2 : ℝ≥0) := by
    intro n
    simp only [wave89AlternatingHorizon]
    split
    · exact (div_le_iff₀ (by norm_num)).2 (by norm_num)
    · norm_num
  have h := ae_quenchedRealPathMaxJump_bounded_varying_horizons_of_annealed
    D (fun _ => u) (fun _ => 1) (fun _ _ => 0) (fun n => (2 : ℝ) ^ n)
    (fun n => qpaperNormalization 1 ((2 : ℝ) ^ n))
    (fun _ => measurable_wave89ArrowCorrector (0, 0)) (fun _ => zero_le_one)
    (fun _ ω => (norm_wave89ArrowCorrector (0, 0) ω).le)
    (fun n => pow_pos (by norm_num) n) (fun _ => continuous_const) start
    (fun q => summable_annealedNormalizedMaxSquaredJump_bounded_corrector_dyadicTime_dyadicScale
      D u (measurable_wave89ArrowCorrector (0, 0)) zero_le_one
      (fun ω => (norm_wave89ArrowCorrector (0, 0) ω).le) start q)
  filter_upwards [h] with ω hω
  filter_upwards [hω] with z hz
  intro i
  exact hz i 2 wave89AlternatingHorizon hpos hbound

end

end SquareIce.FullPlaneWalk.ChangingFieldWhittBoundedHorizon
