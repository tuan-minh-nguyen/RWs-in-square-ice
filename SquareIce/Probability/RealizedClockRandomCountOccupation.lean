/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RealizedClockFourthOccupation
import SquareIce.Probability.QuenchedJ1AnnealedEndpointFourth
import SquareIce.Probability.CorrectedArrivalJumpDictionary
import SquareIce.Probability.ContinuousCorrectedNaturalFiltration

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Random-count spatial compensation and unfinished occupation

At a deterministic nonnegative time `T`, the completed-clock decomposition has
spatial compensator indexed by the literal `realizedCount T`, and an unfinished
term in the literal current tiled state.  We bound the former by the realized
count itself and integrate its exact Poisson fourth moment.  We bound the
latter by the elapsed time in the current holding interval, including on the
regular fallback fibre, and integrate its deterministic fourth-power majorant.

The choice-path weights are not resampled or given a new independent law.
Their correlations remain inside each pathwise sum.  The fixed-completed-count
clock fluctuation is not re-estimated here: in particular this file makes no
random-count estimate for `tiledClockCompensated` or
`correctedRealClockCompensated`, no normalized-bracket limit, no tightness
claim, and no high-probability conclusion from an annealed mean alone.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.RealizedClockRandomCountOccupation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.RealizedClockFourthOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.FullPlaneWalk.CorrectedArrivalJumpDictionary
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell

/-- Evaluation of a measurable sequence at a measurable random natural index. -/
lemma measurable_nat_dependent_eval {Ω A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] (N : Ω → ℕ) (f : ℕ → Ω → A)
    (hN : Measurable N) (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x => f (N x) x) := by
  intro s hs
  have hpre : (fun x => f (N x) x) ⁻¹' s =
      ⋃ n, (N ⁻¹' {n}) ∩ (f n ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨N x, rfl, hx⟩
    · rintro ⟨n, rfl, hx⟩
      exact hx
  rw [hpre]
  exact MeasurableSet.iUnion fun n =>
    ((measurableSet_singleton n).preimage hN).inter (hs.preimage (hf n))

/-- Measurability of a real finite prefix sum with a random prefix length. -/
lemma measurable_nat_prefixSum {Ω : Type*} [MeasurableSpace Ω]
    (N : Ω → ℕ) (f : ℕ → Ω → ℝ) (hN : Measurable N)
    (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x => ∑ n ∈ Finset.range (N x), f n x) := by
  intro s hs
  have hpre : (fun x => ∑ n ∈ Finset.range (N x), f n x) ⁻¹' s =
      ⋃ m, (N ⁻¹' {m}) ∩
        ((fun x => ∑ n ∈ Finset.range m, f n x) ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨N x, rfl, hx⟩
    · rintro ⟨m, rfl, hx⟩
      exact hx
  rw [hpre]
  apply MeasurableSet.iUnion
  intro m
  apply MeasurableSet.inter ((measurableSet_singleton m).preimage hN)
  apply hs.preimage
  exact Finset.measurable_sum _ (fun n _hn => hf n)

/-- Every holding start of a nonexplosive clock is nonnegative. -/
lemma holdingStart_nonneg (c : JumpClock) (n : ℕ) :
    0 ≤ c.holdingStart n := by
  cases n with
  | zero => rfl
  | succ n =>
      exact c.first_pos.le.trans (c.strictMono.monotone (Nat.zero_le n))

/-- The start of the holding interval containing a nonnegative time is at most
that time, with a jump at the time included in the completed prefix. -/
lemma holdingStart_count_le (c : JumpClock) {t : ℝ} (ht : 0 ≤ t) :
    c.holdingStart (c.count t) ≤ t := by
  cases hcount : c.count t with
  | zero => simpa [hcount, JumpClock.holdingStart] using ht
  | succ n =>
      have hb := (c.count_eq_succ_iff t n).1 hcount
      simpa [hcount, JumpClock.holdingStart] using hb.1

/-- The elapsed part of the current holding interval is between zero and the
terminal time, on good and fallback clock fibres alike. -/
lemma abs_unfinishedElapsed_le (c : JumpClock) {t : ℝ} (ht : 0 ≤ t) :
    |t - c.holdingStart (c.count t)| ≤ t := by
  rw [abs_of_nonneg (sub_nonneg.mpr (holdingStart_count_le c ht))]
  exact sub_le_self t (holdingStart_nonneg c (c.count t))

/-- Fourth powers preserve an absolute-value majorant. -/
lemma pow_four_le_of_abs_le {x y : ℝ} (hxy : |x| ≤ y) : x ^ 4 ≤ y ^ 4 := by
  calc
    x ^ 4 = |x| ^ 4 :=
      (abs_of_nonneg (by positivity)).symm.trans (abs_pow x 4)
    _ ≤ y ^ 4 := pow_le_pow_left₀ (abs_nonneg x) hxy 4

/-- The actual spatial compensator after the random number of jumps completed
by `T`. -/
def realizedSpatialCompensator (U : Rect) (a : Environment × GridOffset U)
    (start : Lattice) (Φ : Environment × GridOffset U → ℝ) (T : ℝ≥0)
    (z : QuenchedSpace) : ℝ :=
  tiledClockSpatialCompensator U a start Φ (realizedCount z.1 T) z

/-- The literal unfinished occupation contribution at `T`, in the same tiled
state and with the same sign as in the exact occupation identity. -/
def realizedUnfinishedOccupation (U : Rect) (a : Environment × GridOffset U)
    (start : Lattice) (Φ : Environment × GridOffset U → ℝ) (T : ℝ≥0)
    (z : QuenchedSpace) : ℝ :=
  ((T : ℝ) - (realizedJumpClock z.1).holdingStart (realizedCount z.1 T)) *
    Φ (tiledSkeletonState U a start z.2 (realizedCount z.1 T))

/-- The two definitions above are literally the two non-clock-fluctuation terms
in the established exact occupation identity. -/
theorem integral_realizedTiledOccupation_eq_compensated_add_realized_terms
    (U : Rect) (a : Environment × GridOffset U) (start : Lattice)
    (Φ : Environment × GridOffset U → ℝ) (T : ℝ≥0) (z : QuenchedSpace)
    (hg : GoodRateTwoGaps z.1) :
    (∫ u, Φ (tiledSkeletonState U a start z.2
      ((realizedJumpClock z.1).count u)) ∂(volume.restrict (Set.Ioc 0 (T : ℝ)))) =
      tiledClockCompensated U a start Φ (realizedCount z.1 T) z +
        realizedSpatialCompensator U a start Φ T z +
        realizedUnfinishedOccupation U a start Φ T z := by
  rcases a with ⟨ω, θ⟩
  unfold realizedSpatialCompensator realizedUnfinishedOccupation ClockBridge.realizedCount
  convert (integral_realizedTiledOccupation_eq_compensated_add_spatial_add_unfinished
    U ω θ start Φ z T.2 hg) using 1 <;> rfl

/-- The random-count spatial compensator is measurable on the original
quenched product. -/
lemma measurable_realizedSpatialCompensator (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice)
    (Φ : Environment × GridOffset U → ℝ) (hΦmeas : Measurable Φ) (T : ℝ≥0) :
    Measurable (realizedSpatialCompensator U a start Φ T) := by
  have hN : Measurable (fun z : QuenchedSpace => realizedCount z.1 T) :=
    (measurable_realizedCount T).comp measurable_fst
  have hweight (k : ℕ) : Measurable (fun z : QuenchedSpace =>
      Φ (tiledSkeletonState U a start z.2 k)) :=
    hΦmeas.comp ((measurable_tiledSkeletonProcess_at U a start k).comp measurable_snd)
  unfold realizedSpatialCompensator tiledClockSpatialCompensator
  exact measurable_const.mul (measurable_nat_prefixSum _ _ hN hweight)

/-- The terminal holding start and terminal tiled state are evaluated at the
same actual random count. -/
lemma measurable_realizedUnfinishedOccupation (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice)
    (Φ : Environment × GridOffset U → ℝ) (hΦmeas : Measurable Φ) (T : ℝ≥0) :
    Measurable (realizedUnfinishedOccupation U a start Φ T) := by
  have hN : Measurable (fun z : QuenchedSpace => realizedCount z.1 T) :=
    (measurable_realizedCount T).comp measurable_fst
  have hstartAt (n : ℕ) : Measurable (fun z : QuenchedSpace =>
      (realizedJumpClock z.1).holdingStart n) := by
    cases n with
    | zero =>
        simpa only [JumpClock.holdingStart] using
          (measurable_const : Measurable (fun _ : QuenchedSpace => (0 : ℝ)))
    | succ n =>
        exact (measurable_realizedJumpTime n).comp measurable_fst
  have hstart : Measurable (fun z : QuenchedSpace =>
      (realizedJumpClock z.1).holdingStart (realizedCount z.1 T)) :=
    measurable_nat_dependent_eval _ _ hN hstartAt
  have hweight (k : ℕ) : Measurable (fun z : QuenchedSpace =>
      Φ (tiledSkeletonState U a start z.2 k)) :=
    hΦmeas.comp ((measurable_tiledSkeletonProcess_at U a start k).comp measurable_snd)
  have hterminal : Measurable (fun z : QuenchedSpace =>
      Φ (tiledSkeletonState U a start z.2 (realizedCount z.1 T))) :=
    measurable_nat_dependent_eval _ _ hN hweight
  exact (measurable_const.sub hstart).mul hterminal

/-- Pathwise count bound for the spatial compensator; no cancellation between
spatial states is assumed. -/
lemma abs_realizedSpatialCompensator_le (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice)
    (Φ : Environment × GridOffset U → ℝ) {B : ℝ} (hB : ∀ b, ‖Φ b‖ ≤ B)
    (T : ℝ≥0) (z : QuenchedSpace) :
    |realizedSpatialCompensator U a start Φ T z| ≤
      (1 / 2 : ℝ) * (realizedCount z.1 T : ℝ) * B := by
  have hN : 0 ≤ (realizedCount z.1 T : ℝ) := Nat.cast_nonneg _
  unfold realizedSpatialCompensator tiledClockSpatialCompensator
  calc
    |(1 / 2 : ℝ) * ∑ k ∈ Finset.range (realizedCount z.1 T),
        Φ (tiledSkeletonState U a start z.2 k)| =
        (1 / 2 : ℝ) * |∑ k ∈ Finset.range (realizedCount z.1 T),
          Φ (tiledSkeletonState U a start z.2 k)| := by
      rw [abs_mul]
      norm_num
    _ ≤ (1 / 2 : ℝ) * ∑ k ∈ Finset.range (realizedCount z.1 T),
        |Φ (tiledSkeletonState U a start z.2 k)| := by
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∑ _k ∈ Finset.range (realizedCount z.1 T), B := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun k _hk => by
        simpa only [Real.norm_eq_abs] using hB (tiledSkeletonState U a start z.2 k)
    _ = (1 / 2 : ℝ) * (realizedCount z.1 T : ℝ) * B := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- Pathwise elapsed-time bound for the literal unfinished occupation term. -/
lemma abs_realizedUnfinishedOccupation_le (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice)
    (Φ : Environment × GridOffset U → ℝ) {B : ℝ} (hB : ∀ b, ‖Φ b‖ ≤ B)
    (T : ℝ≥0) (z : QuenchedSpace) :
    |realizedUnfinishedOccupation U a start Φ T z| ≤ (T : ℝ) * B := by
  unfold realizedUnfinishedOccupation
  rw [abs_mul]
  exact mul_le_mul (abs_unfinishedElapsed_le (realizedJumpClock z.1) T.2)
    (by simpa only [Real.norm_eq_abs] using
      hB (tiledSkeletonState U a start z.2 (realizedCount z.1 T)))
    (abs_nonneg _) T.2

/-- Fourth-power spatial bound with the Poisson count kept as a random factor. -/
lemma realizedSpatialCompensator_pow_four_le (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice)
    (Φ : Environment × GridOffset U → ℝ) {B : ℝ} (hB : ∀ b, ‖Φ b‖ ≤ B)
    (T : ℝ≥0) (z : QuenchedSpace) :
    (realizedSpatialCompensator U a start Φ T z) ^ 4 ≤
      ((1 / 16 : ℝ) * B ^ 4) * (realizedCount z.1 T : ℝ) ^ 4 := by
  calc
    (realizedSpatialCompensator U a start Φ T z) ^ 4 ≤
        ((1 / 2 : ℝ) * (realizedCount z.1 T : ℝ) * B) ^ 4 :=
      pow_four_le_of_abs_le (abs_realizedSpatialCompensator_le U a start Φ hB T z)
    _ = ((1 / 16 : ℝ) * B ^ 4) * (realizedCount z.1 T : ℝ) ^ 4 := by ring

/-- Fourth-power bound for the unfinished holding contribution. -/
lemma realizedUnfinishedOccupation_pow_four_le (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice)
    (Φ : Environment × GridOffset U → ℝ) {B : ℝ} (hB : ∀ b, ‖Φ b‖ ≤ B)
    (T : ℝ≥0) (z : QuenchedSpace) :
    (realizedUnfinishedOccupation U a start Φ T z) ^ 4 ≤ ((T : ℝ) * B) ^ 4 :=
  pow_four_le_of_abs_le (abs_realizedUnfinishedOccupation_le U a start Φ hB T z)

/-- A fourth-moment Markov bound needing only the displayed integrability,
rather than a stronger fixed-count or independent-trajectory premise. -/
theorem measureReal_abs_le_of_integrable_fourth {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf4 : Integrable (fun ω => f ω ^ 4) μ)
    {K x : ℝ} (hx : 0 < x) (hmoment : (∫ ω, f ω ^ 4 ∂μ) ≤ K) :
    μ.real {ω | x ≤ |f ω|} ≤ K / x ^ 4 := by
  have hsubset : {ω | x ≤ |f ω|} ⊆ {ω | x ^ 4 ≤ f ω ^ 4} := by
    intro ω hω
    change x ≤ |f ω| at hω
    change x ^ 4 ≤ f ω ^ 4
    calc
      x ^ 4 ≤ |f ω| ^ 4 := pow_le_pow_left₀ hx.le hω 4
      _ = f ω ^ 4 := (abs_pow (f ω) 4).symm.trans (abs_of_nonneg (by positivity))
  have hreal : μ.real {ω | x ≤ |f ω|} ≤ μ.real {ω | x ^ 4 ≤ f ω ^ 4} :=
    measureReal_mono hsubset (measure_ne_top _ _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω => f ω ^ 4)
    (ae_of_all _ (fun ω => by positivity)) hf4 (x ^ 4)
  apply (le_div_iff₀ (by positivity : 0 < x ^ 4)).2
  calc
    μ.real {ω | x ≤ |f ω|} * x ^ 4 ≤ μ.real {ω | x ^ 4 ≤ f ω ^ 4} * x ^ 4 :=
      mul_le_mul_of_nonneg_right hreal (by positivity)
    _ = x ^ 4 * μ.real {ω | x ^ 4 ≤ f ω ^ 4} := by ring
    _ ≤ ∫ ω, f ω ^ 4 ∂μ := hmarkov
    _ ≤ K := hmoment

/-- The spatial compensator's fourth power is integrable on the original
quenched law, with the actual Poisson count as dominator. -/
lemma integrable_realizedSpatialCompensator_fourth (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice)
    (Φ : Environment × GridOffset U → ℝ) (hΦmeas : Measurable Φ)
    {B : ℝ} (hB : ∀ b, ‖Φ b‖ ≤ B) (T : ℝ≥0) :
    Integrable (fun z => (realizedSpatialCompensator U a start Φ T z) ^ 4)
      (independentQuenchedLaw (a.1) start) := by
  have hN : Integrable (fun z : QuenchedSpace => (realizedCount z.1 T : ℝ) ^ 4)
      (independentQuenchedLaw a.1 start) :=
    (integrable_realizedCount_fourth T).comp_fst (skeletonLaw a.1 start)
  apply Integrable.mono' (hN.const_mul ((1 / 16 : ℝ) * B ^ 4))
    (((measurable_realizedSpatialCompensator U a start Φ hΦmeas T).pow_const 4).aestronglyMeasurable)
  filter_upwards with z
  rw [Real.norm_of_nonneg (by positivity)]
  exact realizedSpatialCompensator_pow_four_le U a start Φ hB T z

/-- **Random-count spatial fourth moment.**  The right side is the exact
realized-Poisson fourth moment, not a power of the annealed mean. -/
theorem integral_realizedSpatialCompensator_fourth_le (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice)
    (Φ : Environment × GridOffset U → ℝ) (hΦmeas : Measurable Φ)
    {B : ℝ} (hB : ∀ b, ‖Φ b‖ ≤ B) (T : ℝ≥0) :
    (∫ z, (realizedSpatialCompensator U a start Φ T z) ^ 4
      ∂independentQuenchedLaw a.1 start) ≤
      ((1 / 16 : ℝ) * B ^ 4) *
        ((2 * (T : ℝ)) ^ 4 + 6 * (2 * (T : ℝ)) ^ 3 +
          7 * (2 * (T : ℝ)) ^ 2 + 2 * (T : ℝ)) := by
  let P := independentQuenchedLaw a.1 start
  have hN : Integrable (fun z : QuenchedSpace => (realizedCount z.1 T : ℝ) ^ 4) P :=
    (integrable_realizedCount_fourth T).comp_fst (skeletonLaw a.1 start)
  have hNint : (∫ z : QuenchedSpace, (realizedCount z.1 T : ℝ) ^ 4 ∂P) =
      (2 * (T : ℝ)) ^ 4 + 6 * (2 * (T : ℝ)) ^ 3 +
        7 * (2 * (T : ℝ)) ^ 2 + 2 * (T : ℝ) := by
    change (∫ z : QuenchedSpace, (realizedCount z.1 T : ℝ) ^ 4
      ∂independentQuenchedLaw a.1 start) = _
    rw [independentQuenchedLaw, integral_prod _ hN]
    simpa only [integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul] using
      (integral_realizedCount_fourth T)
  calc
    (∫ z, (realizedSpatialCompensator U a start Φ T z) ^ 4 ∂P) ≤
        ∫ z : QuenchedSpace, ((1 / 16 : ℝ) * B ^ 4) *
          (realizedCount z.1 T : ℝ) ^ 4 ∂P := by
      apply integral_mono
      · exact integrable_realizedSpatialCompensator_fourth U a start Φ hΦmeas hB T
      · exact hN.const_mul ((1 / 16 : ℝ) * B ^ 4)
      · exact realizedSpatialCompensator_pow_four_le U a start Φ hB T
    _ = ((1 / 16 : ℝ) * B ^ 4) *
        ((2 * (T : ℝ)) ^ 4 + 6 * (2 * (T : ℝ)) ^ 3 +
          7 * (2 * (T : ℝ)) ^ 2 + 2 * (T : ℝ)) := by
      rw [integral_const_mul, hNint]

/-- Actual high-probability spatial-compensator estimate at deterministic `T`. -/
theorem measureReal_realizedSpatialCompensator_abs_le (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice)
    (Φ : Environment × GridOffset U → ℝ) (hΦmeas : Measurable Φ)
    {B : ℝ} (hB : ∀ b, ‖Φ b‖ ≤ B) (T : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    (independentQuenchedLaw a.1 start).real
      {z | x ≤ |realizedSpatialCompensator U a start Φ T z|} ≤
        (((1 / 16 : ℝ) * B ^ 4) *
          ((2 * (T : ℝ)) ^ 4 + 6 * (2 * (T : ℝ)) ^ 3 +
            7 * (2 * (T : ℝ)) ^ 2 + 2 * (T : ℝ))) / x ^ 4 := by
  exact measureReal_abs_le_of_integrable_fourth
    (integrable_realizedSpatialCompensator_fourth U a start Φ hΦmeas hB T) hx
    (integral_realizedSpatialCompensator_fourth_le U a start Φ hΦmeas hB T)

/-- The literal unfinished fourth power is integrable by its deterministic
horizon/observable majorant. -/
lemma integrable_realizedUnfinishedOccupation_fourth (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice)
    (Φ : Environment × GridOffset U → ℝ) (hΦmeas : Measurable Φ)
    {B : ℝ} (hB : ∀ b, ‖Φ b‖ ≤ B) (T : ℝ≥0) :
    Integrable (fun z => (realizedUnfinishedOccupation U a start Φ T z) ^ 4)
      (independentQuenchedLaw a.1 start) := by
  apply Integrable.mono' (integrable_const (((T : ℝ) * B) ^ 4))
    (((measurable_realizedUnfinishedOccupation U a start Φ hΦmeas T).pow_const 4).aestronglyMeasurable)
  filter_upwards with z
  rw [Real.norm_of_nonneg (by positivity)]
  exact realizedUnfinishedOccupation_pow_four_le U a start Φ hB T z

/-- Fourth-moment budget for the exact unfinished occupation contribution. -/
theorem integral_realizedUnfinishedOccupation_fourth_le (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice)
    (Φ : Environment × GridOffset U → ℝ) (hΦmeas : Measurable Φ)
    {B : ℝ} (hB : ∀ b, ‖Φ b‖ ≤ B) (T : ℝ≥0) :
    (∫ z, (realizedUnfinishedOccupation U a start Φ T z) ^ 4
      ∂independentQuenchedLaw a.1 start) ≤ ((T : ℝ) * B) ^ 4 := by
  calc
    (∫ z, (realizedUnfinishedOccupation U a start Φ T z) ^ 4
      ∂independentQuenchedLaw a.1 start) ≤
        ∫ _z : QuenchedSpace, ((T : ℝ) * B) ^ 4 ∂independentQuenchedLaw a.1 start := by
      exact integral_mono
        (integrable_realizedUnfinishedOccupation_fourth U a start Φ hΦmeas hB T)
        (integrable_const _) (realizedUnfinishedOccupation_pow_four_le U a start Φ hB T)
    _ = ((T : ℝ) * B) ^ 4 := by simp

/-- Actual high-probability estimate for the literal unfinished holding term. -/
theorem measureReal_realizedUnfinishedOccupation_abs_le (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice)
    (Φ : Environment × GridOffset U → ℝ) (hΦmeas : Measurable Φ)
    {B : ℝ} (hB : ∀ b, ‖Φ b‖ ≤ B) (T : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    (independentQuenchedLaw a.1 start).real
      {z | x ≤ |realizedUnfinishedOccupation U a start Φ T z|} ≤
        ((T : ℝ) * B) ^ 4 / x ^ 4 := by
  exact measureReal_abs_le_of_integrable_fourth
    (integrable_realizedUnfinishedOccupation_fourth U a start Φ hΦmeas hB T) hx
    (integral_realizedUnfinishedOccupation_fourth_le U a start Φ hΦmeas hB T)

/-- Combined tail of the two non-clock-fluctuation terms.  The union bound is
used directly, so their dependence on the same prefix and current state needs
no independence assumption. -/
theorem measureReal_realizedSpatial_add_unfinished_abs_le (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice)
    (Φ : Environment × GridOffset U → ℝ) (hΦmeas : Measurable Φ)
    {B : ℝ} (hB : ∀ b, ‖Φ b‖ ≤ B) (T : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    (independentQuenchedLaw a.1 start).real
      {z | x ≤ |realizedSpatialCompensator U a start Φ T z +
        realizedUnfinishedOccupation U a start Φ T z|} ≤
      (((1 / 16 : ℝ) * B ^ 4) *
        ((2 * (T : ℝ)) ^ 4 + 6 * (2 * (T : ℝ)) ^ 3 +
          7 * (2 * (T : ℝ)) ^ 2 + 2 * (T : ℝ))) / (x / 2) ^ 4 +
        ((T : ℝ) * B) ^ 4 / (x / 2) ^ 4 := by
  let P := independentQuenchedLaw a.1 start
  let S := realizedSpatialCompensator U a start Φ T
  let R := realizedUnfinishedOccupation U a start Φ T
  have hsubset : {z | x ≤ |S z + R z|} ⊆
      {z | x / 2 ≤ |S z|} ∪ {z | x / 2 ≤ |R z|} := by
    intro z hz
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h
    have htriangle := abs_add_le (S z) (R z)
    change x ≤ |S z + R z| at hz
    linarith
  calc
    P.real {z | x ≤ |S z + R z|} ≤
        P.real ({z | x / 2 ≤ |S z|} ∪ {z | x / 2 ≤ |R z|}) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ P.real {z | x / 2 ≤ |S z|} + P.real {z | x / 2 ≤ |R z|} :=
      measureReal_union_le _ _
    _ ≤ (((1 / 16 : ℝ) * B ^ 4) *
        ((2 * (T : ℝ)) ^ 4 + 6 * (2 * (T : ℝ)) ^ 3 +
          7 * (2 * (T : ℝ)) ^ 2 + 2 * (T : ℝ))) / (x / 2) ^ 4 +
        ((T : ℝ) * B) ^ 4 / (x / 2) ^ 4 := by
      apply add_le_add
      · exact measureReal_realizedSpatialCompensator_abs_le U a start Φ hΦmeas hB T
          (by positivity)
      · exact measureReal_realizedUnfinishedOccupation_abs_le U a start Φ hΦmeas hB T
          (by positivity)

end

end SquareIce.FullPlaneWalk.RealizedClockRandomCountOccupation
