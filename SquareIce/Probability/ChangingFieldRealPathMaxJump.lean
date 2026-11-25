/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ChangingFieldQuenchedMaximalJump
import SquareIce.Probability.CorrectedArrivalJumpDictionary
import SquareIce.Probability.WhittCoordinateJump
import SquareIce.Probability.WhittCorrectedBrownianApplication

/-!
# Literal bounded-horizon path jumps from changing-field maximal jumps

The finite skeleton maximum is identified with the literal `realPathMaxJump`
of each normalized, accelerated corrected coordinate.  An explicit positive
time change makes the uncountable path supremum reduce to the finite arrival
maximum, including an arrival at the right endpoint.  No finite-grid
approximation or vanishing-jump/tightness implication is hidden here.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

set_option maxHeartbeats 1000000

namespace SquareIce.FullPlaneWalk.ChangingFieldRealPathMaxJump

open InfiniteVolume
open InfiniteVolume.StationaryModel
open RealizedTrajectory RealizedTrajectory.Canonical
open SquareIce.FullPlaneWalk.CorrectedMaximalSquaredJump
open SquareIce.FullPlaneWalk.WhittCorrectedContinuousJump
open SquareIce.FullPlaneWalk.WhittCoordinateJump
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
open SquareIce.FullPlaneWalk.ChangingFieldMaximalJump

noncomputable section

/-- A nonexplosive clock accelerated by a positive real scalar. -/
def acceleratedCorrectedJumpClock (c : JumpClock) (T : ℝ) (hT : 0 < T) : JumpClock where
  jumpTime n := c.jumpTime n / T
  first_pos := div_pos c.first_pos hT
  strictMono := fun _ _ h => div_lt_div_of_pos_right (c.strictMono h) hT
  unbounded t := by
    obtain ⟨n, hn⟩ := c.unbounded (T * t)
    exact ⟨n, by rw [lt_div_iff₀ hT, mul_comm]; exact hn⟩

@[simp] lemma acceleratedCorrectedJumpClock_jumpTime
    (c : JumpClock) (T : ℝ) (hT : 0 < T) (n : ℕ) :
    (acceleratedCorrectedJumpClock c T hT).jumpTime n = c.jumpTime n / T := rfl

lemma acceleratedCorrectedJumpClock_count
    (c : JumpClock) (T : ℝ) (hT : 0 < T) (t : ℝ) :
    (acceleratedCorrectedJumpClock c T hT).count t = c.count (T * t) := by
  apply (Nat.find_eq_iff ((acceleratedCorrectedJumpClock c T hT).unbounded t)).2
  constructor
  · apply (lt_div_iff₀ hT).2
    nlinarith [c.lt_jumpTime_count (T * t)]
  · intro m hm
    have hle := c.jumpTime_le_of_lt_count (t := T * t) hm
    exact not_lt.mpr ((div_le_iff₀ hT).2 (by nlinarith [hle]))

lemma jumpTime_nonneg (c : JumpClock) (n : ℕ) : 0 ≤ c.jumpTime n :=
  c.first_pos.le.trans (c.strictMono.monotone (Nat.zero_le n))

lemma acceleratedCorrectedJumpClock_jumpTime_pos
    (c : JumpClock) (T : ℝ) (hT : 0 < T) (n : ℕ) :
    0 < (acceleratedCorrectedJumpClock c T hT).jumpTime n := by
  exact lt_of_lt_of_le (acceleratedCorrectedJumpClock c T hT).first_pos
    ((acceleratedCorrectedJumpClock c T hT).strictMono.monotone (Nat.zero_le n))

/-- The actual accelerated path written using the accelerated clock.  The
continuous compensator is evaluated at `T*t`, not at `t`. -/
noncomputable def clockAcceleratedCorrectedVectorPath
    (u : Environment → WithLp 2 (ℝ × ℝ)) (H : ℝ → WithLp 2 (ℝ × ℝ))
    (clock : JumpClock) (T : ℝ) (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (t : ℝ) :
    WithLp 2 (ℝ × ℝ) :=
  a⁻¹ • continuousCorrectedVectorPath u (fun r => H (T * r))
    (acceleratedCorrectedJumpClock clock T hT) ω start C t

lemma clockAcceleratedCorrectedVectorPath_eq
    (u : Environment → WithLp 2 (ℝ × ℝ)) (H : ℝ → WithLp 2 (ℝ × ℝ))
    (clock : JumpClock) (T : ℝ) (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (t : ℝ) :
    clockAcceleratedCorrectedVectorPath u H clock T hT a ω start C t =
      a⁻¹ • continuousCorrectedVectorPath u H clock ω start C (T * t) := by
  unfold clockAcceleratedCorrectedVectorPath continuousCorrectedVectorPath
  rw [acceleratedCorrectedJumpClock_count]

/-- Coordinate projection is linear, including at zero normalization. -/
private lemma planarCoordinate_sub (i : Axis) (x y : WithLp 2 (ℝ × ℝ)) :
    planarCoordinate i (x - y) = planarCoordinate i x - planarCoordinate i y := by
  fin_cases i <;> rfl

private lemma planarCoordinate_smul (i : Axis) (r : ℝ) (x : WithLp 2 (ℝ × ℝ)) :
    planarCoordinate i (r • x) = r * planarCoordinate i x := by
  fin_cases i <;> simp [planarCoordinate]

/-- The literal real coordinate path used by `realPathMaxJump`. -/
noncomputable def normalizedAcceleratedCorrectedRealPath
    (u : Environment → WithLp 2 (ℝ × ℝ)) (H : ℝ → WithLp 2 (ℝ × ℝ))
    (T a : ℝ) (ω : Environment) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) (i : Axis) (t : ℝ≥0) : ℝ :=
  planarCoordinate i (normalizedAcceleratedCorrectedPath u H T a ω start z (t : ℝ))

private lemma normalizedAcceleratedCorrectedRealPath_eq_clock
    (u : Environment → WithLp 2 (ℝ × ℝ)) (H : ℝ → WithLp 2 (ℝ × ℝ))
    {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) (i : Axis) :
    normalizedAcceleratedCorrectedRealPath u H T a ω start z i =
      fun t : ℝ≥0 => planarCoordinate i
        (clockAcceleratedCorrectedVectorPath u H (realizedJumpClock z.1) T hT a
          ω start z.2 (t : ℝ)) := by
  funext t
  unfold normalizedAcceleratedCorrectedRealPath normalizedAcceleratedCorrectedPath
    clockAcceleratedCorrectedVectorPath continuousCorrectedVectorPath
  rw [acceleratedCorrectedJumpClock_count]

private lemma tendsto_coe_nnreal_nhdsLT (x : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝[<] x) (𝓝[<] (x : ℝ)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (fun t : ℝ≥0 => (t : ℝ))
    (continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ht

private lemma continuous_planarCoordinate (i : Axis) :
    Continuous (planarCoordinate i) := by
  fin_cases i
  · change Continuous (fun x : WithLp 2 (ℝ × ℝ) => x.fst)
    exact WithLp.continuous_fst 2 ℝ ℝ
  · change Continuous (fun x : WithLp 2 (ℝ × ℝ) => x.snd)
    exact WithLp.continuous_snd 2 ℝ ℝ

private lemma leftLim_clockAcceleratedRealPath_jumpTime
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) (clock : JumpClock) {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (i : Axis) (k : ℕ) :
    let c := acceleratedCorrectedJumpClock clock T hT
    let t : ℝ≥0 := ⟨c.jumpTime k, jumpTime_nonneg c k⟩
    Function.leftLim (fun r : ℝ≥0 => planarCoordinate i
        (clockAcceleratedCorrectedVectorPath u H clock T hT a ω start C (r : ℝ))) t =
      planarCoordinate i (a⁻¹ • continuousCorrectedVectorLeftLimit u (fun r => H (T * r))
        c ω start C k) := by
  dsimp only
  let c := acceleratedCorrectedJumpClock clock T hT
  let t : ℝ≥0 := ⟨c.jumpTime k, jumpTime_nonneg c k⟩
  have ht : 0 < t := acceleratedCorrectedJumpClock_jumpTime_pos clock T hT k
  let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  apply leftLim_eq_of_tendsto
  have hcomp : Continuous (fun r => H (T * r)) := by fun_prop
  have hraw := tendsto_continuousCorrectedVectorPath_nhdsLT_jumpTime
    u hcomp c ω start C k
  have hscaled : Tendsto (fun r => clockAcceleratedCorrectedVectorPath
      u H clock T hT a ω start C r) (𝓝[<] c.jumpTime k)
      (𝓝 (a⁻¹ • continuousCorrectedVectorLeftLimit u (fun r => H (T * r))
        c ω start C k)) := hraw.const_smul a⁻¹
  exact ((continuous_planarCoordinate i).continuousAt.tendsto.comp hscaled).comp
    (tendsto_coe_nnreal_nhdsLT t)

private lemma leftLim_clockAcceleratedRealPath_of_ne_jumpTime
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) (clock : JumpClock) {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (i : Axis)
    {t : ℝ≥0} (ht : ∀ k, (t : ℝ) ≠
      (acceleratedCorrectedJumpClock clock T hT).jumpTime k) :
    Function.leftLim (fun r : ℝ≥0 => planarCoordinate i
        (clockAcceleratedCorrectedVectorPath u H clock T hT a ω start C (r : ℝ))) t =
      planarCoordinate i
        (clockAcceleratedCorrectedVectorPath u H clock T hT a ω start C (t : ℝ)) := by
  have hcomp : Continuous (fun r => H (T * r)) := by fun_prop
  have hraw := continuousAt_continuousCorrectedVectorPath_of_ne_jumpTime
    u hcomp (acceleratedCorrectedJumpClock clock T hT) ω start C ht
  have hscaled : ContinuousAt (fun r => clockAcceleratedCorrectedVectorPath
      u H clock T hT a ω start C r) (t : ℝ) := hraw.const_smul a⁻¹
  have hreal : ContinuousAt (fun r : ℝ≥0 => planarCoordinate i
      (clockAcceleratedCorrectedVectorPath u H clock T hT a ω start C (r : ℝ))) t :=
    ((continuous_planarCoordinate i).continuousAt.comp hscaled).comp
      continuous_subtype_val.continuousAt
  exact hreal.continuousWithinAt.leftLim_eq

private lemma clockAcceleratedRealPath_sub_leftLim_jumpTime
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) (clock : JumpClock) {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (i : Axis) (k : ℕ) :
    let c := acceleratedCorrectedJumpClock clock T hT
    let t : ℝ≥0 := ⟨c.jumpTime k, jumpTime_nonneg c k⟩
    (fun r : ℝ≥0 => planarCoordinate i
        (clockAcceleratedCorrectedVectorPath u H clock T hT a ω start C (r : ℝ))) t -
      Function.leftLim (fun r : ℝ≥0 => planarCoordinate i
        (clockAcceleratedCorrectedVectorPath u H clock T hT a ω start C (r : ℝ))) t =
      a⁻¹ * planarCoordinate i (continuousCorrectedVectorJump u ω start C k) := by
  dsimp only
  rw [leftLim_clockAcceleratedRealPath_jumpTime u hH clock hT a ω start C i k]
  unfold clockAcceleratedCorrectedVectorPath
  change planarCoordinate i (a⁻¹ • continuousCorrectedVectorPath u (fun r => H (T * r))
      (acceleratedCorrectedJumpClock clock T hT) ω start C
      ((acceleratedCorrectedJumpClock clock T hT).jumpTime k)) -
    planarCoordinate i (a⁻¹ • continuousCorrectedVectorLeftLimit u (fun r => H (T * r))
      (acceleratedCorrectedJumpClock clock T hT) ω start C k) = _
  rw [← planarCoordinate_sub, ← smul_sub,
    continuousCorrectedVectorPath_sub_leftLimit, planarCoordinate_smul]

private lemma abs_inv_mul_eq_sqrt_div_sq (a x : ℝ) :
    |a⁻¹ * x| = Real.sqrt (x ^ 2 / a ^ 2) := by
  rw [abs_mul, abs_inv, Real.sqrt_div (sq_nonneg x),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  simp only [div_eq_mul_inv]
  ring

private lemma abs_clockAcceleratedRealPath_jump_le_sqrt
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) (clock : JumpClock) {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (i : Axis)
    (s : ℝ≥0) (t : Set.Ioc (0 : ℝ≥0) s) :
    |(fun r : ℝ≥0 => planarCoordinate i
        (clockAcceleratedCorrectedVectorPath u H clock T hT a ω start C (r : ℝ))) t.1 -
      Function.leftLim (fun r : ℝ≥0 => planarCoordinate i
        (clockAcceleratedCorrectedVectorPath u H clock T hT a ω start C (r : ℝ))) t.1| ≤
      Real.sqrt (continuousMaxSquaredCoordinateJump u
        (acceleratedCorrectedJumpClock clock T hT) ω start C (s : ℝ) i / a ^ 2) := by
  let c := acceleratedCorrectedJumpClock clock T hT
  by_cases ht : ∀ k, (t.1 : ℝ) ≠ c.jumpTime k
  · rw [leftLim_clockAcceleratedRealPath_of_ne_jumpTime u hH clock hT a ω start C i ht,
      sub_self, abs_zero]
    exact Real.sqrt_nonneg _
  · push Not at ht
    obtain ⟨k, hk⟩ := ht
    have ht_eq : t.1 = (⟨c.jumpTime k, jumpTime_nonneg c k⟩ : ℝ≥0) := Subtype.ext hk
    have hktime : c.jumpTime k ≤ (s : ℝ) := by
      rw [← hk]
      exact_mod_cast t.2.2
    have hkcount : k < c.count (s : ℝ) := c.lt_count_of_jumpTime_le hktime
    rw [ht_eq, clockAcceleratedRealPath_sub_leftLim_jumpTime
      u hH clock hT a ω start C i k, abs_inv_mul_eq_sqrt_div_sq]
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ (sq_nonneg a)
    let p := planarCoordinate i (continuousCorrectedVectorJump u ω start C k)
    calc
      p ^ 2 = ‖p‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ = ((‖p‖₊ ^ 2 : ℝ≥0) : ℝ) := by simp
      _ ≤ ((((Finset.range (c.count (s : ℝ))).sup fun k =>
          ‖planarCoordinate i (continuousCorrectedVectorJump u ω start C k)‖₊ ^ 2) : ℝ≥0) : ℝ) := by
        exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun k =>
          ‖planarCoordinate i (continuousCorrectedVectorJump u ω start C k)‖₊ ^ 2)
          (Finset.mem_range.mpr hkcount))
      _ = continuousMaxSquaredCoordinateJump u c ω start C (s : ℝ) i := rfl

/-- The uncountable strict-left-jump supremum of the accelerated coordinate is
exactly the square root of its finite real-time arrival maximum.  The proof
uses positive acceleration and positive horizon; no grid approximation is
inserted. -/
theorem realPathMaxJump_clockAccelerated_eq_sqrt
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) (clock : JumpClock) {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (i : Axis)
    {s : ℝ≥0} (hs : 0 < s) :
    realPathMaxJump (fun r : ℝ≥0 => planarCoordinate i
        (clockAcceleratedCorrectedVectorPath u H clock T hT a ω start C (r : ℝ))) s =
      Real.sqrt (continuousMaxSquaredCoordinateJump u
        (acceleratedCorrectedJumpClock clock T hT) ω start C (s : ℝ) i / a ^ 2) := by
  let c := acceleratedCorrectedJumpClock clock T hT
  let X : ℝ≥0 → ℝ := fun r => planarCoordinate i
    (clockAcceleratedCorrectedVectorPath u H clock T hT a ω start C (r : ℝ))
  let M : ℝ := continuousMaxSquaredCoordinateJump u c ω start C (s : ℝ) i / a ^ 2
  let send : Set.Ioc (0 : ℝ≥0) s := ⟨s, hs, le_rfl⟩
  let : Nonempty (Set.Ioc (0 : ℝ≥0) s) := ⟨send⟩
  have hbound : ∀ y ∈ Set.range (fun t : Set.Ioc (0 : ℝ≥0) s =>
      |X t.1 - Function.leftLim X t.1|), y ≤ Real.sqrt M := by
    rintro y ⟨t, rfl⟩
    exact abs_clockAcceleratedRealPath_jump_le_sqrt
      u hH clock hT a ω start C i s t
  have hbdd : BddAbove (Set.range (fun t : Set.Ioc (0 : ℝ≥0) s =>
      |X t.1 - Function.leftLim X t.1|)) := ⟨Real.sqrt M, hbound⟩
  have hsup_le : sSup (Set.range (fun t : Set.Ioc (0 : ℝ≥0) s =>
      |X t.1 - Function.leftLim X t.1|)) ≤ Real.sqrt M :=
    csSup_le (Set.range_nonempty _) hbound
  have hnonneg : 0 ≤ sSup (Set.range (fun t : Set.Ioc (0 : ℝ≥0) s =>
      |X t.1 - Function.leftLim X t.1|)) := by
    exact (abs_nonneg (X send.1 - Function.leftLim X send.1)).trans
      (le_csSup hbdd (Set.mem_range_self send))
  change sSup (Set.range (fun t : Set.Ioc (0 : ℝ≥0) s =>
    |X t.1 - Function.leftLim X t.1|)) = Real.sqrt M
  apply le_antisymm hsup_le
  by_cases hN : c.count (s : ℝ) = 0
  · have hM : M = 0 := by simp [M, continuousMaxSquaredCoordinateJump, hN]
    rw [hM, Real.sqrt_zero]
    exact hnonneg
  · have hne : (Finset.range (c.count (s : ℝ))).Nonempty :=
      ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hN)⟩
    obtain ⟨k, hk, hsup⟩ := (Finset.range (c.count (s : ℝ))).exists_mem_eq_sup hne
      (fun k => ‖planarCoordinate i (continuousCorrectedVectorJump u ω start C k)‖₊ ^ 2)
    have hkcount : k < c.count (s : ℝ) := Finset.mem_range.mp hk
    have hktime : c.jumpTime k ≤ (s : ℝ) := c.jumpTime_le_of_lt_count hkcount
    have hkpos : 0 < c.jumpTime k := by
      exact lt_of_lt_of_le c.first_pos (c.strictMono.monotone (Nat.zero_le k))
    let tk : Set.Ioc (0 : ℝ≥0) s :=
      ⟨⟨c.jumpTime k, jumpTime_nonneg c k⟩, by exact_mod_cast hkpos, by exact_mod_cast hktime⟩
    have hmax : M = (planarCoordinate i (continuousCorrectedVectorJump u ω start C k)) ^ 2 /
        a ^ 2 := by
      unfold M continuousMaxSquaredCoordinateJump
      rw [hsup]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hmax, ← abs_inv_mul_eq_sqrt_div_sq]
    rw [← clockAcceleratedRealPath_sub_leftLim_jumpTime
      u hH clock hT a ω start C i k]
    exact le_csSup hbdd ⟨tk, rfl⟩

/-- Literal Whitt-path form of the arrival identity.  At accelerated horizon
`s`, the raw-time endpoint is exactly `T*s`; no change is made to `a`. -/
theorem realPathMaxJump_normalizedAcceleratedCorrectedRealPath_eq_sqrt
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) (i : Axis) {s : ℝ≥0} (hs : 0 < s) :
    realPathMaxJump (normalizedAcceleratedCorrectedRealPath u H T a ω start z i) s =
      Real.sqrt (canonicalNormalizedContinuousMaxSquaredCoordinateJump
        u ω start (T * (s : ℝ)) a z i) := by
  rw [normalizedAcceleratedCorrectedRealPath_eq_clock u H hT a ω start z i]
  rw [realPathMaxJump_clockAccelerated_eq_sqrt u hH (realizedJumpClock z.1)
    hT a ω start z.2 i hs]
  unfold canonicalNormalizedContinuousMaxSquaredCoordinateJump
    continuousMaxSquaredCoordinateJump
  rw [acceleratedCorrectedJumpClock_count]

/-- The squared literal Whitt path maximum is exactly the existing continuous
real-time normalized squared coordinate maximum. -/
theorem realPathMaxJump_normalizedAcceleratedCorrectedRealPath_sq
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) (i : Axis) {s : ℝ≥0} (hs : 0 < s) :
    (realPathMaxJump (normalizedAcceleratedCorrectedRealPath u H T a ω start z i) s) ^ 2 =
      canonicalNormalizedContinuousMaxSquaredCoordinateJump
        u ω start (T * (s : ℝ)) a z i := by
  rw [realPathMaxJump_normalizedAcceleratedCorrectedRealPath_eq_sqrt
    u hH hT a ω start z i hs]
  exact Real.sq_sqrt (canonicalNormalizedContinuousMaxSquaredCoordinateJump_nonneg
    u ω start (T * (s : ℝ)) a z i)

/-- **Changing-field quenched tails for the literal Whitt path jump.**  Under
exactly the Wave 86 annealed summability input at raw time `T_n*s`, every
shifted tail of the squared literal `realPathMaxJump` is summable on the common
quenched-path event.  Both the unsigned path maximum and its square tend to
zero there. -/
theorem ae_quenchedRealPathMaxJump_of_annealed
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (H : ℕ → ℝ → WithLp 2 (ℝ × ℝ)) (T a : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (hT : ∀ n, 0 < T n) (hH : ∀ n, Continuous (H n))
    (start : Lattice) (i : Axis) {s : ℝ≥0} (hs : 0 < s)
    (hsum : Summable (fun n => annealedNormalizedMaxSquaredJump
      D (U n) start (T n * (s : ℝ)) (a n))) :
    ∀ᵐ ω ∂D.π, ∀ᵐ z ∂independentQuenchedLaw ω start,
      (∀ j : ℕ, Summable (fun n =>
        (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
          (U (n + j)) (H (n + j)) (T (n + j)) (a (n + j)) ω start z i) s) ^ 2)) ∧
      Tendsto (fun n => realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) s) atTop (𝓝 0) ∧
      Tendsto (fun n => (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) s) ^ 2) atTop (𝓝 0) := by
  have htransfer := ae_quenchedMaxSquaredJump_summable_and_tendsto_of_annealed
    D U B hu hB hbound start (fun n => T n * (s : ℝ)) a
    (fun n => mul_nonneg (hT n).le s.2) hsum
  filter_upwards [htransfer] with ω hω
  have hcounts : ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ n : ℕ,
      canonicalNormalizedContinuousMaxSquaredJump (U n) ω start
        (T n * (s : ℝ)) (a n) z = canonicalNormalizedMaxSquaredJump
        (U n) ω start (T n * (s : ℝ)) (a n) z := by
    exact ae_all_iff.2 fun n => ae_canonicalNormalizedContinuousMaxSquaredJump_eq_skeleton
      (U n) ω start (T n * (s : ℝ)) (a n)
  filter_upwards [hω.2, hcounts] with z hz hzeq
  have hcoord_le (n : ℕ) :
      canonicalNormalizedContinuousMaxSquaredCoordinateJump (U n) ω start
        (T n * (s : ℝ)) (a n) z i ≤ canonicalNormalizedMaxSquaredJump
        (U n) ω start (T n * (s : ℝ)) (a n) z := by
    calc
      _ ≤ canonicalNormalizedContinuousMaxSquaredJump (U n) ω start
          (T n * (s : ℝ)) (a n) z :=
        canonicalNormalizedContinuousMaxSquaredCoordinateJump_le _ _ _ _ _ _ _
      _ = _ := hzeq n
  have hcoord : Tendsto (fun n =>
      canonicalNormalizedContinuousMaxSquaredCoordinateJump (U n) ω start
        (T n * (s : ℝ)) (a n) z i) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => canonicalNormalizedContinuousMaxSquaredCoordinateJump_nonneg
      (U n) ω start (T n * (s : ℝ)) (a n) z i) hcoord_le hz.2
  have hsquares : Tendsto (fun n => (realPathMaxJump
      (normalizedAcceleratedCorrectedRealPath (U n) (H n) (T n) (a n)
        ω start z i) s) ^ 2) atTop (𝓝 0) := by
    apply Tendsto.congr' (Eventually.of_forall fun n =>
      (realPathMaxJump_normalizedAcceleratedCorrectedRealPath_sq
        (U n) (hH n) (hT n) (a n) ω start z i hs).symm)
    exact hcoord
  refine ⟨fun j => ?_, ?_, hsquares⟩
  · apply (hz.1 j).of_nonneg_of_le (fun n => sq_nonneg _)
    intro n
    rw [realPathMaxJump_normalizedAcceleratedCorrectedRealPath_sq
      (U (n + j)) (hH (n + j)) (hT (n + j)) (a (n + j)) ω start z i hs]
    exact hcoord_le (n + j)
  · have heq : (fun n => realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) s) = fun n =>
        Real.sqrt (canonicalNormalizedContinuousMaxSquaredCoordinateJump
          (U n) ω start (T n * (s : ℝ)) (a n) z i) := by
      funext n
      exact realPathMaxJump_normalizedAcceleratedCorrectedRealPath_eq_sqrt
        (U n) (hH n) (hT n) (a n) ω start z i hs
    rw [heq]
    simpa only [Real.sqrt_zero] using hcoord.sqrt

end

end SquareIce.FullPlaneWalk.ChangingFieldRealPathMaxJump
