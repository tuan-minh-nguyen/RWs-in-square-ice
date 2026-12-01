/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2ForwardRealTimeGridMaximal
import SquareIce.Probability.NormalizedContinuousTimeMaximal

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Real-interval maximal control of the forward qfb residual

Nested dyadic real-time grids and the literal residual's right-continuity pass
the accepted finite-grid maximal estimate to the whole interval `[0,T]`.
The terminal completed-arrival bracket and the unfinished-drift bound are
unchanged.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Analysis.O2ForwardRealIntervalMaximal

noncomputable section

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealizedClockRandomCountOccupation
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.ContinuousTimeMaximal
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2ForwardRealTimeGridMaximal

/-- The literal occupation primitive is continuous on nonnegative real time.
Its density is the actual tiled skeleton state subordinated by the realized
clock; no continuity of that density is assumed. -/
theorem continuous_qfbCurrentOccupation_nnreal {U : Rect}
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (z : QuenchedSpace) :
    Continuous (fun t : ℝ≥0 => qfbCurrentOccupation U Φ a start (t : ℝ) z) := by
  let c := realizedJumpClock z.1
  let A : ℕ → ℝ := fun k => Φ (tiledSkeletonState U a start z.2 k)
  have hR : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, A (c.count u)) :=
    intervalIntegral.continuous_primitive
      (fun s t => c.intervalIntegrable_subordinate A s t) 0
  apply Continuous.congr (hR.comp NNReal.continuous_coe)
  intro t
  change (∫ u in (0 : ℝ)..(t : ℝ), A (c.count u)) =
    qfbCurrentOccupation U Φ a start (t : ℝ) z
  rw [qfbCurrentOccupation, intervalIntegral.integral_of_le t.coe_nonneg]
  rfl

/-- Every literal forward residual path is right-continuous on nonnegative
real time.  The completed jump sum is clock-subordinated and càdlàg, while
its occupied holding-drift primitive is continuous. -/
theorem continuousWithinAt_qfbForwardResidual_Ioi {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (z : QuenchedSpace)
    (t : ℝ≥0) :
    ContinuousWithinAt (fun u : ℝ≥0 => qfbForwardResidual U V a start (u : ℝ) z)
      (Set.Ioi t) t := by
  let c := realizedJumpClock z.1
  let A : ℕ → ℝ := fun k => qfbSignedJumpSum U V a start k z.2
  have hR := (c.isCadlagPath_subordinate A).1 (t : ℝ)
  have hjump : ContinuousWithinAt
      (fun u : ℝ≥0 => qfbSignedJumpSum U V a start (c.count (u : ℝ)) z.2)
      (Set.Ioi t) t := by
    exact hR.comp NNReal.continuous_coe.continuousAt.continuousWithinAt
      (fun _u hu => hu)
  have hocc : ContinuousWithinAt (fun u : ℝ≥0 =>
      qfbCurrentOccupation U (qfbForwardCompensator U V) a start (u : ℝ) z)
      (Set.Ioi t) t :=
    (continuous_qfbCurrentOccupation_nnreal
      (qfbForwardCompensator U V) a start z).continuousAt.continuousWithinAt
  change ContinuousWithinAt (fun u : ℝ≥0 =>
    qfbSignedJumpSum U V a start (c.count (u : ℝ)) z.2 -
      qfbCurrentOccupation U (qfbForwardCompensator U V) a start (u : ℝ) z)
    (Set.Ioi t) t
  exact hjump.sub hocc

/-- The nested level-`n` dyadic partition of the literal nonnegative
horizon, including both endpoints. -/
def qfbForwardDyadicTimes (T : ℝ≥0) (n : ℕ) : Finset ℝ≥0 :=
  (Finset.range (2 ^ n + 1)).image (dyadicGridTime 0 T n)

lemma qfbForwardDyadicTimes_nonempty (T : ℝ≥0) (n : ℕ) :
    (qfbForwardDyadicTimes T n).Nonempty := by
  refine ⟨dyadicGridTime 0 T n 0, ?_⟩
  exact Finset.mem_image.mpr ⟨0, by simp, rfl⟩

lemma qfbForwardDyadicTimes_mem (T : ℝ≥0) (n k : ℕ)
    (hk : k ∈ Finset.range (2 ^ n + 1)) :
    dyadicGridTime 0 T n k ∈ qfbForwardDyadicTimes T n :=
  Finset.mem_image.mpr ⟨k, hk, rfl⟩

lemma qfbForwardDyadicTimes_le {T : ℝ≥0} {n : ℕ} {t : ℝ≥0}
    (ht : t ∈ qfbForwardDyadicTimes T n) : t ≤ T := by
  rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
  have hkn : k ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  calc
    dyadicGridTime 0 T n k ≤ dyadicGridTime 0 T n (2 ^ n) :=
      monotone_dyadicGridTime 0 T n hkn
    _ = T := dyadicGridTime_terminal (by simp) n

/-- Squared running maximum on one dyadic grid, in complete-lattice form. -/
private noncomputable def qfbForwardDyadicMaxSq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (n : ℕ) (z : QuenchedSpace) : ℝ≥0∞ :=
  ⨆ k ∈ Finset.range (2 ^ n + 1), ENNReal.ofReal
    ‖qfbForwardResidual U V a start (dyadicGridTime 0 T n k : ℝ) z‖ ^ 2

/-- The literal uncountable interval maximal square.  It is a supremum over
 every nonnegative real time bounded by `T`, not over an auxiliary countable
 index set. -/
def qfbForwardResidualIntervalMaxSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (z : QuenchedSpace) : ℝ≥0∞ :=
  ⨆ t ≤ T, ENNReal.ofReal ‖qfbForwardResidual U V a start (t : ℝ) z‖ ^ 2

private lemma qfbForwardDyadicMaxSq_le_ofReal_grid {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (n : ℕ) (z : QuenchedSpace) :
    qfbForwardDyadicMaxSq V a start T n z ≤
      ENNReal.ofReal ((qfbForwardResidualGridMax V a start
        (qfbForwardDyadicTimes T n) (qfbForwardDyadicTimes_nonempty T n) z) ^ 2) := by
  dsimp only [qfbForwardDyadicMaxSq]
  refine iSup₂_le fun k hk => ?_
  have hmem := qfbForwardDyadicTimes_mem T n k hk
  have hle : ‖qfbForwardResidual U V a start (dyadicGridTime 0 T n k : ℝ) z‖ ≤
      qfbForwardResidualGridMax V a start (qfbForwardDyadicTimes T n)
        (qfbForwardDyadicTimes_nonempty T n) z := by
    unfold qfbForwardResidualGridMax
    rw [Finset.sup'_apply]
    exact Finset.le_sup' (fun t : ℝ≥0 =>
      ‖qfbForwardResidual U V a start (t : ℝ) z‖) hmem
  rw [← ENNReal.ofReal_pow (norm_nonneg _) 2]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hle 2)

private lemma lintegral_qfbForwardDyadicMaxSq_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) (n : ℕ) :
    (∫⁻ z, qfbForwardDyadicMaxSq V a start T n z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
    ENNReal.ofReal (
      8 * (∫ z, qfbTerminalBracket V a start (firstArrivalAfter (T : ℝ)) z
        ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
      2 * (4 * B * (T : ℝ)) ^ 2) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let s := qfbForwardDyadicTimes T n
  let hs : s.Nonempty := qfbForwardDyadicTimes_nonempty T n
  have hsT : ∀ t ∈ s, t ≤ T := fun _t ht => qfbForwardDyadicTimes_le ht
  have hGi : Integrable (fun z => (qfbForwardResidualGridMax V a start s hs z) ^ 2) P :=
    (integrable_and_integral_qfbForwardResidualGridMax_sq_le
      V hV hB a start hs hsT).1
  have hreal := integral_qfbForwardResidualGridMax_sq_le_explicit
    V hV hB a start hs hsT
  calc
    (∫⁻ z, qfbForwardDyadicMaxSq V a start T n z ∂P) ≤
        ∫⁻ z, ENNReal.ofReal ((qfbForwardResidualGridMax V a start s hs z) ^ 2) ∂P :=
      lintegral_mono fun z => qfbForwardDyadicMaxSq_le_ofReal_grid V a start T n z
    _ = ENNReal.ofReal (∫ z, (qfbForwardResidualGridMax V a start s hs z) ^ 2 ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hGi
        (Filter.Eventually.of_forall fun z => sq_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

private lemma monotone_qfbForwardDyadicMaxSq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    Monotone (qfbForwardDyadicMaxSq V a start T) := by
  apply monotone_nat_of_le_succ
  intro n z
  dsimp only [qfbForwardDyadicMaxSq]
  refine iSup₂_le fun k hk => ?_
  have hkn : k ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hknext : 2 * k ∈ Finset.range (2 ^ (n + 1) + 1) := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_iff.mpr
    rw [pow_succ]
    omega
  refine le_iSup₂_of_le (2 * k) hknext ?_
  rw [dyadicGridTime_refine]

/-- Right-continuity identifies the nested dyadic supremum with the literal
supremum over every real time in `[0,T]`. -/
private lemma iSup_qfbForwardDyadicMaxSq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (z : QuenchedSpace) :
    (⨆ n, qfbForwardDyadicMaxSq V a start T n z) =
      qfbForwardResidualIntervalMaxSqENN V a start T z := by
  apply le_antisymm
  · refine iSup_le fun n => ?_
    dsimp only [qfbForwardDyadicMaxSq, qfbForwardResidualIntervalMaxSqENN]
    refine iSup₂_le fun k hk => ?_
    have hkn : k ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkT : dyadicGridTime 0 T n k ≤ T := by
      calc
        _ ≤ dyadicGridTime 0 T n (2 ^ n) := monotone_dyadicGridTime 0 T n hkn
        _ = T := dyadicGridTime_terminal (by simp) n
    exact le_iSup₂_of_le (dyadicGridTime 0 T n k) hkT le_rfl
  · dsimp only [qfbForwardResidualIntervalMaxSqENN]
    refine iSup₂_le fun t htT => ?_
    refine le_of_forall_lt fun b hb => ?_
    rcases eq_or_lt_of_le htT with heq | ht
    · rw [heq] at hb
      apply hb.trans_le
      have hterminal : dyadicGridTime 0 T 0 1 = T := by
        simpa using dyadicGridTime_terminal (s := 0) (t := T) (by simp) 0
      have hvalue : ENNReal.ofReal ‖qfbForwardResidual U V a start (T : ℝ) z‖ ^ 2 =
          ENNReal.ofReal ‖qfbForwardResidual U V a start
            (dyadicGridTime 0 T 0 1 : ℝ) z‖ ^ 2 :=
        congrArg (fun u : ℝ≥0 => ENNReal.ofReal
          ‖qfbForwardResidual U V a start (u : ℝ) z‖ ^ 2) hterminal.symm
      exact hvalue.le.trans (le_iSup_of_le 0 (le_iSup₂_of_le 1 (by simp) le_rfl))
    · have hc : Tendsto (fun u : ℝ≥0 => ENNReal.ofReal
          ‖qfbForwardResidual U V a start (u : ℝ) z‖ ^ 2) (𝓝[>] t)
          (𝓝 (ENNReal.ofReal ‖qfbForwardResidual U V a start (t : ℝ) z‖ ^ 2)) :=
        ENNReal.Tendsto.pow (ENNReal.tendsto_ofReal
          (continuousWithinAt_qfbForwardResidual_Ioi V a start z t).norm)
      have hevent : {u : ℝ≥0 | b < ENNReal.ofReal
          ‖qfbForwardResidual U V a start (u : ℝ) z‖ ^ 2} ∈ 𝓝[>] t :=
        hc (Ioi_mem_nhds hb)
      obtain ⟨c, htc, hc⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ht).1 hevent
      obtain ⟨n, k, hk, htk, hkT, hkc⟩ := exists_dyadicGridTime_between
        (s := 0) (u := t) (t := T) (b := c) (by simp) ht htc
      have hbk : b < ENNReal.ofReal ‖qfbForwardResidual U V a start
          (dyadicGridTime 0 T n k : ℝ) z‖ ^ 2 := hc ⟨htk, hkc⟩
      exact hbk.trans_le (le_iSup_of_le n (le_iSup₂_of_le k
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) le_rfl))

private lemma measurable_qfbForwardDyadicMaxSq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i))
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) (n : ℕ) :
    Measurable (qfbForwardDyadicMaxSq V a start T n) := by
  unfold qfbForwardDyadicMaxSq
  apply Measurable.biSup (↑(Finset.range (2 ^ n + 1)) : Set ℕ)
    (Finset.countable_toSet _)
  intro k _hk
  exact ((measurable_qfbForwardResidual V hV start
    (dyadicGridTime 0 T n k).coe_nonneg).comp
      (measurable_const.prodMk measurable_id)).norm.ennreal_ofReal.pow_const 2

/-- **Uncountable real-interval maximal second-moment comparison.**  The
lintegral is over the literal supremum on all `t ∈ [0,T]`; the terminal
completed bracket and explicit unfinished-drift term are the same as on every
finite grid. -/
theorem lintegral_qfbForwardResidualIntervalMaxSq_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ z, qfbForwardResidualIntervalMaxSqENN V a start T z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
    ENNReal.ofReal (
      8 * (∫ z, qfbTerminalBracket V a start (firstArrivalAfter (T : ℝ)) z
        ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
      2 * (4 * B * (T : ℝ)) ^ 2) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let M := qfbForwardDyadicMaxSq V a start T
  calc
    (∫⁻ z, qfbForwardResidualIntervalMaxSqENN V a start T z ∂P) =
        ∫⁻ z, ⨆ n, M n z ∂P := by
      apply lintegral_congr
      intro z
      exact (iSup_qfbForwardDyadicMaxSq V a start T z).symm
    _ = ⨆ n, ∫⁻ z, M n z ∂P :=
      lintegral_iSup (measurable_qfbForwardDyadicMaxSq V hV a start T)
        (monotone_qfbForwardDyadicMaxSq V a start T)
    _ ≤ _ := iSup_le fun n => lintegral_qfbForwardDyadicMaxSq_le V hV hB a start T n

/-- Real-valued interval maximal square.  Taking `toReal` is inert on the
finite fibres; the following theorem identifies it everywhere with the
conditionally complete real supremum of the literal squared norms. -/
def qfbForwardResidualIntervalMaxSq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (z : QuenchedSpace) : ℝ :=
  (qfbForwardResidualIntervalMaxSqENN V a start T z).toReal

theorem qfbForwardResidualIntervalMaxSq_eq_iSup {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (z : QuenchedSpace) :
    qfbForwardResidualIntervalMaxSq V a start T z =
      ⨆ t ≤ T, ‖qfbForwardResidual U V a start (t : ℝ) z‖ ^ 2 := by
  unfold qfbForwardResidualIntervalMaxSq qfbForwardResidualIntervalMaxSqENN
  rw [ENNReal.toReal_iSup (fun t => by by_cases ht : t ≤ T <;> simp [ht])]
  apply iSup_congr
  intro t
  rw [ENNReal.toReal_iSup (fun _ => by simp)]
  apply iSup_congr
  intro _ht
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (norm_nonneg _)]

lemma measurable_qfbForwardResidualIntervalMaxSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i))
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    Measurable (qfbForwardResidualIntervalMaxSqENN V a start T) := by
  have heq : qfbForwardResidualIntervalMaxSqENN V a start T =
      fun z => ⨆ n, qfbForwardDyadicMaxSq V a start T n z := by
    funext z
    exact (iSup_qfbForwardDyadicMaxSq V a start T z).symm
  rw [heq]
  exact Measurable.iSup (measurable_qfbForwardDyadicMaxSq V hV a start T)

lemma measurable_qfbForwardResidualIntervalMaxSq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i))
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    Measurable (qfbForwardResidualIntervalMaxSq V a start T) :=
  (measurable_qfbForwardResidualIntervalMaxSqENN V hV a start T).ennreal_toReal

/-- **Integrable real interval maximal square with its explicit bound.**  No
continuity or interval-maximum integrability assumption is added: the proof
uses the literal càdlàg residual, nested dyadic grids and the same completed
bracket plus unfinished drift as the accepted finite-grid estimate. -/
theorem integrable_and_integral_qfbForwardResidualIntervalMaxSq_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    Integrable (qfbForwardResidualIntervalMaxSq V a start T)
      (dynkinQuenchedClockSkeletonLaw a.1 start) ∧
    (∫ z, qfbForwardResidualIntervalMaxSq V a start T z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
      8 * (∫ z, qfbTerminalBracket V a start (firstArrivalAfter (T : ℝ)) z
        ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
      2 * (4 * B * (T : ℝ)) ^ 2 := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let F := qfbForwardResidualIntervalMaxSqENN V a start T
  let E : ℝ :=
    8 * (∫ z, qfbTerminalBracket V a start (firstArrivalAfter (T : ℝ)) z ∂P) +
      2 * (4 * B * (T : ℝ)) ^ 2
  have hFm : Measurable F := measurable_qfbForwardResidualIntervalMaxSqENN V hV a start T
  have hlin : (∫⁻ z, F z ∂P) ≤ ENNReal.ofReal E :=
    lintegral_qfbForwardResidualIntervalMaxSq_le V hV hB a start T
  have hne : (∫⁻ z, F z ∂P) ≠ ∞ := (hlin.trans_lt ENNReal.ofReal_lt_top).ne
  have hMi : Integrable (fun z => (F z).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hFm.aemeasurable hne
  have hbr0 : 0 ≤ ∫ z, qfbTerminalBracket V a start (firstArrivalAfter (T : ℝ)) z ∂P :=
    integral_nonneg fun z => qfbTerminalBracket_nonneg V a start _ z
  have hE : 0 ≤ E := by
    dsimp only [E]
    positivity
  refine ⟨hMi, ?_⟩
  calc
    (∫ z, (F z).toReal ∂P) = (∫⁻ z, F z ∂P).toReal :=
      integral_toReal hFm.aemeasurable (ae_lt_top hFm hne)
    _ ≤ (ENNReal.ofReal E).toReal := ENNReal.toReal_mono (by simp) hlin
    _ = E := ENNReal.toReal_ofReal hE

end

end SquareIce.Analysis.O2ForwardRealIntervalMaximal
