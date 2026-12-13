import SquareIce.Analysis.Occupation.ForwardCurrentMoments
import SquareIce.Probability.TiledCorrectorBackwardResidualGateA

/-!
# Time reversal and eighth moments of the integrated divergence

For a given number of jumps, we reverse the path and compare both endpoints
of each holding interval with the maximum of the reversed current.
Using truncation, we extend the bound to currents with finite eighth moment.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid
open SquareIce.Analysis.O2DiscreteEighthMoment
open SquareIce.Analysis.O2DyadicPathMaximum

noncomputable section

open SquareIce.PoissonRestart

/-- On the event of a fixed positive number of jumps we reverse the path
in the integral of the eighth power of the terminal residual. -/
theorem lintegral_restrict_qfbBackwardResidual_eight_eq_adjoint
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (_hV : ∀ i, Measurable (V i)) (start : Lattice) (k : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = k + 1},
      ENNReal.ofReal ((qfbBackwardResidual U V q.1 start T q.2) ^ 8)
      ∂tiledAugmentedQuenchedLaw D U start) =
    ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
      ENNReal.ofReal ((qfbAdjointResidual U V a 0 T z) ^ 8)
      ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
  let H : ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice)) → ℝ≥0∞ := fun w =>
    ENNReal.ofReal ((qfbAdjointResidualOnPrefix U V T w) ^ 8)
  have hH : Measurable H := ENNReal.measurable_ofReal.comp
    ((measurable_qfbAdjointResidualOnPrefix U V _hV T).pow_const 8)
  calc
    _ = ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
        H (qfbFiniteClockPathChoiceData U a 0 k z)
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
      apply lintegral_restrict_original_eq_adjoint_of_pointwise D U start k T
        (fun q => ENNReal.ofReal ((qfbBackwardResidual U V q.1 start T q.2) ^ 8)) H hH
      intro q hg hcount
      dsimp only [H]
      rw [qfbBackwardResidual_eq_adjointResidualOnPrefix_of_count_eq_succ
        U V q.1 start q.2 hg hT hcount]
      unfold qfbAdjointResidualOnPrefix qfbFinitePathChoiceMark
      rw [qfbFiniteStatePath_reverse]
    _ = _ := by
      apply lintegral_congr
      intro a
      apply lintegral_restrict_adjoint_onPrefix_eq_of_pointwise U a 0 k T
        (fun z => ENNReal.ofReal ((qfbAdjointResidual U V a 0 T z) ^ 8)) H
      intro z hg hcount
      rw [qfbAdjointResidual_eq_onPrefix_of_count_eq_succ U V a 0 z hg hT hcount]


/-- A reversed cumulative increment is a difference of two values of the
adjoint cumulative process. This is the deterministic estimate needed for
passing from the terminal reversal to a path maximum. -/
theorem reversed_difference_eight_le (x y M : ℝ)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    (x-y)^8 ≤ 256*M^8 := by
  have h : ‖x-y‖ ≤ 2*M := by
    calc
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ M+M := add_le_add hx hy
      _ = _ := by ring
  have hp := pow_le_pow_left₀ (norm_nonneg (x-y)) h 8
  rw [Real.norm_eq_abs,abs_pow_eight] at hp
  calc
    _ ≤ (2*M)^8 := hp
    _ = _ := by ring


/-- Partial compensated sum at an arrival and at the end of its holding
interval. The latter is the value before the next jump, or at the final
horizon for the last state. The array J already includes the jump sign. -/
def finiteArrival {N : ℕ} (J : Fin N → ℝ) (D : Fin (N+1) → ℝ)
    (i : Fin (N+1)) : ℝ :=
  (∑ j : Fin N, if j.val < i.val then J j else 0) -
    ∑ j : Fin (N+1), if j.val < i.val then D j else 0

def finiteDeparture {N : ℕ} (J : Fin N → ℝ) (D : Fin (N+1) → ℝ)
    (i : Fin (N+1)) : ℝ :=
  (∑ j : Fin N, if j.val < i.val then J j else 0) -
    ∑ j : Fin (N+1), if j.val ≤ i.val then D j else 0

theorem finiteDeparture_eq_arrival_sub {N : ℕ} (J : Fin N → ℝ)
    (D : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    finiteDeparture J D i = finiteArrival J D i - D i := by
  have he : (∑ j : Fin (N+1), if j.val ≤ i.val then D j else 0) =
      (∑ j : Fin (N+1), if j.val < i.val then D j else 0) + D i := by
    have hs : (∑ j : Fin (N+1), if j = i then D j else 0) = D i := by simp
    rw [← hs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hji : j = i
    · subst j
      simp
    · have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
      by_cases hlt : j.val < i.val
      · simp [hlt,hlt.le,hji]
      · have hn : ¬j.val ≤ i.val := by omega
        simp [hlt,hn,hji]
  unfold finiteDeparture finiteArrival
  rw [he]
  ring

theorem finiteDeparture_last {N : ℕ} (J : Fin N → ℝ) (D : Fin (N+1) → ℝ) :
    finiteDeparture J D (Fin.last N) = (∑ j, J j) - ∑ j, D j := by
  unfold finiteDeparture
  simp only [Fin.val_last]
  simp_rw [if_pos (Fin.isLt _)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact if_pos (by omega)

/-- The reversed complementary prefix accounts for each remaining term once. -/
private theorem finite_prefix_reverse_sum {N : ℕ} (F : Fin N → ℝ)
    (p q : Fin N → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ j : Fin N, p j.rev ↔ ¬ q j) :
    (∑ j, if p j then F j else 0) + (∑ j, if q j then F j.rev else 0) =
      ∑ j : Fin N, F j.rev := by
  rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin N))
    (fun j => if p j then F j else 0), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change (if p j.rev then F j.rev else 0) + (if q j then F j.rev else 0) = F j.rev
  by_cases hj : q j <;> simp [h j, hj]

theorem finite_jump_prefix_reverse_sum {N : ℕ} (J : Fin N → ℝ)
    (i : Fin (N+1)) :
    (∑ j : Fin N, if j.val < i.val then J j else 0) +
      (∑ j : Fin N, if j.val < i.rev.val then J j.rev else 0) =
      ∑ j : Fin N, J j.rev := by
  apply finite_prefix_reverse_sum J (fun j => j.val < i.val) (fun j => j.val < i.rev.val)
  intro j
  simp only [Fin.val_rev]
  omega

theorem finite_holding_prefix_reverse_sum {N : ℕ} (D : Fin (N+1) → ℝ)
    (i : Fin (N+1)) :
    (∑ j : Fin (N+1), if j.val < i.val then D j else 0) +
      (∑ j : Fin (N+1), if j.val ≤ i.rev.val then D j.rev else 0) =
      ∑ j : Fin (N+1), D j.rev := by
  apply finite_prefix_reverse_sum D (fun j => j.val < i.val) (fun j => j.val ≤ i.rev.val)
  intro j
  simp only [Fin.val_rev]
  omega

theorem finite_holding_prefix_reverse_sum' {N : ℕ} (D : Fin (N+1) → ℝ)
    (i : Fin (N+1)) :
    (∑ j : Fin (N+1), if j.val ≤ i.val then D j else 0) +
      (∑ j : Fin (N+1), if j.val < i.rev.val then D j.rev else 0) =
      ∑ j : Fin (N+1), D j.rev := by
  apply finite_prefix_reverse_sum D (fun j => j.val ≤ i.val) (fun j => j.val < i.rev.val)
  intro j
  simp only [Fin.val_rev]
  omega

/-- Under simultaneous reversal, each original arrival equals the
terminal reversed sum minus a reversed departure, and conversely. -/
theorem finiteArrival_reverse {N : ℕ} (J : Fin N → ℝ)
    (D : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    finiteArrival J D i =
      finiteDeparture (J ∘ Fin.rev) (D ∘ Fin.rev) (Fin.last N) -
        finiteDeparture (J ∘ Fin.rev) (D ∘ Fin.rev) i.rev := by
  rw [finiteDeparture_last]
  unfold finiteArrival finiteDeparture
  simp only [Function.comp_apply]
  have hJ := finite_jump_prefix_reverse_sum J i
  have hD := finite_holding_prefix_reverse_sum D i
  linear_combination hJ-hD

theorem finiteDeparture_reverse {N : ℕ} (J : Fin N → ℝ)
    (D : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    finiteDeparture J D i =
      finiteDeparture (J ∘ Fin.rev) (D ∘ Fin.rev) (Fin.last N) -
        finiteArrival (J ∘ Fin.rev) (D ∘ Fin.rev) i.rev := by
  rw [finiteDeparture_last]
  unfold finiteArrival finiteDeparture
  simp only [Function.comp_apply]
  have hJ := finite_jump_prefix_reverse_sum J i
  have hD := finite_holding_prefix_reverse_sum' D i
  linear_combination hJ-hD

/-- An extended-real finite maximum. Its definition does not require a
choice of representatives at discontinuity times. -/
def finiteEndpointMoment {N : ℕ} (J : Fin N → ℝ) (D : Fin (N+1) → ℝ) : ℝ≥0∞ :=
  ⨆ i : Fin (N+1), max (ENNReal.ofReal ((finiteArrival J D i)^8))
    (ENNReal.ofReal ((finiteDeparture J D i)^8))

theorem measurable_finiteEndpointMoment {α : Type*} [MeasurableSpace α] {N : ℕ}
    (J : α → Fin N → ℝ) (D : α → Fin (N+1) → ℝ)
    (hJ : ∀ i, Measurable (fun a => J a i))
    (hD : ∀ i, Measurable (fun a => D a i)) :
    Measurable (fun a => finiteEndpointMoment (J a) (D a)) := by
  have hsum {m : ℕ} (F : α → Fin m → ℝ) (hF : ∀ j, Measurable (fun a => F a j))
      (p : Fin m → Prop) [DecidablePred p] :
      Measurable (fun a => ∑ j, if p j then F a j else 0) := by
    apply Finset.measurable_sum
    intro j _
    by_cases hj : p j
    · simpa [hj] using hF j
    · simp [hj]
  unfold finiteEndpointMoment
  apply Measurable.iSup
  intro i
  have hj := hsum J hJ (fun j => j.val < i.val)
  exact ((hj.sub (hsum D hD (fun j => j.val < i.val))).pow_const 8).ennreal_ofReal.max
    ((hj.sub (hsum D hD (fun j => j.val ≤ i.val))).pow_const 8).ennreal_ofReal

private theorem eighth_moment_add_le {x y z : ℝ} {A B : ℝ≥0∞}
    (hz : ‖z‖ ≤ ‖x‖ + ‖y‖) (hx : ENNReal.ofReal (x^8) ≤ A)
    (hy : ENNReal.ofReal (y^8) ≤ B) :
    ENNReal.ofReal (z^8) ≤ 6 * A + 390625 * B := by
  have hp := (pow_le_pow_left₀ (norm_nonneg z) hz 8).trans
    (add_pow_eight_le ‖x‖ ‖y‖ (norm_nonneg _) (norm_nonneg _))
  simp only [Real.norm_eq_abs, abs_pow_eight] at hp
  apply (ENNReal.ofReal_le_ofReal hp).trans
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 390625)]
  norm_num only [ENNReal.ofReal_ofNat]
  exact add_le_add (mul_le_mul_right hx _) (mul_le_mul_right hy _)

private theorem endpoint_le {N : ℕ} (J : Fin N → ℝ) (D : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    max (ENNReal.ofReal ((finiteArrival J D i)^8))
      (ENNReal.ofReal ((finiteDeparture J D i)^8)) ≤ finiteEndpointMoment J D :=
  le_iSup (fun j => max (ENNReal.ofReal ((finiteArrival J D j)^8))
    (ENNReal.ofReal ((finiteDeparture J D j)^8))) i

/-- All endpoint moments of the original path are dominated by a fixed
constant times the corresponding reversed maximum. -/
theorem finiteEndpointMoment_reverse_le {N : ℕ} (J : Fin N → ℝ)
    (D : Fin (N+1) → ℝ) :
    finiteEndpointMoment J D ≤ 781250 *
      finiteEndpointMoment (J ∘ Fin.rev) (D ∘ Fin.rev) := by
  let J' := J ∘ Fin.rev
  let D' := D ∘ Fin.rev
  let M := finiteEndpointMoment J' D'
  have hA (i : Fin (N+1)) : ENNReal.ofReal ((finiteArrival J' D' i)^8) ≤ M :=
    (le_max_left _ _).trans (endpoint_le J' D' i)
  have hB (i : Fin (N+1)) : ENNReal.ofReal ((finiteDeparture J' D' i)^8) ≤ M :=
    (le_max_right _ _).trans (endpoint_le J' D' i)
  have hdiff (x y : ℝ) (hx : ENNReal.ofReal (x^8) ≤ M)
      (hy : ENNReal.ofReal (y^8) ≤ M) :
      ENNReal.ofReal ((x-y)^8) ≤ 781250 * M := by
    apply (eighth_moment_add_le (norm_sub_le x y) hx hy).trans
    rw [← add_mul]
    exact mul_le_mul_left (by norm_num) _
  unfold finiteEndpointMoment
  apply iSup_le
  intro i
  apply max_le
  · rw [finiteArrival_reverse]
    exact hdiff _ _ (hB (Fin.last N)) (hB i.rev)
  · rw [finiteDeparture_reverse]
    exact hdiff _ _ (hB (Fin.last N)) (hA i.rev)


/-- The finite sums in the endpoint expressions reduce to the genuine
natural-number skeleton prefix. -/
theorem sum_fin_lt_eq_sum_range (f : ℕ → ℝ) (N j : ℕ) (hj : j ≤ N) :
    (∑ i : Fin N, if i.val < j then f i.val else 0) =
      ∑ i ∈ Finset.range j, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < j then f i else 0) N,
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

/-- The same algebraic expression covers both signs of the compensated
current on a finite time interval. -/
def signedResidual {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (s : ℝ) (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (t : ℝ) (z : QuenchedSpace) : ℝ :=
  s * qfbSignedJumpSum U V a start ((realizedJumpClock z.1).count t) z.2 -
    qfbCurrentOccupation U Φ a start t z

def finitePathJumps {U : Rect} {N : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ)
    (Z : Fin (N+1) → Environment × GridOffset U) (E : Fin N → Choice) :
    Fin N → ℝ := fun i => s*qfbSignedJump V (Z i.castSucc) (E i)

def finitePathDrifts {U : Rect} {N : ℕ}
    (Φ : Environment × GridOffset U → ℝ)
    (Z : Fin (N+1) → Environment × GridOffset U) (d : Fin (N+1) → ℝ) :
    Fin (N+1) → ℝ := fun i => d i * Φ (Z i)

theorem measurable_finitePathEndpointMoment {U : Rect} {k : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (_hV : ∀ i, Measurable (V i)) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ) (hΦ : Measurable Φ) (T : ℝ) :
    Measurable (fun w : ClockPrefix k × ((Fin (k+2) → Environment × GridOffset U) ×
        (Fin (k+1) → Choice)) =>
      finiteEndpointMoment (finitePathJumps V s w.2.1 w.2.2)
        (finitePathDrifts Φ w.2.1 (clippedHoldingTimes T w.1))) := by
  apply measurable_finiteEndpointMoment
  · intro i
    unfold finitePathJumps
    apply Measurable.const_mul
    have hm : Measurable (fun w : ClockPrefix k × ((Fin (k+2) →
        Environment × GridOffset U) × (Fin (k+1) → Choice)) =>
        (w.2.1 i.castSucc,w.2.2 i)) :=
      ((measurable_pi_apply i.castSucc).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    exact (measurable_qfbSignedJump_uncurried V _hV).comp hm
  · intro i
    unfold finitePathDrifts
    exact ((measurable_clippedHoldingTimes_apply T i).comp measurable_fst).mul
      (hΦ.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))

/-- All holding intervals, including the terminal clipped interval, have
the exact physical length needed for the endpoint formula. -/
theorem clippedHoldingTimes_eq_actual_duration {k : ℕ}
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) (T : ℝ)
    (i : Fin (k+2)) :
    clippedHoldingTimes T (rateTwoClockPrefix k z.1) i =
      if i.val < k+1 then (realizedJumpClock z.1).holdingTime i.val
      else T-(realizedJumpClock z.1).holdingStart (k+1) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [clippedHoldingTimes,Fin.snoc_last,Fin.val_last,lt_self_iff_false,
      if_false]
    rw [holdingStart_eq_gapSum z hg (k+1),rateTwoClockPrefix,
      Fin.sum_univ_eq_sum_range]
  · simp only [clippedHoldingTimes,Fin.snoc_castSucc,rateTwoClockPrefix,
      Fin.val_castSucc,j.isLt,if_true]
    rw [realizedJumpClock_of_good z.1 hg]
    exact (DeterministicTime.goodJumpClock_holdingTime_eq_quenchedGap z hg j.val).symm

theorem finiteArrival_actual_prefix {U : Rect} {k : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) (T : ℝ)
    (i : Fin (k+2)) :
    finiteArrival
      (finitePathJumps V s (qfbFiniteStatePath U a start z.2 (k+1))
        (fun j => z.2 j.val))
      (finitePathDrifts Φ (qfbFiniteStatePath U a start z.2 (k+1))
        (clippedHoldingTimes T (rateTwoClockPrefix k z.1))) i =
      s*qfbSignedJumpSum U V a start i.val z.2 -
        ∑ j ∈ Finset.range i.val, (realizedJumpClock z.1).holdingTime j *
          Φ (tiledSkeletonState U a start z.2 j) := by
  have hi : i.val ≤ k+1 := by omega
  unfold finiteArrival finitePathJumps finitePathDrifts
  have hD : (∑ j : Fin (k+2), if j.val < i.val then
        clippedHoldingTimes T (rateTwoClockPrefix k z.1) j *
          Φ (qfbFiniteStatePath U a start z.2 (k+1) j) else 0) =
      ∑ j : Fin (k+2), if j.val < i.val then
        (realizedJumpClock z.1).holdingTime j.val *
          Φ (tiledSkeletonState U a start z.2 j.val) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hji : j.val < i.val
    · rw [if_pos hji,if_pos hji,clippedHoldingTimes_eq_actual_duration z hg,
        if_pos (hji.trans_le hi)]
      rfl
    · simp [hji]
  rw [hD,sum_fin_lt_eq_sum_range
    (fun j => (realizedJumpClock z.1).holdingTime j *
      Φ (tiledSkeletonState U a start z.2 j)) (k+2) i.val (by omega)]
  simp only [qfbFiniteStatePath,Fin.val_castSucc]
  rw [sum_fin_lt_eq_sum_range
    (fun j => s*qfbSignedJump V (tiledSkeletonState U a start z.2 j) (z.2 j))
    (k+1) i.val hi,← Finset.mul_sum]
  rfl

/-- A linear compensated segment is bounded by its two endpoint values.
No continuity of the jump process at a departure time is assumed. -/
theorem abs_linear_segment_le (A c d r : ℝ) (hr : 0 ≤ r) (hrd : r ≤ d) :
    |A-r*c| ≤ max |A| |A-d*c| := by
  have hA := le_max_left |A| |A-d*c|
  have _hB := le_max_right |A| |A-d*c|
  have ha := abs_le.mp hA
  have hb := abs_le.mp _hB
  apply abs_le.mpr
  rcases le_total 0 c with hc | hc
  · have h1 := mul_nonneg hr hc
    have h2 := mul_le_mul_of_nonneg_right hrd hc
    constructor <;> linarith
  · have h1 := mul_nonpos_of_nonneg_of_nonpos hr hc
    have h2 := mul_le_mul_of_nonpos_right hrd hc
    constructor <;> linarith

/-- On every positive-count stratum, the finite endpoint maximum controls
the whole actual signed residual, including its unfinished interval. -/
theorem signedResidual_eight_le_finiteEndpointMoment {U : Rect} {k : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) {T t : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T)
    (hN : (realizedJumpClock z.1).count T = k+1) :
    ENNReal.ofReal ((signedResidual V s Φ a start t z)^8) ≤
      finiteEndpointMoment
        (finitePathJumps V s (qfbFiniteStatePath U a start z.2 (k+1))
          (fun j => z.2 j.val))
        (finitePathDrifts Φ (qfbFiniteStatePath U a start z.2 (k+1))
          (clippedHoldingTimes T (rateTwoClockPrefix k z.1))) := by
  let c := realizedJumpClock z.1
  have hj : c.count t ≤ k+1 := (c.monotone_count htT).trans (le_of_eq hN)
  let i : Fin (k+2) := ⟨c.count t,by omega⟩
  let Z := qfbFiniteStatePath U a start z.2 (k+1)
  let d := clippedHoldingTimes T (rateTwoClockPrefix k z.1)
  let J := finitePathJumps V s Z (fun j => z.2 j.val)
  let D := finitePathDrifts Φ Z d
  have hstart := SquareIce.FullPlaneWalk.RealizedClockRandomCountOccupation.holdingStart_count_le c ht
  have hrd : t-c.holdingStart i.val ≤ d i := by
    dsimp [d]
    rw [clippedHoldingTimes_eq_actual_duration z hg]
    split_ifs with h
    · unfold JumpClock.holdingTime
      exact sub_le_sub_right (c.lt_jumpTime_count t).le _
    · have he : i.val = k+1 := by dsimp [i] at *; omega
      rw [he]
      exact sub_le_sub_right htT _
  have hA := finiteArrival_actual_prefix V s Φ a start z hg T i
  have he : signedResidual V s Φ a start t z =
      finiteArrival J D i - (t-c.holdingStart i.val)*Φ (Z i) := by
    unfold signedResidual
    rw [qfbCurrentOccupation_eq_holdingSum U Φ a start z ht]
    change _ = finiteArrival
      (finitePathJumps V s (qfbFiniteStatePath U a start z.2 (k+1))
        (fun j => z.2 j.val))
      (finitePathDrifts Φ (qfbFiniteStatePath U a start z.2 (k+1))
        (clippedHoldingTimes T (rateTwoClockPrefix k z.1))) i - _
    rw [hA]
    simp only [i,Z,qfbFiniteStatePath,smul_eq_mul]
    ring
  have hb := abs_linear_segment_le (finiteArrival J D i) (Φ (Z i))
    (d i) (t-c.holdingStart i.val) (sub_nonneg.mpr hstart) hrd
  rw [← he,← show finiteDeparture J D i =
      finiteArrival J D i-d i*Φ (Z i) from finiteDeparture_eq_arrival_sub J D i] at hb
  have hp := pow_le_pow_left₀ (abs_nonneg _) hb 8
  rw [abs_pow_eight] at hp
  apply (ENNReal.ofReal_le_ofReal hp).trans
  rcases le_total |finiteArrival J D i| |finiteDeparture J D i| with h | h
  · rw [max_eq_right h,abs_pow_eight]
    exact (le_max_right _ _).trans (endpoint_le J D i)
  · rw [max_eq_left h,abs_pow_eight]
    exact (le_max_left _ _).trans (endpoint_le J D i)

/-- The reversed finite maximum uses exactly the adjoint signed jumps and
clipped durations on the canonical reversed data. -/
theorem finiteEndpointMoment_backward_le_reversed {U : Rect} {k : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice)
    (T : ℝ) (p : ClockPrefix k) :
    let Z := qfbFiniteStatePath U a start C (k+1)
    let E : Fin (k+1) → Choice := fun j => C j.val
    let R : Fin (k+1) → Choice := fun j => qfbReverseChoices (k+1) C j.val
    finiteEndpointMoment (finitePathJumps V (-1) Z E)
      (finitePathDrifts (qfbBackwardCompensator U V) Z (clippedHoldingTimes T p)) ≤
      781250 * finiteEndpointMoment (finitePathJumps V 1 (Z ∘ Fin.rev) R)
        (finitePathDrifts (qfbBackwardCompensator U V) (Z ∘ Fin.rev)
          (clippedHoldingTimes T (reverseClockPrefix T p))) := by
  dsimp only
  let Z := qfbFiniteStatePath U a start C (k+1)
  let E : Fin (k+1) → Choice := fun j => C j.val
  let R : Fin (k+1) → Choice := fun j => qfbReverseChoices (k+1) C j.val
  have hJ : finitePathJumps V 1 (Z ∘ Fin.rev) R =
      finitePathJumps V (-1) Z E ∘ Fin.rev := by
    funext j
    have hstep : Z j.castSucc.rev =
        jointTranslate U (spatialJump (C j.rev.val)) (Z j.rev.castSucc) := by
      rw [Fin.rev_castSucc]
      simpa only [Z,qfbFiniteStatePath,Fin.val_succ,Fin.val_castSucc] using
        tiledSkeletonState_succ_eq_jointTranslate U a start C j.rev.val
    have hR : R j = qfbFlipChoice (C j.rev.val) := by
      simp only [R,qfbReverseChoices,j.isLt,↓reduceIte,Fin.val_rev]
      congr 2
      omega
    unfold finitePathJumps
    rw [Function.comp_apply,Function.comp_apply,hR,hstep,
      qfbSignedJump_flip_at_forwardSucc]
    simp [E]
  have hD : finitePathDrifts (qfbBackwardCompensator U V) (Z ∘ Fin.rev)
      (clippedHoldingTimes T (reverseClockPrefix T p)) =
      finitePathDrifts (qfbBackwardCompensator U V) Z (clippedHoldingTimes T p) ∘ Fin.rev := by
    rw [clippedHoldingTimes_reverse]
    rfl
  change finiteEndpointMoment (finitePathJumps V (-1) Z E) _ ≤
    781250*finiteEndpointMoment (finitePathJumps V 1 (Z ∘ Fin.rev) R) _
  rw [hJ,hD]
  exact finiteEndpointMoment_reverse_le _ _


/-- A holding interval is tested at its initial point and its midpoint.
The terminal value before the next jump is twice the midpoint value minus
the initial value, including when the final clipped duration is zero. -/
theorem departure_eight_le_of_midpoint_bound (A B : ℝ) (M : ℝ≥0∞)
    (hA : ENNReal.ofReal (A^8) ≤ M)
    (_hB : ENNReal.ofReal (B^8) ≤ M) :
    ENNReal.ofReal ((2*B-A)^8) ≤ 400000*M := by
  have h₂ : ENNReal.ofReal ((2*B)^8) ≤ 256 * M := by
    rw [mul_pow, show (2 : ℝ)^8 = 256 by norm_num,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 256), ENNReal.ofReal_ofNat]
    exact mul_le_mul_right _hB _
  apply (eighth_moment_add_le (norm_sub_le (2*B) A) h₂ hA).trans
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_left (by norm_num) _

theorem count_holdingStart_eq (c : JumpClock) (n : ℕ) :
    c.count (c.holdingStart n) = n := by
  cases n with
  | zero => exact (c.count_eq_zero_iff 0).2 c.first_pos
  | succ n => exact c.count_jumpTime n

theorem holdingStart_le_of_le_count (c : JumpClock) {T : ℝ} (hT : 0 ≤ T)
    {j : ℕ} (hj : j ≤ c.count T) : c.holdingStart j ≤ T := by
  cases j with
  | zero => exact hT
  | succ n =>
    exact c.jumpTime_le_of_lt_count (by omega)

theorem holdingTime_pos (c : JumpClock) (j : ℕ) : 0 < c.holdingTime j := by
  cases j with
  | zero => simpa [JumpClock.holdingTime,JumpClock.holdingStart] using c.first_pos
  | succ n => exact sub_pos.mpr (c.strictMono (Nat.lt_succ_self n))

theorem count_eq_of_holdingStart_le_lt_jumpTime (c : JumpClock)
    (j : ℕ) (t : ℝ) (h₁ : c.holdingStart j ≤ t) (h₂ : t < c.jumpTime j) :
    c.count t = j := by
  cases j with
  | zero => exact (c.count_eq_zero_iff t).2 h₂
  | succ j => exact (c.count_eq_succ_iff t j).2 ⟨h₁,h₂⟩

/-- The finite maximum on an actual positive-count stratum is controlled
by the whole-path maximum. We avoid a separate proof of left-limit
measurability by evaluating at the midpoint of every occupied interval. -/
theorem finiteEndpointMoment_le_signedPathSup {U : Rect} {k : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) {T : ℝ}
    (hT : 0 ≤ T) (hN : (realizedJumpClock z.1).count T = k+1) :
    finiteEndpointMoment
      (finitePathJumps V s (qfbFiniteStatePath U a start z.2 (k+1))
        (fun j => z.2 j.val))
      (finitePathDrifts Φ (qfbFiniteStatePath U a start z.2 (k+1))
        (clippedHoldingTimes T (rateTwoClockPrefix k z.1))) ≤
      400000 * (⨆ t : Set.Icc (0:ℝ) T,
        ENNReal.ofReal ((signedResidual V s Φ a start t.val z)^8)) := by
  let c := realizedJumpClock z.1
  let Z := qfbFiniteStatePath U a start z.2 (k+1)
  let d := clippedHoldingTimes T (rateTwoClockPrefix k z.1)
  let J := finitePathJumps V s Z (fun j => z.2 j.val)
  let D := finitePathDrifts Φ Z d
  let M := ⨆ t : Set.Icc (0:ℝ) T,
    ENNReal.ofReal ((signedResidual V s Φ a start t.val z)^8)
  change finiteEndpointMoment J D ≤ 400000*M
  unfold finiteEndpointMoment
  apply iSup_le
  intro i
  have hi : i.val ≤ k+1 := by omega
  have hiN : i.val ≤ c.count T := by rw [hN]; exact hi
  let t₀ := c.holdingStart i.val
  let t₁ := t₀ + d i/2
  have ht₀ : 0 ≤ t₀ :=
    SquareIce.FullPlaneWalk.RealizedClockRandomCountOccupation.holdingStart_nonneg c _
  have ht₀T : t₀ ≤ T := holdingStart_le_of_le_count c hT hiN
  obtain ⟨hd₁, hd₂, hfull⟩ : 0 ≤ d i ∧ d i ≤ c.holdingTime i.val ∧ t₀ + d i ≤ T := by
    dsimp [d]
    rw [clippedHoldingTimes_eq_actual_duration z hg]
    split_ifs with h
    · refine ⟨(holdingTime_pos c _).le, le_rfl, ?_⟩
      have hlt : i.val < c.count T := by rw [hN]; exact h
      change c.holdingStart i.val + (c.jumpTime i.val - c.holdingStart i.val) ≤ T
      rw [add_comm, sub_add_cancel]
      exact c.jumpTime_le_of_lt_count hlt
    · have he : i = Fin.last (k+1) := Fin.ext (by simp only [Fin.val_last]; omega)
      subst i
      have hc := c.lt_jumpTime_count T
      rw [hN] at hc
      refine ⟨sub_nonneg.mpr ht₀T, sub_le_sub_right hc.le _, ?_⟩
      change c.holdingStart (k+1) + (T - c.holdingStart (k+1)) ≤ T
      exact le_of_eq (by ring)
  have ht₁T : t₁ ≤ T := by dsimp [t₁]; linarith
  have ht₁ : 0 ≤ t₁ := by dsimp [t₁]; linarith
  have hc₀ : c.count t₀ = i.val := count_holdingStart_eq c _
  have hc₁ : c.count t₁ = i.val := by
    apply count_eq_of_holdingStart_le_lt_jumpTime c i.val t₁
    · dsimp [t₁,t₀]; linarith
    · have hp := holdingTime_pos c i.val
      change 0 < c.jumpTime i.val-c.holdingStart i.val at hp
      change d i ≤ c.jumpTime i.val-c.holdingStart i.val at hd₂
      dsimp [t₁,t₀]
      linarith
  have hA : finiteArrival J D i =
      s*qfbSignedJumpSum U V a start i.val z.2 -
        ∑ j ∈ Finset.range i.val, c.holdingTime j *
          Φ (tiledSkeletonState U a start z.2 j) :=
    finiteArrival_actual_prefix V s Φ a start z hg T i
  have he (t : ℝ) (ht : 0 ≤ t) (hc : c.count t = i.val) :
      signedResidual V s Φ a start t z =
      finiteArrival J D i-(t-t₀)*Φ (Z i) := by
    unfold signedResidual
    rw [qfbCurrentOccupation_eq_holdingSum U Φ a start z ht]
    change s*qfbSignedJumpSum U V a start (c.count t) z.2 -
      ((∑ j ∈ Finset.range (c.count t), c.holdingTime j •
        Φ (tiledSkeletonState U a start z.2 j)) +
        (t-c.holdingStart (c.count t)) •
          Φ (tiledSkeletonState U a start z.2 (c.count t))) = _
    rw [hc,hA]
    simp only [smul_eq_mul,Z,qfbFiniteStatePath,t₀]
    ring
  have he₀ : signedResidual V s Φ a start t₀ z = finiteArrival J D i := by
    rw [he t₀ ht₀ hc₀,sub_self,zero_mul,sub_zero]
  have he₁ : signedResidual V s Φ a start t₁ z =
      finiteArrival J D i - d i/2*Φ (Z i) := by
    rw [he t₁ ht₁ hc₁]
    dsimp [t₁]
    ring
  have ha : ENNReal.ofReal ((finiteArrival J D i)^8) ≤ M := by
    rw [← he₀]
    exact le_iSup (fun t : Set.Icc (0:ℝ) T =>
      ENNReal.ofReal ((signedResidual V s Φ a start t.val z)^8))
      (⟨t₀,ht₀,ht₀T⟩ : Set.Icc (0:ℝ) T)
  have hb : ENNReal.ofReal ((signedResidual V s Φ a start t₁ z)^8) ≤ M :=
    le_iSup (fun t : Set.Icc (0:ℝ) T =>
      ENNReal.ofReal ((signedResidual V s Φ a start t.val z)^8))
      (⟨t₁,ht₁,ht₁T⟩ : Set.Icc (0:ℝ) T)
  have hdep : finiteDeparture J D i =
      2*signedResidual V s Φ a start t₁ z-finiteArrival J D i := by
    rw [finiteDeparture_eq_arrival_sub,he₁]
    unfold D finitePathDrifts
    ring
  apply max_le
  · exact ha.trans (by
      have h : 1 ≤ (400000:ℝ≥0∞) := by norm_num
      simpa only [one_mul] using mul_le_mul_left h M)
  · rw [hdep]
    exact departure_eight_le_of_midpoint_bound _ _ M ha hb


/-- Measurable endpoint observable on each count stratum. The case of no
jump is the initial-state drift over the whole time horizon. -/
def endpointAtCount {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ) (start : Lattice) (T : ℝ)
    (n : ℕ) (q : (Environment × GridOffset U) × QuenchedSpace) : ℝ≥0∞ :=
  match n with
  | 0 => ENNReal.ofReal ((T*Φ (jointTranslate U start q.1))^8)
  | k+1 =>
    let w := qfbFiniteClockPathChoiceData U q.1 start k q.2
    finiteEndpointMoment (finitePathJumps V s w.2.1 w.2.2)
      (finitePathDrifts Φ w.2.1 (clippedHoldingTimes T w.1))

def pathEndpointMoment {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ) (start : Lattice) (T : ℝ)
    (q : (Environment × GridOffset U) × QuenchedSpace) : ℝ≥0∞ :=
  ⨆ n : ℕ, if (realizedJumpClock q.2.1).count T = n then
    endpointAtCount V s Φ start T n q else 0

theorem pathEndpointMoment_eq_of_count {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ) (start : Lattice) (T : ℝ)
    (q : (Environment × GridOffset U) × QuenchedSpace) (n : ℕ)
    (hn : (realizedJumpClock q.2.1).count T = n) :
    pathEndpointMoment V s Φ start T q = endpointAtCount V s Φ start T n q := by
  unfold pathEndpointMoment
  rw [hn]
  apply le_antisymm
  · apply iSup_le
    intro j
    by_cases h : n=j
    · subst j
      simp
    · simp [h]
  · exact le_trans (by simp : endpointAtCount V s Φ start T n q ≤
      (if n=n then endpointAtCount V s Φ start T n q else 0))
      (le_iSup (fun j : ℕ => if n=j then endpointAtCount V s Φ start T j q else 0) n)

theorem measurable_endpointAtCount {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (_hV : ∀ i, Measurable (V i)) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ) (hΦ : Measurable Φ)
    (start : Lattice) (T : ℝ) (n : ℕ) :
    Measurable (endpointAtCount V s Φ start T n) := by
  cases n with
  | zero =>
    exact ((hΦ.comp ((measurable_jointTranslate_uncurry U).comp
      (measurable_fst.prodMk measurable_const))).const_mul T |>.pow_const 8).ennreal_ofReal
  | succ k =>
    apply (measurable_finitePathEndpointMoment V _hV s Φ hΦ T).comp
    unfold qfbFiniteClockPathChoiceData qfbFinitePathChoiceMark
    exact ((measurable_rateTwoClockPrefix k).comp (measurable_fst.comp measurable_snd)).prodMk
      (((measurable_qfbFiniteStatePath_joint U start (k+1)).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
        (measurable_pi_lambda _ fun i =>
          (measurable_pi_apply i.val).comp (measurable_snd.comp measurable_snd)))

theorem measurable_pathEndpointMoment {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (_hV : ∀ i, Measurable (V i)) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ) (hΦ : Measurable Φ)
    (start : Lattice) (T : ℝ) :
    Measurable (pathEndpointMoment V s Φ start T) := by
  unfold pathEndpointMoment
  apply Measurable.iSup
  intro n
  exact (measurable_endpointAtCount V _hV s Φ hΦ start T n).ite
    ((measurable_augmented_realizedCount U T) (measurableSet_singleton n))
    measurable_const

/-- The measurable endpoint observable dominates the actual path maximum. -/
theorem signedPathSup_le_pathEndpointMoment {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) {T : ℝ} (_hT : 0 ≤ T) :
    (⨆ t : Set.Icc (0:ℝ) T, ENNReal.ofReal ((signedResidual V s Φ a start t.val z)^8)) ≤
      pathEndpointMoment V s Φ start T (a,z) := by
  let c := realizedJumpClock z.1
  cases hn : c.count T with
  | zero =>
    rw [pathEndpointMoment_eq_of_count V s Φ start T (a,z) 0 hn]
    apply iSup_le
    intro t
    have ht : c.count t.val = 0 :=
      Nat.eq_zero_of_le_zero (by rw [← hn]; exact c.monotone_count t.2.2)
    have he : signedResidual V s Φ a start t.val z =
        -(t.val*Φ (jointTranslate U start a)) := by
      unfold signedResidual
      rw [qfbCurrentOccupation_eq_holdingSum U Φ a start z t.2.1]
      change s*qfbSignedJumpSum U V a start (c.count t.val) z.2 - _ = _
      rw [ht]
      simp [qfbSignedJumpSum,JumpClock.holdingStart,tiledSkeletonState,smul_eq_mul]
    rw [he]
    simp only [Even.neg_pow (by decide : Even (8:ℕ))]
    unfold endpointAtCount
    apply ENNReal.ofReal_le_ofReal
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t.2.1 t.2.2 8) (by positivity)
  | succ k =>
    rw [pathEndpointMoment_eq_of_count V s Φ start T (a,z) (k+1) hn]
    apply iSup_le
    intro t
    exact signedResidual_eight_le_finiteEndpointMoment V s Φ a start z hg t.2.1 t.2.2 hn

theorem pathEndpointMoment_le_signedPathSup {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) {T : ℝ} (_hT : 0 ≤ T) :
    pathEndpointMoment V s Φ start T (a,z) ≤
      400000*(⨆ t : Set.Icc (0:ℝ) T, ENNReal.ofReal
        ((signedResidual V s Φ a start t.val z)^8)) := by
  let c := realizedJumpClock z.1
  cases hn : c.count T with
  | zero =>
    rw [pathEndpointMoment_eq_of_count V s Φ start T (a,z) 0 hn]
    have he : signedResidual V s Φ a start T z =
        -(T*Φ (jointTranslate U start a)) := by
      unfold signedResidual
      rw [qfbCurrentOccupation_eq_holdingSum U Φ a start z _hT]
      change s*qfbSignedJumpSum U V a start (c.count T) z.2 - _ = _
      rw [hn]
      simp [qfbSignedJumpSum,JumpClock.holdingStart,tiledSkeletonState,smul_eq_mul]
    have h := le_iSup (fun t : Set.Icc (0:ℝ) T =>
      ENNReal.ofReal ((signedResidual V s Φ a start t.val z)^8))
      ⟨T,_hT,le_rfl⟩
    rw [he] at h
    simp only [Even.neg_pow (by decide : Even (8:ℕ))] at h
    exact h.trans (by
      have h' : 1 ≤ (400000:ℝ≥0∞) := by norm_num
      simpa only [one_mul] using mul_le_mul_left h' _)
  | succ k =>
    rw [pathEndpointMoment_eq_of_count V s Φ start T (a,z) (k+1) hn]
    exact finiteEndpointMoment_le_signedPathSup V s Φ a start z hg _hT hn

/-- Positive-count transport of the whole endpoint maximum, not just the
terminal residual. We change variables by reversing the path. -/
theorem lintegral_restrict_backwardEndpoint_le_adjoint
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (k : ℕ) (T : ℝ) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = k+1},
      pathEndpointMoment V (-1) (qfbBackwardCompensator U V) start T q
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    781250*(∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k+1},
      pathEndpointMoment V 1 (qfbBackwardCompensator U V) 0 T (a,z)
      ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U) := by
  let H : ClockPrefix k × ((Fin (k+2) → Environment × GridOffset U) ×
      (Fin (k+1) → Choice)) → ℝ≥0∞ := fun w =>
    finiteEndpointMoment (finitePathJumps V 1 w.2.1 w.2.2)
      (finitePathDrifts (qfbBackwardCompensator U V) w.2.1
        (clippedHoldingTimes T w.1))
  have hH : Measurable H := measurable_finitePathEndpointMoment V hV 1 _
    (measurable_qfbBackwardCompensator V hV) T
  let G : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    H (reverseClockPrefix T (rateTwoClockPrefix k q.2.1),
      ((qfbFiniteStatePath U q.1 start q.2.2 (k+1)) ∘ Fin.rev,
        fun j => qfbReverseChoices (k+1) q.2.2 j.val))
  let A : Set ((Environment × GridOffset U) × QuenchedSpace) :=
    {q | (realizedJumpClock q.2.1).count T = k+1}
  have hA : MeasurableSet A :=
    (measurable_augmented_realizedCount U T) (measurableSet_singleton (k+1))
  calc
    _ ≤ ∫⁻ q in A, 781250*G q ∂tiledAugmentedQuenchedLaw D U start := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with q hq
      rw [pathEndpointMoment_eq_of_count V (-1) (qfbBackwardCompensator U V)
        start T q (k+1) hq]
      exact finiteEndpointMoment_backward_le_reversed V q.1 start q.2.2 T
        (rateTwoClockPrefix k q.2.1)
    _ = 781250*(∫⁻ q in A, G q ∂tiledAugmentedQuenchedLaw D U start) :=
      lintegral_const_mul' _ G (by norm_num)
    _ = _ := by
      rw [lintegral_restrict_original_eq_adjoint_of_pointwise D U start k T G H hH
        (fun q _ _ => rfl)]
      congr 1
      apply lintegral_congr
      intro a
      apply lintegral_restrict_adjoint_onPrefix_eq_of_pointwise U a 0 k T
        (fun z => pathEndpointMoment V 1 (qfbBackwardCompensator U V) 0 T (a,z)) H
      intro z hg hz
      rw [pathEndpointMoment_eq_of_count V 1 (qfbBackwardCompensator U V)
        0 T (a,z) (k+1) hz]
      rfl

/-- The zero-count transport is a state-only identity, with no artificial
jump inserted at the terminal horizon. -/
theorem lintegral_restrict_zero_backwardEndpoint_eq_adjoint
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0},
      pathEndpointMoment V (-1) (qfbBackwardCompensator U V) start T q
      ∂tiledAugmentedQuenchedLaw D U start) =
    ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = 0},
      pathEndpointMoment V 1 (qfbBackwardCompensator U V) 0 T (a,z)
      ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
  let F : (Environment × GridOffset U) → ℝ≥0∞ := fun a =>
    ENNReal.ofReal ((T*qfbBackwardCompensator U V a)^8)
  have hF : Measurable F :=
    ((measurable_qfbBackwardCompensator V hV).const_mul T |>.pow_const 8).ennreal_ofReal
  calc
    _ = ∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0},
        F (jointTranslate U start q.1) ∂tiledAugmentedQuenchedLaw D U start := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem ((measurable_augmented_realizedCount U T)
        (measurableSet_singleton 0))] with q hq
      rw [pathEndpointMoment_eq_of_count V (-1) (qfbBackwardCompensator U V)
        start T q 0 hq]
      rfl
    _ = ∫⁻ a, ∫⁻ _z in {z | (realizedJumpClock z.1).count T = 0}, F a
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U :=
      lintegral_zeroCount_state_eq_adjoint D U start T F hF
    _ = _ := by
      apply lintegral_congr
      intro a
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_quenched_realizedCount_eq T 0)] with z hz
      rw [pathEndpointMoment_eq_of_count V 1 (qfbBackwardCompensator U V) 0 T (a,z) 0 hz]
      simp [F,endpointAtCount]

/-- Countwise reversal reassembled on the original and adjoint laws. -/
theorem lintegral_backwardEndpoint_le_adjoint
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ) :
    (∫⁻ q, pathEndpointMoment V (-1) (qfbBackwardCompensator U V) start T q
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    781250*(∫⁻ a, ∫⁻ z, pathEndpointMoment V 1 (qfbBackwardCompensator U V) 0 T (a,z)
      ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U) := by
  let F := pathEndpointMoment V (-1) (qfbBackwardCompensator U V) start T
  let G := fun a z => pathEndpointMoment V 1 (qfbBackwardCompensator U V) 0 T (a,z)
  have hG : Measurable (Function.uncurry G) :=
    measurable_pathEndpointMoment V hV 1 _ (measurable_qfbBackwardCompensator V hV) 0 T
  change (∫⁻ q, F q ∂tiledAugmentedQuenchedLaw D U start) ≤
    781250*(∫⁻ a, ∫⁻ z, G a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U)
  rw [lintegral_eq_zeroCount_add_tsum_succCount _ _
    (measurable_augmented_realizedCount U T) F,
    lintegral_adjoint_fibres_eq_zeroCount_add_tsum_succCount (jointLaw D U) T G hG,
    mul_add,← ENNReal.tsum_mul_left]
  apply add_le_add
  · rw [show (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0}, F q
        ∂tiledAugmentedQuenchedLaw D U start) =
      ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = 0}, G a z
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U from
      lintegral_restrict_zero_backwardEndpoint_eq_adjoint D U V hV start T]
    have h : 1 ≤ (781250:ℝ≥0∞) := by norm_num
    simpa only [one_mul] using mul_le_mul_left h _
  · exact ENNReal.tsum_le_tsum (fun k =>
      lintegral_restrict_backwardEndpoint_le_adjoint D U V hV start k T)


/-- Arrow reversal preserves the augmented stationary law whenever the
environment law is reversal invariant. The actual square-ice law has
this symmetry; the grid offset remains unchanged. -/
theorem measurePreserving_qfbJointReverse (D : StationaryModel) (U : Rect)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π) :
    MeasurePreserving (qfbJointReverse (U := U)) (jointLaw D U) (jointLaw D U) :=
  hrev.prod (MeasurePreserving.id (offsetLaw U))

theorem currentBudget_reverseCurrent {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) :
    currentBudget (qfbReverseCurrent V) a = currentBudget V (qfbJointReverse a) := by
  unfold currentBudget
  apply Finset.sum_congr rfl
  intro i hi
  unfold qfbReverseCurrent qfbCurrentTranslate
  dsimp only
  rw [qfbJointReverse_jointTranslate]

/-- Integrate the endpoint maximum of the actual adjoint trajectory via
the ordinary forward maximal majorant under arrow reversal. -/
theorem exists_adjoint_endpoint_eighth_moment_le (D : StationaryModel) (U : Rect)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (V : Axis → (Environment × GridOffset U) → ℝ)
      (_hV : ∀ i, Measurable (V i)) (B : ℝ)
      (_hB : ∀ i a, ‖V i a‖ ≤ B) (T : ℝ), 1 ≤ T →
      (∫⁻ a, ∫⁻ z, pathEndpointMoment V 1 (qfbBackwardCompensator U V) 0 T (a,z)
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U) ≤
      ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) := by
  obtain ⟨C,hC,hbound⟩ := exists_integral_forwardMaxMajorant_le D U
  refine ⟨400000*C,by positivity,?_⟩
  intro V _hV B _hB T hT
  let W := qfbReverseCurrent V
  have hm := measurePreserving_qfbJointReverse D U hrev
  have hW : ∀ i, Measurable (W i) := fun i => (_hV i).comp hm.measurable
  have hWB : ∀ i a, ‖W i a‖ ≤ B := fun i a => _hB i (qfbJointReverse a)
  obtain ⟨n,hn,hi⟩ := hbound W hW B hWB 0 T hT
  let H := forwardMaxMajorant W 0 T n
  have hH : Measurable H := measurable_forwardMaxMajorant W hW 0 T n
  let G := fun a : Environment × GridOffset U =>
    ∫⁻ z, H (a,z) ∂independentQuenchedLaw a.1 0
  have hG : Measurable G := by
    have h := hH.lintegral_kernel_prod_right'
      (κ := tiledAugmentedQuenchedKernel U 0)
    simpa only [G,tiledAugmentedQuenchedKernel_apply] using h
  have hbudget :
      (∫ a, currentBudget W a^8 ∂jointLaw D U) =
      ∫ a, currentBudget V a^8 ∂jointLaw D U := by
    simp_rw [W,currentBudget_reverseCurrent]
    let e : (Environment × GridOffset U) ≃ᵐ (Environment × GridOffset U) :=
      { toFun := qfbJointReverse
        invFun := qfbJointReverse
        left_inv := qfbJointReverse_reverse
        right_inv := qfbJointReverse_reverse
        measurable_toFun := hm.measurable
        measurable_invFun := hm.measurable }
    exact MeasurePreserving.integral_comp' (f := e) hm (fun a => currentBudget V a^8)
  have hpoint (a : Environment × GridOffset U) (z : QuenchedSpace)
      (hg : GoodRateTwoGaps z.1) :
      pathEndpointMoment V 1 (qfbBackwardCompensator U V) 0 T (a,z) ≤
        400000*H (qfbJointReverse a,z) := by
    apply (pathEndpointMoment_le_signedPathSup V 1 (qfbBackwardCompensator U V)
      a 0 z hg (by linarith)).trans
    apply mul_le_mul_right
    apply iSup_le
    intro t
    have he : signedResidual V 1 (qfbBackwardCompensator U V) a 0 t.val z =
        qfbForwardResidual U W (qfbJointReverse a) 0 t.val z := by
      rw [qfbForwardResidual_reverseCurrent_reverse]
      simp [signedResidual,qfbAdjointResidual]
    rw [he]
    exact forwardResidual_eight_le_forwardMaxMajorant W 0 (qfbJointReverse a,z)
      hg n t.2.1 t.2.2 hn
  calc
    _ ≤ ∫⁻ a, 400000*G (qfbJointReverse a) ∂jointLaw D U := by
      apply lintegral_mono
      intro a
      dsimp only
      rw [qfbAdjointClockSkeletonLaw_eq_independent_reverse]
      change _ ≤ 400000*∫⁻ z, H (qfbJointReverse a,z)
        ∂independentQuenchedLaw (qfbJointReverse a).1 0
      calc
        _ ≤ ∫⁻ z, 400000*H (qfbJointReverse a,z)
            ∂independentQuenchedLaw (qfbJointReverse a).1 0 := by
          apply lintegral_mono_ae
          filter_upwards [PhysicalOccupationBracket.ae_goodRateTwoGaps_independentQuenchedLaw
            (SquareIce.reverse a.1) 0] with z hz
          exact hpoint a z hz
        _ = _ := lintegral_const_mul _ (hH.comp (measurable_const.prodMk measurable_id))
    _ = 400000*(∫⁻ a, G a ∂jointLaw D U) := by
      calc
        _ = 400000*(∫⁻ a, G (qfbJointReverse a) ∂jointLaw D U) :=
          lintegral_const_mul _ (hG.comp hm.measurable)
        _ = _ := congrArg (fun x : ℝ≥0∞ => 400000*x) (hm.lintegral_comp hG)
    _ = 400000*(∫⁻ q, H q ∂tiledAugmentedQuenchedLaw D U 0) := by
      rw [tiledAugmentedQuenchedLaw,Measure.lintegral_compProd hH]
      simp only [G,tiledAugmentedQuenchedKernel_apply]
    _ ≤ 400000*ENNReal.ofReal (C*T^4*(∫ a, currentBudget W a^8 ∂jointLaw D U)) :=
      mul_le_mul_right hi _
    _ = _ := by
      rw [hbudget,← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 400000)]
      congr 1
      ring

/-- Both signs of the compensated current have a uniform eighth-moment
bound for the entire path. Only the actual stationary eighth power of the
incident currents occurs in the bound. -/
theorem exists_backward_path_eighth_moment_le
    (D : StationaryModel) (U : Rect)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (V : Axis → (Environment × GridOffset U) → ℝ)
      (_hV : ∀ i, Measurable (V i)) (B : ℝ)
      (_hB : ∀ i a, ‖V i a‖ ≤ B) (start : Lattice) (T : ℝ), 1 ≤ T →
      (∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
        ⨆ t : Set.Icc (0:ℝ) T, ENNReal.ofReal
          ((qfbBackwardResidual U V q.1 start t.val q.2)^8)
        ∂tiledAugmentedQuenchedLaw D U start) ≤
      ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) := by
  obtain ⟨C,hC,hbound⟩ := exists_adjoint_endpoint_eighth_moment_le D U hrev
  refine ⟨781250*C,by positivity,?_⟩
  intro V _hV B _hB start T hT
  calc
    _ ≤ ∫⁻ q, pathEndpointMoment V (-1) (qfbBackwardCompensator U V) start T q
        ∂tiledAugmentedQuenchedLaw D U start := by
      apply lintegral_mono_ae
      filter_upwards [ae_goodRateTwoGaps_tiledAugmentedQuenchedLaw D U start] with q hg
      simpa only [signedResidual,qfbBackwardResidual,neg_one_mul] using
        signedPathSup_le_pathEndpointMoment V (-1) (qfbBackwardCompensator U V)
          q.1 start q.2 hg (by linarith : 0 ≤ T)
    _ ≤ 781250*(∫⁻ a, ∫⁻ z, pathEndpointMoment V 1 (qfbBackwardCompensator U V) 0 T (a,z)
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U) :=
      lintegral_backwardEndpoint_le_adjoint D U V _hV start T
    _ ≤ 781250*ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) :=
      mul_le_mul_right (hbound V _hV B _hB T hT) _
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 781250)]
      congr 1
      ring


/-- Truncation preserves measurability and decreases every incident
absolute current. -/
def clipCurrent {U : Rect} (m : ℕ)
    (V : Axis → (Environment × GridOffset U) → ℝ) :
    Axis → (Environment × GridOffset U) → ℝ :=
  fun i a => max (-(m:ℝ)) (min (m:ℝ) (V i a))

theorem measurable_clipCurrent {U : Rect} (m : ℕ)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (_hV : ∀ i, Measurable (V i)) (i : Axis) :
    Measurable (clipCurrent m V i) :=
  measurable_const.max (measurable_const.min (_hV i))

theorem norm_clipCurrent_le {U : Rect} (m : ℕ)
    (V : Axis → (Environment × GridOffset U) → ℝ) (i : Axis)
    (a : Environment × GridOffset U) :
    ‖clipCurrent m V i a‖ ≤ (m:ℝ) := by
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  unfold clipCurrent
  exact ⟨le_max_left _ _, max_le (neg_le_self (Nat.cast_nonneg m)) (min_le_left _ _)⟩

theorem norm_clipCurrent_le_original {U : Rect} (m : ℕ)
    (V : Axis → (Environment × GridOffset U) → ℝ) (i : Axis)
    (a : Environment × GridOffset U) :
    ‖clipCurrent m V i a‖ ≤ ‖V i a‖ := by
  simp only [Real.norm_eq_abs]
  apply abs_le.mpr
  unfold clipCurrent
  constructor
  · apply le_max_of_le_right
    exact le_min (by linarith [abs_nonneg (V i a),(Nat.cast_nonneg m : (0:ℝ) ≤ (m:ℝ))])
      (neg_abs_le _)
  · exact max_le (by linarith [abs_nonneg (V i a),(Nat.cast_nonneg m : (0:ℝ) ≤ (m:ℝ))])
      ((min_le_right _ _).trans (le_abs_self _))

theorem currentBudget_clip_le {U : Rect} (m : ℕ)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) :
    currentBudget (clipCurrent m V) a ≤ currentBudget V a := by
  unfold currentBudget qfbCurrentTranslate
  apply Finset.sum_le_sum
  intro i hi
  exact add_le_add (norm_clipCurrent_le_original m V i a)
    (norm_clipCurrent_le_original m V i (jointTranslate U (-step i) a))

theorem eventually_clipCurrent_eq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (i : Axis)
    (a : Environment × GridOffset U) :
    ∀ᶠ m : ℕ in atTop, clipCurrent m V i a = V i a := by
  obtain ⟨n,hn⟩ := exists_nat_gt |V i a|
  filter_upwards [eventually_ge_atTop n] with m hm
  have h : |V i a| ≤ (m:ℝ) := hn.le.trans (by exact_mod_cast hm)
  unfold clipCurrent
  rw [min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

/-- A compensated current depends only on the current at a state and
its two negative translates. -/
theorem current_compensators_congr {U : Rect}
    (V W : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U)
    (h₁ : ∀ i, W i a = V i a)
    (h₂ : ∀ i, W i (jointTranslate U (-step i) a) =
      V i (jointTranslate U (-step i) a)) :
    qfbForwardCompensator U W a = qfbForwardCompensator U V a ∧
    qfbBackwardCompensator U W a = qfbBackwardCompensator U V a ∧
    ∀ c, qfbSignedJump W a c = qfbSignedJump V a c := by
  refine ⟨?_,?_,?_⟩
  · unfold qfbForwardCompensator qfbCurrentTranslate
    simp_rw [h₁,h₂]
  · unfold qfbBackwardCompensator qfbCurrentTranslate
    simp_rw [h₁,h₂]
  · rintro ⟨i,b⟩
    cases b <;> simp [qfbSignedJump,qfbCurrentTranslate,h₁,h₂]

/-- The finite measurable endpoint observable is eventually unchanged
under clipping, on each individual path. No uniform bound on the number
of arrivals or on the current is needed. -/
theorem eventually_clip_pathEndpointMoment_eq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ) (b : Bool)
    (start : Lattice) (T : ℝ) (q : (Environment × GridOffset U) × QuenchedSpace) :
    let Φ := fun W => if b then qfbForwardCompensator U W else qfbBackwardCompensator U W
    ∀ᶠ m : ℕ in atTop,
      pathEndpointMoment (clipCurrent m V) s (Φ (clipCurrent m V)) start T q =
      pathEndpointMoment V s (Φ V) start T q := by
  dsimp only
  let Φ := fun W : Axis → (Environment × GridOffset U) → ℝ =>
    if b then qfbForwardCompensator U W else qfbBackwardCompensator U W
  let N := (realizedJumpClock q.2.1).count T
  let Z := fun j : Fin (N+1) => tiledSkeletonState U q.1 start q.2.2 j.val
  have hlocal : ∀ᶠ m : ℕ in atTop, ∀ j : Fin (N+1), ∀ i : Axis,
      clipCurrent m V i (Z j) = V i (Z j) ∧
      clipCurrent m V i (jointTranslate U (-step i) (Z j)) =
        V i (jointTranslate U (-step i) (Z j)) := by
    apply eventually_all.2
    intro j
    apply eventually_all.2
    intro i
    exact (eventually_clipCurrent_eq V i (Z j)).and
      (eventually_clipCurrent_eq V i (jointTranslate U (-step i) (Z j)))
  filter_upwards [hlocal] with m hm
  have hcomp (j : Fin (N+1)) :=
    current_compensators_congr V (clipCurrent m V) (Z j)
      (fun i => (hm j i).1) (fun i => (hm j i).2)
  have hΦ (j : Fin (N+1)) : Φ (clipCurrent m V) (Z j) = Φ V (Z j) := by
    cases b
    · exact (hcomp j).2.1
    · exact (hcomp j).1
  change pathEndpointMoment (clipCurrent m V) s (Φ (clipCurrent m V)) start T q =
    pathEndpointMoment V s (Φ V) start T q
  rw [pathEndpointMoment_eq_of_count _ _ _ _ _ _ N rfl,
    pathEndpointMoment_eq_of_count _ _ _ _ _ _ N rfl]
  cases hN : N with
  | zero =>
    have h := hΦ ⟨0,by omega⟩
    change Φ (clipCurrent m V) (jointTranslate U start q.1) =
      Φ V (jointTranslate U start q.1) at h
    simp only [endpointAtCount,h]
  | succ k =>
    unfold endpointAtCount qfbFiniteClockPathChoiceData qfbFinitePathChoiceMark
    simp only
    congr 1
    · funext j
      unfold finitePathJumps
      congr 1
      have h := (hcomp ⟨j.val,by omega⟩).2.2 (q.2.2 j.val)
      exact h
    · funext j
      unfold finitePathDrifts
      congr 1
      exact hΦ ⟨j.val,by omega⟩

/-- Fatou's lemma for a measurable sequence which is eventually equal to
the target on every individual sample path. -/
theorem lintegral_le_of_eventually_pathwise_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : ℕ → α → ℝ≥0∞) (G : α → ℝ≥0∞)
    (hF : ∀ n, Measurable (F n))
    (he : ∀ x, ∀ᶠ n in atTop, F n x = G x)
    (C : ℝ≥0∞) (hC : ∀ n, (∫⁻ x, F n x ∂μ) ≤ C) :
    (∫⁻ x, G x ∂μ) ≤ C := by
  have h (x : α) : Filter.liminf (fun n => F n x) atTop = G x := by
    rw [Filter.liminf_congr (he x),Filter.liminf_const]
  calc
    _ = ∫⁻ x, Filter.liminf (fun n => F n x) atTop ∂μ :=
      lintegral_congr (fun x => (h x).symm)
    _ ≤ Filter.liminf (fun n => ∫⁻ x, F n x ∂μ) atTop :=
      lintegral_liminf_le hF
    _ ≤ C := by
      have h' := Filter.liminf_le_liminf (f := atTop)
        (Filter.Eventually.of_forall hC)
      simpa only [Filter.liminf_const] using h'

/-- Both compensated endpoint estimates extend to arbitrary measurable
currents with integrable stationary incident eighth power. The bound
does not retain a deterministic cap on the current. -/
theorem exists_pathEndpoint_eighth_moment_le_integrable
    (D : StationaryModel) (U : Rect)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (V : Axis → (Environment × GridOffset U) → ℝ)
      (_hV : ∀ i, Measurable (V i))
      (_hI : Integrable (fun a => currentBudget V a^8) (jointLaw D U))
      (start : Lattice) (T : ℝ), 1 ≤ T → ∀ b : Bool,
      let s := if b then (1:ℝ) else -1
      let Φ := if b then qfbForwardCompensator U V else qfbBackwardCompensator U V
      (∫⁻ q, pathEndpointMoment V s Φ start T q
        ∂tiledAugmentedQuenchedLaw D U start) ≤
      ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) := by
  obtain ⟨C₁,hC₁,hf⟩ := exists_forward_path_eighth_moment_le D U
  obtain ⟨C₂,hC₂,hb⟩ := exists_adjoint_endpoint_eighth_moment_le D U hrev
  let C := 400000*C₁+781250*C₂
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro V _hV _hI start T hT b
  dsimp only
  let s := if b then (1:ℝ) else -1
  let Φ := fun W : Axis → (Environment × GridOffset U) → ℝ =>
    if b then qfbForwardCompensator U W else qfbBackwardCompensator U W
  let μ := tiledAugmentedQuenchedLaw D U start
  let F := fun m => pathEndpointMoment (clipCurrent m V) s (Φ (clipCurrent m V)) start T
  have hmeas (m : ℕ) : Measurable (F m) := by
    apply measurable_pathEndpointMoment _ (measurable_clipCurrent m V _hV)
    cases b
    · exact measurable_qfbBackwardCompensator _ (measurable_clipCurrent m V _hV)
    · exact measurable_qfbForwardCompensator _ (measurable_clipCurrent m V _hV)
  have hlocal (m : ℕ) : (∫ a, currentBudget (clipCurrent m V) a^8 ∂jointLaw D U) ≤
      ∫ a, currentBudget V a^8 ∂jointLaw D U := by
    refine integral_mono_of_nonneg ?_ _hI ?_
    · exact ae_of_all _ fun a => pow_nonneg (currentBudget_nonneg _ _) _
    · exact ae_of_all _ fun a =>
        pow_le_pow_left₀ (currentBudget_nonneg _ _) (currentBudget_clip_le m V a) 8
  have hnon (m : ℕ) : 0 ≤ ∫ a, currentBudget (clipCurrent m V) a^8 ∂jointLaw D U :=
    integral_nonneg fun _ => by positivity
  apply lintegral_le_of_eventually_pathwise_eq μ F
    (pathEndpointMoment V s (Φ V) start T) hmeas
    (eventually_clip_pathEndpointMoment_eq V s b start T)
  intro m
  let W := clipCurrent m V
  have hW := measurable_clipCurrent m V _hV
  have hWB := norm_clipCurrent_le m V
  have scale (r c : ℝ) (hr : 0 ≤ r) (hc : r * c ≤ C) :
      ENNReal.ofReal r * ENNReal.ofReal (c*T^4*(∫ a, currentBudget W a^8 ∂jointLaw D U)) ≤
        ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) := by
    rw [← ENNReal.ofReal_mul hr, ← mul_assoc, ← mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
      (show 0 ≤ T^4 by positivity)) (hnon m)).trans
      (mul_le_mul_of_nonneg_left (hlocal m) (by dsimp [C]; positivity))
  cases b
  · change (∫⁻ q, pathEndpointMoment W (-1) (qfbBackwardCompensator U W) start T q ∂μ) ≤ _
    calc
      _ ≤ 781250*(∫⁻ a, ∫⁻ z, pathEndpointMoment W 1 (qfbBackwardCompensator U W) 0 T (a,z)
          ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U) :=
        lintegral_backwardEndpoint_le_adjoint D U W hW start T
      _ ≤ 781250*ENNReal.ofReal (C₂*T^4*(∫ a, currentBudget W a^8 ∂jointLaw D U)) :=
        mul_le_mul_right (hb W hW m hWB T hT) _
      _ ≤ _ := by
        rw [← ENNReal.ofReal_ofNat]
        exact scale 781250 C₂ (by norm_num) (by dsimp [C]; linarith)
  · change (∫⁻ q, pathEndpointMoment W 1 (qfbForwardCompensator U W) start T q ∂μ) ≤ _
    let H := fun q : (Environment × GridOffset U) × QuenchedSpace =>
      ⨆ t : Set.Icc (0:ℝ) T, ENNReal.ofReal ((qfbForwardResidual U W q.1 start t.1 q.2)^8)
    calc
      _ ≤ ∫⁻ q, 400000*H q ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_goodRateTwoGaps_tiledAugmentedQuenchedLaw D U start] with q hg
        simpa only [H, signedResidual, qfbForwardResidual, one_mul] using
          pathEndpointMoment_le_signedPathSup W 1 (qfbForwardCompensator U W)
            q.1 start q.2 hg (by linarith : 0 ≤ T)
      _ = 400000*(∫⁻ q, H q ∂μ) := lintegral_const_mul' _ H (by norm_num)
      _ ≤ 400000*ENNReal.ofReal (C₁*T^4*(∫ a, currentBudget W a^8 ∂jointLaw D U)) :=
        mul_le_mul_right (hf W hW m hWB start T hT) _
      _ ≤ _ := by
        rw [← ENNReal.ofReal_ofNat]
        exact scale 400000 C₁ (by norm_num) (by dsimp [C]; linarith)

/-- The compensated forward and backward path estimates give the maximal
eighth moment of the actual time integral of the divergence. -/
theorem exists_divergence_occupation_eighth_moment_le
    (D : StationaryModel) (U : Rect)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (V : Axis → (Environment × GridOffset U) → ℝ)
      (_hV : ∀ i, Measurable (V i))
      (_hI : Integrable (fun a => currentBudget V a^8) (jointLaw D U))
      (start : Lattice) (T : ℝ), 1 ≤ T →
      (∫⁻ q, ⨆ t : Set.Icc (0:ℝ) T,
        ENNReal.ofReal ((qfbCurrentOccupation U (qfbCurrentDivergence U V)
          q.1 start t.val q.2)^8) ∂tiledAugmentedQuenchedLaw D U start) ≤
      ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) := by
  obtain ⟨C,hC,h⟩ := exists_pathEndpoint_eighth_moment_le_integrable D U hrev
  refine ⟨(6+390625)*C,by positivity,?_⟩
  intro V _hV _hI start T hT
  let μ := tiledAugmentedQuenchedLaw D U start
  let F := pathEndpointMoment V 1 (qfbForwardCompensator U V) start T
  let G := pathEndpointMoment V (-1) (qfbBackwardCompensator U V) start T
  have hF := measurable_pathEndpointMoment V _hV 1 _ (measurable_qfbForwardCompensator V _hV) start T
  have hG := measurable_pathEndpointMoment V _hV (-1) _ (measurable_qfbBackwardCompensator V _hV) start T
  have hf : (∫⁻ q, F q ∂μ) ≤ ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) :=
    h V _hV _hI start T hT true
  have hb : (∫⁻ q, G q ∂μ) ≤ ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) :=
    h V _hV _hI start T hT false
  have ht : 0 ≤ T := by linarith
  calc
    _ ≤ ∫⁻ q, 6 * F q + 390625 * G q ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_goodRateTwoGaps_tiledAugmentedQuenchedLaw D U start] with q hg
      apply iSup_le
      intro t
      have h₁ := signedPathSup_le_pathEndpointMoment V 1 (qfbForwardCompensator U V)
        q.1 start q.2 hg ht
      have h₂ := signedPathSup_le_pathEndpointMoment V (-1) (qfbBackwardCompensator U V)
        q.1 start q.2 hg ht
      let x := qfbForwardResidual U V q.1 start t.val q.2
      let y := qfbBackwardResidual U V q.1 start t.val q.2
      have hx : ENNReal.ofReal (x^8) ≤ F q := by
        simpa only [x,F,signedResidual,qfbForwardResidual,one_mul] using
          (le_iSup (fun t : Set.Icc (0:ℝ) T =>
            ENNReal.ofReal ((signedResidual V 1 (qfbForwardCompensator U V)
              q.1 start t.val q.2)^8)) t).trans h₁
      have hy : ENNReal.ofReal (y^8) ≤ G q := by
        simpa only [y,G,signedResidual,qfbBackwardResidual,neg_one_mul] using
          (le_iSup (fun t : Set.Icc (0:ℝ) T =>
            ENNReal.ofReal ((signedResidual V (-1) (qfbBackwardCompensator U V)
              q.1 start t.val q.2)^8)) t).trans h₂
      rw [← qfb_residuals_add U V q.1 start t.val q.2]
      change ENNReal.ofReal ((x+y)^8) ≤ _
      exact eighth_moment_add_le (norm_add_le x y) hx hy
    _ = 6 * (∫⁻ q, F q ∂μ) + 390625 * (∫⁻ q, G q ∂μ) := by
      rw [lintegral_add_left (hF.const_mul 6), lintegral_const_mul _ hF,
        lintegral_const_mul _ hG]
    _ ≤ 6 * ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) +
        390625 * ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) :=
      add_le_add (mul_le_mul_right hf _) (mul_le_mul_right hb _)
    _ = _ := by
      rw [← add_mul]
      norm_num only [show (6 + 390625 : ℝ≥0∞) = 390631 by norm_num]
      rw [← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 390631)]
      congr 1
      ring

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
