import SquareIce.Probability.CorrectedNaturalJointInitialVisibility

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Arbitrary strict-prefix visibility from the joint corrected path

On a good fixed-time count stratum, the two corrected coordinates determine
raw displacement after adding back their deterministic drift. We recover
successive arrivals using only countable rational-time coordinates: a rational
`q` precedes the next arrival exactly when all rational samples from the last
holding interval up to `q` agree pairwise. Directed choices are recovered by
rational samples in the adjacent holding intervals.

The construction is global and measurable. Correctness is pointwise on every
good stratum, and hence the restricted quenched pushforward laws are preserved.
No null completion, common-time conditional-expectation representative, or
nonzero-corrector reconstruction is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalJointPrefixVisibility

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalJointInitialVisibility
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLoss
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLossClient
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalNullVisibilityObstruction

/-- Joint corrected paths through an arbitrary nonnegative horizon. -/
abbrev JointCorrectedPath (s : ℝ≥0) := Axis → Set.Iic s → ℂ

/-- Add the deterministic diagonal drift back to a joint corrected path. -/
def jointPrefixRawPath {s : ℝ≥0} (_start : Lattice) (p : JointCorrectedPath s) :
    JointCorrectedPath s :=
  fun i t => p i t + (t.1.1 : ℂ) * exitVisibilityDiagonalDrift i

private abbrev BoundedRational (s : ℝ≥0) :=
  {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (s : ℝ)}

private def rationalTime {s : ℝ≥0} (q : BoundedRational s) : Set.Iic s :=
  ⟨⟨(q.1 : ℝ), q.2.1⟩, Set.mem_Iic.mpr (by
    change (q.1 : ℝ) ≤ (s : ℝ)
    exact q.2.2)⟩

private def rawVector {s : ℝ≥0} (start : Lattice) (p : JointCorrectedPath s)
    (t : Set.Iic s) : Axis → ℂ :=
  fun i => jointPrefixRawPath start p i t

/-- Pairwise constancy of all rational samples in the closed interval between
the real lower endpoint `a` and the rational upper endpoint `q`. -/
private def plateauFrom {s : ℝ≥0} (start : Lattice) (p : JointCorrectedPath s)
    (a : ℝ) (q : BoundedRational s) : Prop :=
  ∀ r u : BoundedRational s,
    a ≤ (r.1 : ℝ) → (r.1 : ℝ) ≤ (q.1 : ℝ) →
    a ≤ (u.1 : ℝ) → (u.1 : ℝ) ≤ (q.1 : ℝ) →
    rawVector start p (rationalTime r) = rawVector start p (rationalTime u)

private def nextArrivalExtended {s : ℝ≥0} (start : Lattice)
    (p : JointCorrectedPath s) (a : ℝ) : ℝ≥0∞ := by
  classical
  exact ⨆ q : BoundedRational s,
    if plateauFrom start p a q then ENNReal.ofReal (q.1 : ℝ) else 0

/-- The next arrival after a previously recovered real lower endpoint. -/
def nextArrivalObservation {s : ℝ≥0} (start : Lattice)
    (p : JointCorrectedPath s) (a : ℝ) : ℝ :=
  (nextArrivalExtended start p a).toReal

/-- Successive arrival observations, starting with the holding interval at zero. -/
def jointArrivalObservation {s : ℝ≥0} (start : Lattice)
    (p : JointCorrectedPath s) : ℕ → ℝ
  | 0 => nextArrivalObservation start p 0
  | n + 1 => nextArrivalObservation start p (jointArrivalObservation start p n)

/-- Gaps between successive recovered arrivals. -/
def jointGapObservation {s : ℝ≥0} (start : Lattice)
    (p : JointCorrectedPath s) (n : ℕ) : ℝ :=
  jointArrivalObservation start p n -
    match n with
    | 0 => 0
    | k + 1 => jointArrivalObservation start p k

lemma measurable_jointPrefixRawPath {s : ℝ≥0} (start : Lattice) :
    Measurable (jointPrefixRawPath (s := s) start) := by
  unfold jointPrefixRawPath
  fun_prop

private lemma measurable_rawVector {s : ℝ≥0} (start : Lattice) (t : Set.Iic s) :
    Measurable (fun p : JointCorrectedPath s => rawVector start p t) := by
  unfold rawVector jointPrefixRawPath
  fun_prop

private lemma measurableSet_plateauFrom {s : ℝ≥0} (start : Lattice)
    (q : BoundedRational s) :
    MeasurableSet {x : JointCorrectedPath s × ℝ |
      plateauFrom start x.1 x.2 q} := by
  unfold plateauFrom
  simp only [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro r
  apply MeasurableSet.iInter
  intro u
  have heq : MeasurableSet {x : JointCorrectedPath s × ℝ |
      rawVector start x.1 (rationalTime r) = rawVector start x.1 (rationalTime u)} :=
    measurableSet_eq_fun
      ((measurable_rawVector start (rationalTime r)).comp measurable_fst)
      ((measurable_rawVector start (rationalTime u)).comp measurable_fst)
  by_cases hrq : (r.1 : ℝ) ≤ (q.1 : ℝ)
  · by_cases huq : (u.1 : ℝ) ≤ (q.1 : ℝ)
    · simp only [hrq, huq, true_implies]
      have hr : MeasurableSet {x : JointCorrectedPath s × ℝ |
          x.2 ≤ (r.1 : ℝ)} := measurableSet_le measurable_snd measurable_const
      have hu : MeasurableSet {x : JointCorrectedPath s × ℝ |
          x.2 ≤ (u.1 : ℝ)} := measurableSet_le measurable_snd measurable_const
      have hset : {x : JointCorrectedPath s × ℝ |
          x.2 ≤ (r.1 : ℝ) → x.2 ≤ (u.1 : ℝ) →
            rawVector start x.1 (rationalTime r) =
              rawVector start x.1 (rationalTime u)} =
          ({x : JointCorrectedPath s × ℝ | ¬x.2 ≤ (r.1 : ℝ)} ∪
            {x : JointCorrectedPath s × ℝ | ¬x.2 ≤ (u.1 : ℝ)}) ∪
          {x : JointCorrectedPath s × ℝ |
            rawVector start x.1 (rationalTime r) =
              rawVector start x.1 (rationalTime u)} := by
        ext x
        by_cases hxr : x.2 ≤ (r.1 : ℝ) <;> by_cases hxu : x.2 ≤ (u.1 : ℝ) <;>
          simp_all
      rw [hset]
      exact (hr.compl.union hu.compl).union heq
    · simp [huq]
  · simp [hrq]

/-- The uncurried next-arrival observable is measurable jointly in path and
its real lower endpoint. -/
private lemma measurable_nextArrivalObservation_uncurried {s : ℝ≥0}
    (start : Lattice) :
    Measurable (fun x : JointCorrectedPath s × ℝ =>
      nextArrivalObservation start x.1 x.2) := by
  apply ENNReal.measurable_toReal.comp
  unfold nextArrivalExtended
  apply Measurable.iSup
  intro q
  apply Measurable.ite (measurableSet_plateauFrom start q)
  · exact measurable_const
  · exact measurable_const

@[fun_prop]
theorem measurable_jointArrivalObservation {s : ℝ≥0} (start : Lattice) (n : ℕ) :
    Measurable (fun p : JointCorrectedPath s => jointArrivalObservation start p n) := by
  induction n with
  | zero =>
      exact (measurable_nextArrivalObservation_uncurried start).comp
        (measurable_id.prodMk measurable_const)
  | succ n ih =>
      exact (measurable_nextArrivalObservation_uncurried start).comp
        (measurable_id.prodMk ih)

@[fun_prop]
theorem measurable_jointGapObservation {s : ℝ≥0} (start : Lattice) (n : ℕ) :
    Measurable (fun p : JointCorrectedPath s => jointGapObservation start p n) := by
  cases n with
  | zero =>
      simpa [jointGapObservation] using measurable_jointArrivalObservation start 0
  | succ n =>
      exact (measurable_jointArrivalObservation start (n + 1)).sub
        (measurable_jointArrivalObservation start n)

private lemma rawPath_apply {s : ℝ≥0} (start : Lattice) (z : QuenchedSpace)
    (i : Axis) (t : Set.Iic s) :
    jointPrefixRawPath start
      (jointCorrectedPastPath diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start s z) i t =
    latticeCoordinate i (displacement start z.2
      ((realizedJumpClock z.1).count (t.1 : ℝ))) := by
  unfold jointPrefixRawPath jointCorrectedPastPath
  rw [continuousCorrectedProcess_diagonalArrowObservable]
  simp

private lemma rawVector_eq_displacement {s : ℝ≥0} (start : Lattice)
    (z : QuenchedSpace) (t : Set.Iic s) (n : ℕ)
    (hn : (realizedJumpClock z.1).count (t.1 : ℝ) = n) :
    rawVector start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start s z) t =
    fun i => latticeCoordinate i (displacement start z.2 n) := by
  funext i
  rw [show rawVector start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start s z) t i = _ from rawPath_apply start z i t,
    hn]

/-- The arrival immediately preceding gap `n`, with time zero before gap zero. -/
private def previousArrivalTime (g : RateTwoClockSpace) : ℕ → ℝ
  | 0 => 0
  | n + 1 => arrivalTime g n

private lemma previousArrivalTime_lt_arrivalTime (g : RateTwoClockSpace)
    (hg : GoodRateTwoGaps g) (n : ℕ) :
    previousArrivalTime g n < arrivalTime g n := by
  cases n with
  | zero => simpa [previousArrivalTime] using hg.positive 0
  | succ n =>
      rw [previousArrivalTime, arrivalTime_succ]
      exact lt_add_of_pos_right _ (hg.positive (n + 1))

private lemma arrivalTime_lt_next (g : RateTwoClockSpace)
    (hg : GoodRateTwoGaps g) (n : ℕ) : arrivalTime g n < arrivalTime g (n + 1) := by
  rw [arrivalTime_succ]
  exact lt_add_of_pos_right _ (hg.positive (n + 1))

private lemma previousArrivalTime_nonneg (g : RateTwoClockSpace)
    (hg : GoodRateTwoGaps g) (n : ℕ) : 0 ≤ previousArrivalTime g n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      change 0 ≤ arrivalTime g n
      exact ih.trans (previousArrivalTime_lt_arrivalTime g hg n).le

private lemma arrivalTime_nonneg (g : RateTwoClockSpace)
    (hg : GoodRateTwoGaps g) (n : ℕ) : 0 ≤ arrivalTime g n :=
  (previousArrivalTime_nonneg g hg n).trans
    (previousArrivalTime_lt_arrivalTime g hg n).le

private lemma count_previousArrivalTime (z : QuenchedSpace)
    (hg : GoodRateTwoGaps z.1) (n : ℕ) :
    (realizedJumpClock z.1).count (previousArrivalTime z.1 n) = n := by
  cases n with
  | zero =>
      rw [previousArrivalTime, realizedJumpClock_of_good z.1 hg,
        (goodJumpClock z.1 hg).count_eq_zero_iff]
      exact (goodJumpClock z.1 hg).first_pos
  | succ n =>
      rw [previousArrivalTime, realizedJumpClock_of_good z.1 hg,
        ← goodJumpClock_jumpTime]
      exact (goodJumpClock z.1 hg).count_jumpTime n

private lemma count_between_previous_and_current (z : QuenchedSpace)
    (hg : GoodRateTwoGaps z.1) (n : ℕ) {t : ℝ}
    (hlower : previousArrivalTime z.1 n ≤ t)
    (hupper : t < arrivalTime z.1 n) :
    (realizedJumpClock z.1).count t = n := by
  cases n with
  | zero =>
      rw [realizedJumpClock_of_good z.1 hg,
        (goodJumpClock z.1 hg).count_eq_zero_iff]
      simpa [goodJumpClock_jumpTime] using hupper
  | succ n =>
      rw [realizedJumpClock_of_good z.1 hg,
        (goodJumpClock z.1 hg).count_eq_succ_iff]
      constructor
      · simpa [previousArrivalTime, goodJumpClock_jumpTime] using hlower
      · simpa [arrivalTime_succ, goodJumpClock_jumpTime] using hupper

private lemma count_between_current_and_next (z : QuenchedSpace)
    (hg : GoodRateTwoGaps z.1) (n : ℕ) {t : ℝ}
    (hlower : arrivalTime z.1 n ≤ t)
    (hupper : t < arrivalTime z.1 (n + 1)) :
    (realizedJumpClock z.1).count t = n + 1 := by
  rw [realizedJumpClock_of_good z.1 hg,
    (goodJumpClock z.1 hg).count_eq_succ_iff]
  constructor
  · simpa [goodJumpClock_jumpTime] using hlower
  · simpa [arrivalTime_succ, goodJumpClock_jumpTime] using hupper

private lemma successive_displacement_ne (start : Lattice) (C : ℕ → Choice) (n : ℕ) :
    (fun i => latticeCoordinate i (displacement start C n)) ≠
      (fun i => latticeCoordinate i (displacement start C (n + 1))) := by
  intro h
  have hi := congrFun h (C n).1
  rw [displacement_succ] at hi
  rcases hC : C n with ⟨i, b⟩
  rw [hC] at hi
  fin_cases i <;> cases b <;>
    norm_num [spatialJump, latticeCoordinate, InfiniteVolume.step] at hi

/-- The rational-constancy supremum from the preceding holding interval is
exactly the next arrival. -/
private lemma nextArrivalExtended_eq {s : ℝ≥0} (start : Lattice)
    {z : QuenchedSpace} (hg : GoodRateTwoGaps z.1) {n : ℕ}
    (hn : arrivalTime z.1 n ≤ (s : ℝ)) :
    nextArrivalExtended start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start s z) (previousArrivalTime z.1 n) =
    ENNReal.ofReal (arrivalTime z.1 n) := by
  classical
  let p := jointCorrectedPastPath diagonalArrowObservable
    exitVisibilityDiagonalEnvironment start s z
  have hprev : previousArrivalTime z.1 n < arrivalTime z.1 n :=
    previousArrivalTime_lt_arrivalTime z.1 hg n
  have hnext : arrivalTime z.1 n < arrivalTime z.1 (n + 1) :=
    arrivalTime_lt_next z.1 hg n
  apply le_antisymm
  · apply iSup_le
    intro q
    by_cases hplateau : plateauFrom start p (previousArrivalTime z.1 n) q
    · rw [if_pos hplateau]
      apply ENNReal.ofReal_le_ofReal
      by_contra hnot
      have hgt : arrivalTime z.1 n < (q.1 : ℝ) := lt_of_not_ge hnot
      obtain ⟨l, hl0, hl1⟩ := exists_rat_btwn hprev
      have hlq : (l : ℝ) ≤ (q.1 : ℝ) := hl1.le.trans hgt.le
      have hl0' : 0 ≤ (l : ℝ) :=
        (previousArrivalTime_nonneg z.1 hg n).trans hl0.le
      let L : BoundedRational s := ⟨l, hl0', hlq.trans q.2.2⟩
      have hright : arrivalTime z.1 n < min (q.1 : ℝ) (arrivalTime z.1 (n + 1)) :=
        lt_min hgt hnext
      obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn hright
      have hrq : (r : ℝ) ≤ (q.1 : ℝ) :=
        hr1.le.trans (min_le_left (q.1 : ℝ) (arrivalTime z.1 (n + 1)))
      have hrnext : (r : ℝ) < arrivalTime z.1 (n + 1) :=
        hr1.trans_le (min_le_right (q.1 : ℝ) (arrivalTime z.1 (n + 1)))
      have hr0' : 0 ≤ (r : ℝ) := (arrivalTime_nonneg z.1 hg n).trans hr0.le
      let R : BoundedRational s := ⟨r, hr0', hrq.trans q.2.2⟩
      have heq := hplateau L R hl0.le hlq (hprev.le.trans hr0.le) hrq
      have hcountL : (realizedJumpClock z.1).count (L.1 : ℝ) = n :=
        count_between_previous_and_current z hg n hl0.le (by exact hl1)
      have hcountR : (realizedJumpClock z.1).count (R.1 : ℝ) = n + 1 :=
        count_between_current_and_next z hg n hr0.le hrnext
      rw [rawVector_eq_displacement start z (rationalTime L) n hcountL,
        rawVector_eq_displacement start z (rationalTime R) (n + 1) hcountR] at heq
      exact successive_displacement_ne start z.2 n heq
    · rw [if_neg hplateau]
      exact bot_le
  · apply le_of_forall_lt
    intro a ha
    obtain ⟨q, hq, haq, hqg⟩ := ENNReal.lt_iff_exists_rat_btwn.mp ha
    have hq0 : 0 ≤ (q : ℝ) := by exact_mod_cast hq
    have haq' : a < ENNReal.ofReal (q : ℝ) := by
      simpa only [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hq0] using haq
    have hqg' : ENNReal.ofReal (q : ℝ) < ENNReal.ofReal (arrivalTime z.1 n) := by
      simpa only [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hq0] using hqg
    have hqreal : (q : ℝ) < arrivalTime z.1 n :=
      (ENNReal.ofReal_lt_ofReal_iff
        ((previousArrivalTime_nonneg z.1 hg n).trans_lt hprev)).mp hqg'
    have hq1 : (q : ℝ) ≤ (s : ℝ) := hqreal.le.trans hn
    let qr : BoundedRational s := ⟨q, hq0, hq1⟩
    have hplateau : plateauFrom start p (previousArrivalTime z.1 n) qr := by
      intro r u hpr hrq hpu huq
      have hcountR : (realizedJumpClock z.1).count (r.1 : ℝ) = n :=
        count_between_previous_and_current z hg n hpr (hrq.trans_lt hqreal)
      have hcountU : (realizedJumpClock z.1).count (u.1 : ℝ) = n :=
        count_between_previous_and_current z hg n hpu (huq.trans_lt hqreal)
      rw [rawVector_eq_displacement start z (rationalTime r) n hcountR,
        rawVector_eq_displacement start z (rationalTime u) n hcountU]
    have hscore : ENNReal.ofReal (q : ℝ) ≤ nextArrivalExtended start p
        (previousArrivalTime z.1 n) := by
      have h := le_iSup (fun v : BoundedRational s =>
        if plateauFrom start p (previousArrivalTime z.1 n) v then
          ENNReal.ofReal (v.1 : ℝ) else 0) qr
      rw [if_pos hplateau] at h
      exact h
    exact haq'.trans_le hscore

theorem nextArrivalObservation_eq_arrivalTime {s : ℝ≥0} (start : Lattice)
    {z : QuenchedSpace} (hg : GoodRateTwoGaps z.1) {n : ℕ}
    (hn : arrivalTime z.1 n ≤ (s : ℝ)) :
    nextArrivalObservation start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start s z) (previousArrivalTime z.1 n) =
    arrivalTime z.1 n := by
  change (nextArrivalExtended start _ (previousArrivalTime z.1 n)).toReal = _
  rw [nextArrivalExtended_eq start hg hn,
    ENNReal.toReal_ofReal (arrivalTime_nonneg z.1 hg n)]

private lemma arrivalTime_le_of_mem_goodStratum {s : ℝ≥0} {k n : ℕ}
    {z : QuenchedSpace} (hz : z ∈ goodRealTimeStratum s k) (hn : n < k) :
    arrivalTime z.1 n ≤ (s : ℝ) := by
  have hc : (goodJumpClock z.1 hz.2).count (s : ℝ) = k :=
    goodJumpClock_count_eq_of_quenchedStraddle z hz.2 hz.1
  have hn' : n < (goodJumpClock z.1 hz.2).count (s : ℝ) := hc.symm ▸ hn
  simpa [goodJumpClock_jumpTime] using
    (goodJumpClock z.1 hz.2).jumpTime_le_of_lt_count hn'

/-- Every arrival below the terminal count is recovered exactly. -/
theorem jointArrivalObservation_eq_arrivalTime {s : ℝ≥0} (start : Lattice)
    {z : QuenchedSpace} {k n : ℕ} (hz : z ∈ goodRealTimeStratum s k)
    (hn : n < k) :
    jointArrivalObservation start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start s z) n = arrivalTime z.1 n := by
  induction n with
  | zero =>
      change nextArrivalObservation start _ 0 = _
      exact nextArrivalObservation_eq_arrivalTime start hz.2
        (arrivalTime_le_of_mem_goodStratum hz hn)
  | succ n ih =>
      have hn' : n < k := Nat.lt_trans (Nat.lt_succ_self n) hn
      change nextArrivalObservation start _ (jointArrivalObservation start _ n) = _
      rw [ih hn']
      exact nextArrivalObservation_eq_arrivalTime start hz.2
        (arrivalTime_le_of_mem_goodStratum hz hn)

/-- Every strict-prefix clock gap is recovered exactly. -/
theorem jointGapObservation_eq_gap {s : ℝ≥0} (start : Lattice)
    {z : QuenchedSpace} {k n : ℕ} (hz : z ∈ goodRealTimeStratum s k)
    (hn : n < k) :
    jointGapObservation start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start s z) n = z.1 n := by
  cases n with
  | zero =>
      simp [jointGapObservation, jointArrivalObservation_eq_arrivalTime start hz hn,
        arrivalTime_zero]
  | succ n =>
      have hn' : n < k := Nat.lt_trans (Nat.lt_succ_self n) hn
      rw [jointGapObservation, jointArrivalObservation_eq_arrivalTime start hz hn,
        jointArrivalObservation_eq_arrivalTime start hz hn', arrivalTime_succ]
      ring

private def terminalTime {s : ℝ≥0} : Set.Iic s := ⟨s, Set.mem_Iic.mpr le_rfl⟩

/-- The rational coordinates together with the fixed terminal coordinate.
The terminal coordinate is needed when an arrival occurs exactly at the horizon. -/
private abbrev SamplePoint (s : ℝ≥0) := Option (BoundedRational s)

private def sampleReal {s : ℝ≥0} : SamplePoint s → ℝ
  | some q => (q.1 : ℝ)
  | none => (s : ℝ)

private def sampleTime {s : ℝ≥0} : SamplePoint s → Set.Iic s
  | some q => rationalTime q
  | none => terminalTime

private def samplesConstantFrom {s : ℝ≥0} (start : Lattice)
    (p : JointCorrectedPath s) (a b : ℝ) : Prop :=
  ∀ r u : SamplePoint s,
    a ≤ sampleReal r → sampleReal r ≤ b →
    a ≤ sampleReal u → sampleReal u ≤ b →
    rawVector start p (sampleTime r) = rawVector start p (sampleTime u)

private def initialJumpWitness {s : ℝ≥0} (start : Lattice)
    (p : JointCorrectedPath s) (a : ℝ) (c : Choice) : Prop :=
  ∃ t : SamplePoint s,
    a ≤ sampleReal t ∧ samplesConstantFrom start p a (sampleReal t) ∧
    rawVector start p (sampleTime t) =
      fun i => latticeCoordinate i (spatialJump c)

private def successorJumpWitness {s : ℝ≥0} (start : Lattice)
    (p : JointCorrectedPath s) (previous current : ℝ) (c : Choice) : Prop :=
  ∃ u : BoundedRational s, previous < (u.1 : ℝ) ∧ (u.1 : ℝ) < current ∧
    ∃ t : SamplePoint s,
      current ≤ sampleReal t ∧ samplesConstantFrom start p current (sampleReal t) ∧
      (fun i => rawVector start p (sampleTime t) i -
        rawVector start p (rationalTime u) i) =
      fun i => latticeCoordinate i (spatialJump c)

private def choiceOfWitness (w : Choice → Prop) : Choice := by
  classical
  exact if w (0, true) then (0, true) else
    if w (0, false) then (0, false) else
      if w (1, true) then (1, true) else (1, false)

/-- Every directed choice in a strict prefix is read from adjacent holding
intervals, again using only fixed sample coordinates. -/
def jointChoiceObservation {s : ℝ≥0} (start : Lattice)
    (p : JointCorrectedPath s) : ℕ → Choice
  | 0 => choiceOfWitness (initialJumpWitness start p (jointArrivalObservation start p 0))
  | n + 1 => choiceOfWitness (successorJumpWitness start p
      (jointArrivalObservation start p n) (jointArrivalObservation start p (n + 1)))

private lemma measurableSet_samplesConstantFrom {s : ℝ≥0} (start : Lattice)
    (b : ℝ) :
    MeasurableSet {x : JointCorrectedPath s × ℝ |
      samplesConstantFrom start x.1 x.2 b} := by
  unfold samplesConstantFrom
  simp only [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro r
  apply MeasurableSet.iInter
  intro u
  have heq : MeasurableSet {x : JointCorrectedPath s × ℝ |
      rawVector start x.1 (sampleTime r) = rawVector start x.1 (sampleTime u)} :=
    measurableSet_eq_fun
      ((measurable_rawVector start (sampleTime r)).comp measurable_fst)
      ((measurable_rawVector start (sampleTime u)).comp measurable_fst)
  by_cases hrb : sampleReal r ≤ b
  · by_cases hub : sampleReal u ≤ b
    · simp only [hrb, hub, true_implies]
      have hr : MeasurableSet {x : JointCorrectedPath s × ℝ |
          x.2 ≤ sampleReal r} := measurableSet_le measurable_snd measurable_const
      have hu : MeasurableSet {x : JointCorrectedPath s × ℝ |
          x.2 ≤ sampleReal u} := measurableSet_le measurable_snd measurable_const
      have hset : {x : JointCorrectedPath s × ℝ |
          x.2 ≤ sampleReal r → x.2 ≤ sampleReal u →
            rawVector start x.1 (sampleTime r) = rawVector start x.1 (sampleTime u)} =
          ({x : JointCorrectedPath s × ℝ | ¬x.2 ≤ sampleReal r} ∪
            {x : JointCorrectedPath s × ℝ | ¬x.2 ≤ sampleReal u}) ∪
          {x : JointCorrectedPath s × ℝ |
            rawVector start x.1 (sampleTime r) = rawVector start x.1 (sampleTime u)} := by
        ext x
        by_cases hxr : x.2 ≤ sampleReal r <;> by_cases hxu : x.2 ≤ sampleReal u <;>
          simp_all
      rw [hset]
      exact (hr.compl.union hu.compl).union heq
    · simp [hub]
  · simp [hrb]

private lemma measurableSet_initialJumpWitness {s : ℝ≥0} (start : Lattice)
    (c : Choice) :
    MeasurableSet {x : JointCorrectedPath s × ℝ |
      initialJumpWitness start x.1 x.2 c} := by
  unfold initialJumpWitness
  simp only [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro t
  have h0 : MeasurableSet {x : JointCorrectedPath s × ℝ | x.2 ≤ sampleReal t} :=
    measurableSet_le measurable_snd measurable_const
  have h1 := measurableSet_samplesConstantFrom (s := s) start (sampleReal t)
  have h2 : MeasurableSet {x : JointCorrectedPath s × ℝ |
      rawVector start x.1 (sampleTime t) =
        fun i => latticeCoordinate i (spatialJump c)} :=
    measurableSet_eq_fun ((measurable_rawVector start (sampleTime t)).comp measurable_fst)
      measurable_const
  exact h0.inter (h1.inter h2)

private lemma measurableSet_successorJumpWitness {s : ℝ≥0} (start : Lattice)
    (c : Choice) :
    MeasurableSet {x : (JointCorrectedPath s × ℝ) × ℝ |
      successorJumpWitness start x.1.1 x.1.2 x.2 c} := by
  unfold successorJumpWitness
  simp only [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro u
  rw [Set.setOf_and]
  apply MeasurableSet.inter
  · exact measurableSet_lt (measurable_snd.comp measurable_fst) measurable_const
  rw [Set.setOf_and]
  apply MeasurableSet.inter
  · exact measurableSet_lt measurable_const measurable_snd
  rw [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro t
  have h2 : MeasurableSet {x : (JointCorrectedPath s × ℝ) × ℝ |
      x.2 ≤ sampleReal t} := measurableSet_le measurable_snd measurable_const
  have hcur : Measurable (fun x : (JointCorrectedPath s × ℝ) × ℝ =>
      (x.1.1, x.2)) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h3 := (measurableSet_samplesConstantFrom (s := s) start
    (sampleReal t)).preimage hcur
  have hrawT : Measurable (fun x : (JointCorrectedPath s × ℝ) × ℝ =>
      rawVector start x.1.1 (sampleTime t)) :=
    (measurable_rawVector start (sampleTime t)).comp (measurable_fst.comp measurable_fst)
  have hrawU : Measurable (fun x : (JointCorrectedPath s × ℝ) × ℝ =>
      rawVector start x.1.1 (rationalTime u)) :=
    (measurable_rawVector start (rationalTime u)).comp (measurable_fst.comp measurable_fst)
  have h4 : MeasurableSet {x : (JointCorrectedPath s × ℝ) × ℝ |
      (fun i => rawVector start x.1.1 (sampleTime t) i -
        rawVector start x.1.1 (rationalTime u) i) =
      fun i => latticeCoordinate i (spatialJump c)} := by
    apply measurableSet_eq_fun _ measurable_const
    exact measurable_pi_lambda _ (fun i => ((measurable_pi_apply i).comp hrawT).sub
      ((measurable_pi_apply i).comp hrawU))
  exact h2.inter (h3.inter h4)

private lemma measurable_choiceOfWitness {X : Type*} [MeasurableSpace X]
    (w : Choice → X → Prop) (hw : ∀ c, MeasurableSet {x | w c x}) :
    Measurable (fun x => choiceOfWitness (fun c => w c x)) := by
  unfold choiceOfWitness
  apply Measurable.ite (hw (0, true)) measurable_const
  apply Measurable.ite (hw (0, false)) measurable_const
  apply Measurable.ite (hw (1, true)) measurable_const measurable_const

@[fun_prop]
theorem measurable_jointChoiceObservation {s : ℝ≥0} (start : Lattice) (n : ℕ) :
    Measurable (fun p : JointCorrectedPath s => jointChoiceObservation start p n) := by
  cases n with
  | zero =>
      simp only [jointChoiceObservation]
      apply measurable_choiceOfWitness
      intro c
      exact (measurableSet_initialJumpWitness start c).preimage
        (measurable_id.prodMk (measurable_jointArrivalObservation start 0))
  | succ n =>
      simp only [jointChoiceObservation]
      apply measurable_choiceOfWitness
      intro c
      exact (measurableSet_successorJumpWitness start c).preimage
        ((measurable_id.prodMk (measurable_jointArrivalObservation start n)).prodMk
          (measurable_jointArrivalObservation start (n + 1)))

private lemma sampleTime_coe {s : ℝ≥0} (t : SamplePoint s) :
    ((sampleTime t).1 : ℝ) = sampleReal t := by
  cases t <;> rfl

private lemma sampleReal_le {s : ℝ≥0} (t : SamplePoint s) : sampleReal t ≤ (s : ℝ) := by
  cases t with
  | none => exact le_rfl
  | some q => exact q.2.2

private lemma count_arrivalTime (z : QuenchedSpace)
    (hg : GoodRateTwoGaps z.1) (n : ℕ) :
    (realizedJumpClock z.1).count (arrivalTime z.1 n) = n + 1 := by
  rw [realizedJumpClock_of_good z.1 hg, ← goodJumpClock_jumpTime]
  exact (goodJumpClock z.1 hg).count_jumpTime n

/-- A constant sample block beginning at arrival `n` cannot cross arrival `n+1`. -/
private lemma rawVector_eq_current_of_samplesConstant {s : ℝ≥0} (start : Lattice)
    {z : QuenchedSpace} (hg : GoodRateTwoGaps z.1) {n : ℕ}
    (hn : arrivalTime z.1 n ≤ (s : ℝ)) (t : SamplePoint s)
    (hlower : arrivalTime z.1 n ≤ sampleReal t)
    (hconst : samplesConstantFrom start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start s z) (arrivalTime z.1 n) (sampleReal t)) :
    rawVector start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start s z) (sampleTime t) =
    fun i => latticeCoordinate i (displacement start z.2 (n + 1)) := by
  let p := jointCorrectedPastPath diagonalArrowObservable
    exitVisibilityDiagonalEnvironment start s z
  have hnext : arrivalTime z.1 n < arrivalTime z.1 (n + 1) :=
    arrivalTime_lt_next z.1 hg n
  by_cases ht : sampleReal t < arrivalTime z.1 (n + 1)
  · exact rawVector_eq_displacement start z (sampleTime t) (n + 1) (by
      rw [sampleTime_coe]
      exact count_between_current_and_next z hg n hlower ht)
  · exfalso
    have hnextt : arrivalTime z.1 (n + 1) ≤ sampleReal t := le_of_not_gt ht
    obtain ⟨l, hl0, hl1⟩ := exists_rat_btwn hnext
    have hl0' : 0 ≤ (l : ℝ) := (arrivalTime_nonneg z.1 hg n).trans hl0.le
    have hls : (l : ℝ) ≤ (s : ℝ) := hl1.le.trans (hnextt.trans (sampleReal_le t))
    let L : BoundedRational s := ⟨l, hl0', hls⟩
    have hcountL : (realizedJumpClock z.1).count (L.1 : ℝ) = n + 1 :=
      count_between_current_and_next z hg n hl0.le hl1
    by_cases heq : arrivalTime z.1 (n + 1) = sampleReal t
    · have heqraw := hconst (some L) t hl0.le (hl1.le.trans_eq heq) hlower le_rfl
      have hcountT : (realizedJumpClock z.1).count ((sampleTime t).1 : ℝ) = n + 2 := by
        rw [sampleTime_coe, ← heq]
        exact count_arrivalTime z hg (n + 1)
      rw [rawVector_eq_displacement start z (sampleTime (some L)) (n + 1) hcountL,
        rawVector_eq_displacement start z (sampleTime t) (n + 2) hcountT] at heqraw
      exact successive_displacement_ne start z.2 (n + 1) heqraw
    · have hltnext : arrivalTime z.1 (n + 1) < sampleReal t :=
        lt_of_le_of_ne hnextt heq
      have hsecond : arrivalTime z.1 (n + 1) < arrivalTime z.1 (n + 2) :=
        arrivalTime_lt_next z.1 hg (n + 1)
      have hright : arrivalTime z.1 (n + 1) <
          min (sampleReal t) (arrivalTime z.1 (n + 2)) := lt_min hltnext hsecond
      obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn hright
      have hrt : (r : ℝ) ≤ sampleReal t := hr1.le.trans (min_le_left _ _)
      have hrnext : (r : ℝ) < arrivalTime z.1 (n + 2) :=
        hr1.trans_le (min_le_right _ _)
      have hr0' : 0 ≤ (r : ℝ) := (arrivalTime_nonneg z.1 hg (n + 1)).trans hr0.le
      have hrs : (r : ℝ) ≤ (s : ℝ) := hrt.trans (sampleReal_le t)
      let R : BoundedRational s := ⟨r, hr0', hrs⟩
      have heqraw := hconst (some L) (some R) hl0.le (hl1.le.trans hnextt)
        (hnext.le.trans hr0.le) hrt
      have hcountR : (realizedJumpClock z.1).count (R.1 : ℝ) = n + 2 :=
        count_between_current_and_next z hg (n + 1) hr0.le hrnext
      rw [rawVector_eq_displacement start z (sampleTime (some L)) (n + 1) hcountL,
        rawVector_eq_displacement start z (sampleTime (some R)) (n + 2) hcountR] at heqraw
      exact successive_displacement_ne start z.2 (n + 1) heqraw

/-- Every visible arrival has a genuine right-hand sample block, including at
the terminal endpoint. -/
private lemma exists_rightSample {s : ℝ≥0} (start : Lattice)
    {z : QuenchedSpace} {k n : ℕ} (hz : z ∈ goodRealTimeStratum s k)
    (hn : n < k) :
    ∃ t : SamplePoint s,
      arrivalTime z.1 n ≤ sampleReal t ∧
      samplesConstantFrom start (jointCorrectedPastPath diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start s z) (arrivalTime z.1 n) (sampleReal t) ∧
      rawVector start (jointCorrectedPastPath diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start s z) (sampleTime t) =
      fun i => latticeCoordinate i (displacement start z.2 (n + 1)) := by
  let p := jointCorrectedPastPath diagonalArrowObservable
    exitVisibilityDiagonalEnvironment start s z
  have hns : arrivalTime z.1 n ≤ (s : ℝ) := arrivalTime_le_of_mem_goodStratum hz hn
  have hnext : arrivalTime z.1 n < arrivalTime z.1 (n + 1) :=
    arrivalTime_lt_next z.1 hz.2 n
  by_cases hlt : arrivalTime z.1 n < (s : ℝ)
  · have hbound : arrivalTime z.1 n < min (arrivalTime z.1 (n + 1)) (s : ℝ) :=
      lt_min hnext hlt
    obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn hbound
    have hrnext : (r : ℝ) < arrivalTime z.1 (n + 1) := hr1.trans_le (min_le_left _ _)
    have hrs : (r : ℝ) ≤ (s : ℝ) := hr1.le.trans (min_le_right _ _)
    have hr0' : 0 ≤ (r : ℝ) := (arrivalTime_nonneg z.1 hz.2 n).trans hr0.le
    let R : BoundedRational s := ⟨r, hr0', hrs⟩
    have hcount : (realizedJumpClock z.1).count (R.1 : ℝ) = n + 1 :=
      count_between_current_and_next z hz.2 n hr0.le hrnext
    refine ⟨some R, hr0.le, ?_, rawVector_eq_displacement start z (sampleTime (some R))
      (n + 1) hcount⟩
    intro u v hnu hru hnv hrv
    have hcountU : (realizedJumpClock z.1).count ((sampleTime u).1 : ℝ) = n + 1 := by
      rw [sampleTime_coe]
      exact count_between_current_and_next z hz.2 n hnu (hru.trans_lt hrnext)
    have hcountV : (realizedJumpClock z.1).count ((sampleTime v).1 : ℝ) = n + 1 := by
      rw [sampleTime_coe]
      exact count_between_current_and_next z hz.2 n hnv (hrv.trans_lt hrnext)
    exact (rawVector_eq_displacement start z (sampleTime u) (n + 1) hcountU).trans
      (rawVector_eq_displacement start z (sampleTime v) (n + 1) hcountV).symm
  · have heq : arrivalTime z.1 n = (s : ℝ) := le_antisymm hns (le_of_not_gt hlt)
    refine ⟨none, by simpa [sampleReal] using hns, ?_, ?_⟩
    · intro u v hnu hru hnv hrv
      have hu : sampleReal u = arrivalTime z.1 n :=
        le_antisymm (hru.trans_eq (by simpa [sampleReal] using heq.symm)) hnu
      have hv : sampleReal v = arrivalTime z.1 n :=
        le_antisymm (hrv.trans_eq (by simpa [sampleReal] using heq.symm)) hnv
      have hcountU : (realizedJumpClock z.1).count ((sampleTime u).1 : ℝ) = n + 1 := by
        rw [sampleTime_coe, hu]
        exact count_arrivalTime z hz.2 n
      have hcountV : (realizedJumpClock z.1).count ((sampleTime v).1 : ℝ) = n + 1 := by
        rw [sampleTime_coe, hv]
        exact count_arrivalTime z hz.2 n
      exact (rawVector_eq_displacement start z (sampleTime u) (n + 1) hcountU).trans
        (rawVector_eq_displacement start z (sampleTime v) (n + 1) hcountV).symm
    · have hcountNone : (realizedJumpClock z.1).count ((sampleTime (none : SamplePoint s)).1 : ℝ) = n + 1 := by
        rw [sampleTime_coe]
        change (realizedJumpClock z.1).count (s : ℝ) = n + 1
        rw [← heq]
        exact count_arrivalTime z hz.2 n
      exact rawVector_eq_displacement (s := s) start z
        (sampleTime (none : SamplePoint s)) (n + 1) hcountNone

private def spatialJumpIntVector (c : Choice) : Axis → ℤ :=
  fun i => if i = 0 then (spatialJump c).1 else (spatialJump c).2

private lemma spatialJumpIntVector_injective :
    Function.Injective spatialJumpIntVector := by
  intro c d h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases c <;> fin_cases d <;>
    first
    | ((norm_num [spatialJumpIntVector, spatialJump, InfiniteVolume.step] at h0); done)
    | ((norm_num [spatialJumpIntVector, spatialJump, InfiniteVolume.step] at h1); done)
    | rfl

private lemma spatialJump_vector_injective : Function.Injective
    (fun c => fun i => latticeCoordinate i (spatialJump c)) := by
  intro c d h
  apply spatialJumpIntVector_injective
  funext i
  have hi := congrFun h i
  fin_cases i <;>
    simpa [spatialJumpIntVector, latticeCoordinate] using hi

private lemma displacement_one_eq_spatialJump (start : Lattice) (C : ℕ → Choice) :
    (fun i => latticeCoordinate i (displacement start C 1)) =
      fun i => latticeCoordinate i (spatialJump (C 0)) := by
  simp [displacement_succ, displacement_zero]

private lemma displacement_succ_sub (start : Lattice) (C : ℕ → Choice) (n : ℕ) :
    (fun i => latticeCoordinate i (displacement start C (n + 1)) -
      latticeCoordinate i (displacement start C n)) =
      fun i => latticeCoordinate i (spatialJump (C n)) := by
  rw [displacement_succ]
  funext i
  fin_cases i <;> simp [latticeCoordinate]

private lemma initialWitness_iff_actual {s : ℝ≥0} (start : Lattice)
    {z : QuenchedSpace} {k : ℕ} (hz : z ∈ goodRealTimeStratum s k) (hk : 0 < k)
    (c : Choice) :
    initialJumpWitness start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start s z) (arrivalTime z.1 0) c ↔ c = z.2 0 := by
  constructor
  · rintro ⟨t, ht, hconst, hvalue⟩
    have hraw := rawVector_eq_current_of_samplesConstant start hz.2
      (arrivalTime_le_of_mem_goodStratum hz hk) t ht hconst
    rw [hraw, displacement_one_eq_spatialJump] at hvalue
    exact spatialJump_vector_injective hvalue.symm
  · rintro rfl
    obtain ⟨t, ht, hconst, hraw⟩ := exists_rightSample start hz hk
    exact ⟨t, ht, hconst, hraw.trans (displacement_one_eq_spatialJump start z.2)⟩

private lemma successorWitness_iff_actual {s : ℝ≥0} (start : Lattice)
    {z : QuenchedSpace} {k n : ℕ} (hz : z ∈ goodRealTimeStratum s k)
    (hn : n + 1 < k) (c : Choice) :
    successorJumpWitness start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start s z) (arrivalTime z.1 n)
      (arrivalTime z.1 (n + 1)) c ↔ c = z.2 (n + 1) := by
  have hprev : arrivalTime z.1 n < arrivalTime z.1 (n + 1) :=
    arrivalTime_lt_next z.1 hz.2 n
  constructor
  · rintro ⟨u, hlu, huc, t, ht, hconst, hvalue⟩
    have hrawT := rawVector_eq_current_of_samplesConstant start hz.2
      (arrivalTime_le_of_mem_goodStratum hz hn) t ht hconst
    have hcountU : (realizedJumpClock z.1).count (u.1 : ℝ) = n + 1 :=
      count_between_previous_and_current z hz.2 (n + 1) hlu.le huc
    rw [hrawT, rawVector_eq_displacement start z (rationalTime u) (n + 1) hcountU,
      displacement_succ_sub] at hvalue
    exact spatialJump_vector_injective hvalue.symm
  · rintro rfl
    obtain ⟨t, ht, hconst, hrawT⟩ := exists_rightSample start hz hn
    obtain ⟨u, hnu, huc⟩ := exists_rat_btwn hprev
    have hu0 : 0 ≤ (u : ℝ) := (arrivalTime_nonneg z.1 hz.2 n).trans hnu.le
    have hus : (u : ℝ) ≤ (s : ℝ) := huc.le.trans (arrivalTime_le_of_mem_goodStratum hz hn)
    let U : BoundedRational s := ⟨u, hu0, hus⟩
    have hcountU : (realizedJumpClock z.1).count (U.1 : ℝ) = n + 1 :=
      count_between_previous_and_current z hz.2 (n + 1) hnu.le huc
    refine ⟨U, hnu, huc, t, ht, hconst, ?_⟩
    rw [hrawT, rawVector_eq_displacement start z (rationalTime U) (n + 1) hcountU,
      displacement_succ_sub]

private lemma choiceOfWitness_eq_of_iff (w : Choice → Prop) (c : Choice)
    (hw : ∀ d, w d ↔ d = c) : choiceOfWitness w = c := by
  rcases c with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp [choiceOfWitness, hw]

/-- Every strict-prefix directed choice is recovered exactly. -/
theorem jointChoiceObservation_eq_choice {s : ℝ≥0} (start : Lattice)
    {z : QuenchedSpace} {k n : ℕ} (hz : z ∈ goodRealTimeStratum s k)
    (hn : n < k) :
    jointChoiceObservation start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start s z) n = z.2 n := by
  cases n with
  | zero =>
      simp only [jointChoiceObservation]
      rw [jointArrivalObservation_eq_arrivalTime start hz hn]
      exact choiceOfWitness_eq_of_iff _ _ (initialWitness_iff_actual start hz hn)
  | succ n =>
      have hn' : n < k := Nat.lt_trans (Nat.lt_succ_self n) hn
      simp only [jointChoiceObservation]
      rw [jointArrivalObservation_eq_arrivalTime start hz hn,
        jointArrivalObservation_eq_arrivalTime start hz hn']
      exact choiceOfWitness_eq_of_iff _ _ (successorWitness_iff_actual start hz hn)

/-- Complete arbitrary strict-prefix observation from the joint corrected path. -/
def jointPastObservation {s : ℝ≥0} (start : Lattice)
    (p : JointCorrectedPath s) (a : ℕ) : RealTimePastData a :=
  (fun j => jointGapObservation start p j.1,
    fun j => jointChoiceObservation start p j.1)

@[fun_prop]
theorem measurable_jointPastObservation {s : ℝ≥0} (start : Lattice) (a : ℕ) :
    Measurable (fun p : JointCorrectedPath s => jointPastObservation start p a) := by
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ (fun j => measurable_jointGapObservation start j.1)
  · exact measurable_pi_lambda _ (fun j => measurable_jointChoiceObservation start j.1)

/-- Exact strict `a+1`-arrival reconstruction on its genuine good count stratum. -/
theorem jointPastObservation_eq_realTimePast {s : ℝ≥0} (start : Lattice)
    {z : QuenchedSpace} {a : ℕ} (hz : z ∈ goodRealTimeStratum s (a + 1)) :
    jointPastObservation start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start s z) a = realTimePast a z := by
  apply Prod.ext
  · funext j
    have hj : j.1 < a + 1 := Finset.mem_range.mp j.2
    simpa [jointPastObservation, realTimePast, SquareIce.PoissonRestart.gapPrefix,
      DeterministicTime.quenchedGap] using jointGapObservation_eq_gap start hz hj
  · funext j
    have hj : j.1 < a + 1 := (Finset.mem_Iic.mp j.2).trans_lt (Nat.lt_succ_self a)
    simpa [jointPastObservation, realTimePast] using jointChoiceObservation_eq_choice start hz hj

/-- Restricted quenched strict-prefix laws are preserved for every prefix length. -/
theorem map_jointPastObservation_restrict_good {s : ℝ≥0} (start : Lattice) (a : ℕ) :
    Measure.map (fun z => jointPastObservation start
        (jointCorrectedPastPath diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start s z) a)
      ((independentQuenchedLaw exitVisibilityDiagonalEnvironment start).restrict
        (goodRealTimeStratum s (a + 1))) =
    Measure.map (realTimePast a)
      ((independentQuenchedLaw exitVisibilityDiagonalEnvironment start).restrict
        (goodRealTimeStratum s (a + 1))) := by
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (measurableSet_goodRealTimeStratum s (a + 1))] with z hz
  exact jointPastObservation_eq_realTimePast start hz

end

end SquareIce.FullPlaneWalk.CorrectedNaturalJointPrefixVisibility
