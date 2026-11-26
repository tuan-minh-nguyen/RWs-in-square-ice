import SquareIce.Probability.CorrectedNaturalNullVisibilityObstruction
import SquareIce.Probability.JointCorrectedNaturalMartingale

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Joint visibility of the first strict clock/choice prefix

The two diagonal-arrow corrected coordinates are raw displacement minus the
deterministic drift `(1,-1)`. Adding that drift back is a measurable fold of
the joint path. On the good one-arrival stratum at time one, the first gap is
a countable rational supremum and the first choice is the terminal unit step.

The formulas are global, but correctness is asserted only on that stratum.
This is not higher-prefix reconstruction, global stratum visibility, null
completion, or reconstruction for a general nonzero corrector.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalJointInitialVisibility

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLoss
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLossClient
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalNullVisibilityObstruction

/-- Joint corrected paths on the unit time interval. -/
abbrev JointUnitCorrectedPath := Axis → Set.Iic (1 : ℝ≥0) → ℂ

/-- Add the deterministic diagonal drift back to a joint corrected path. -/
def diagonalJointRawPath (_start : Lattice) (p : JointUnitCorrectedPath) :
    JointUnitCorrectedPath :=
  fun i t => p i t + (t.1.1 : ℂ) * exitVisibilityDiagonalDrift i

private abbrev UnitRational := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}

private def unitRationalTime (q : UnitRational) : Set.Iic (1 : ℝ≥0) :=
  ⟨⟨(q.1 : ℝ), q.2.1⟩, Set.mem_Iic.mpr (by
    change (q.1 : ℝ) ≤ 1
    exact q.2.2)⟩

private def rawVector (start : Lattice) (p : JointUnitCorrectedPath)
    (t : Set.Iic (1 : ℝ≥0)) : Axis → ℂ :=
  fun i => diagonalJointRawPath start p i t

/-- A rational contributes exactly when it precedes the first arrival on a
one-arrival path. Countability makes this supremum measurable. -/
private def jointInitialGapExtended (start : Lattice) (p : JointUnitCorrectedPath) :
    ℝ≥0∞ :=
  ⨆ q : UnitRational,
    if rawVector start p (unitRationalTime q) = 0 then
      ENNReal.ofReal (q.1 : ℝ) else 0

/-- Measurable first-gap observable on the joint corrected path. -/
def jointInitialGapObservation (start : Lattice) (p : JointUnitCorrectedPath) : ℝ :=
  (jointInitialGapExtended start p).toReal

private def terminalTime : Set.Iic (1 : ℝ≥0) := ⟨1, Set.mem_Iic.mpr le_rfl⟩

/-- Totalized inverse of `spatialJump`. -/
private def choiceOfRawVector (v : Axis → ℂ) : Choice :=
  if v 0 = 1 then (0, true) else
    if v 0 = -1 then (0, false) else
      if v 1 = 1 then (1, true) else (1, false)

/-- The first directed choice, read from the terminal raw displacement. -/
def jointInitialChoiceObservation (start : Lattice) (p : JointUnitCorrectedPath) : Choice :=
  choiceOfRawVector (rawVector start p terminalTime)

/-- The complete strict past before the first completed jump. -/
def jointInitialPastObservation (start : Lattice) (p : JointUnitCorrectedPath) :
    RealTimePastData 0 :=
  (fun _ => jointInitialGapObservation start p,
    fun _ => jointInitialChoiceObservation start p)

lemma measurable_diagonalJointRawPath (start : Lattice) :
    Measurable (diagonalJointRawPath start) := by
  unfold diagonalJointRawPath
  fun_prop

private lemma measurable_rawVector (start : Lattice) (t : Set.Iic (1 : ℝ≥0)) :
    Measurable (fun p => rawVector start p t) := by
  unfold rawVector diagonalJointRawPath
  fun_prop

/-- Fresh measurability proof for the countable-rational gap observable. -/
theorem measurable_jointInitialGapObservation (start : Lattice) :
    Measurable (jointInitialGapObservation start) := by
  apply ENNReal.measurable_toReal.comp
  unfold jointInitialGapExtended
  apply Measurable.iSup
  intro q
  apply Measurable.ite (measurableSet_eq_fun
    (measurable_rawVector start (unitRationalTime q)) measurable_const)
  · exact measurable_const
  · exact measurable_const

private lemma measurable_choiceOfRawVector : Measurable choiceOfRawVector := by
  unfold choiceOfRawVector
  apply Measurable.ite (p := fun v : Axis → ℂ => v 0 = 1)
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
  · exact measurable_const
  · apply Measurable.ite (p := fun v : Axis → ℂ => v 0 = -1)
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
    · exact measurable_const
    · apply Measurable.ite (p := fun v : Axis → ℂ => v 1 = 1)
        (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)
      · exact measurable_const
      · exact measurable_const

/-- The terminal choice observable is measurable on the same path space. -/
theorem measurable_jointInitialChoiceObservation (start : Lattice) :
    Measurable (jointInitialChoiceObservation start) := by
  exact measurable_choiceOfRawVector.comp (measurable_rawVector start terminalTime)

/-- The complete first strict-prefix factor is measurable. -/
theorem measurable_jointInitialPastObservation (start : Lattice) :
    Measurable (jointInitialPastObservation start) := by
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ (fun _ => measurable_jointInitialGapObservation start)
  · exact measurable_pi_lambda _ (fun _ => measurable_jointInitialChoiceObservation start)

private lemma rawPath_apply (start : Lattice) (z : QuenchedSpace)
    (i : Axis) (t : Set.Iic (1 : ℝ≥0)) :
    diagonalJointRawPath start
      (jointCorrectedPastPath diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start 1 z) i t =
    latticeCoordinate i (displacement start z.2
      ((realizedJumpClock z.1).count (t.1 : ℝ))) := by
  unfold diagonalJointRawPath jointCorrectedPastPath
  rw [continuousCorrectedProcess_diagonalArrowObservable]
  simp

private lemma second_jump_after_one {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum 1 1) :
    (1 : ℝ) < (goodJumpClock z.1 hz.2).jumpTime 1 := by
  have hc : (goodJumpClock z.1 hz.2).count (1 : ℝ) = 1 :=
    goodJumpClock_count_eq_of_quenchedStraddle z hz.2 hz.1
  exact ((goodJumpClock z.1 hz.2).count_eq_succ_iff (1 : ℝ) 0).mp hc |>.2

private lemma count_eq_zero_of_lt_firstGap (_start : Lattice) {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum 1 1) {t : Set.Iic (1 : ℝ≥0)}
    (ht : (t.1 : ℝ) < z.1 0) :
    (realizedJumpClock z.1).count (t.1 : ℝ) = 0 := by
  rw [realizedJumpClock_of_good z.1 hz.2]
  apply ((goodJumpClock z.1 hz.2).count_eq_zero_iff (t.1 : ℝ)).mpr
  simpa [goodJumpClock_jumpTime] using ht

private lemma count_eq_one_of_firstGap_le (_start : Lattice) {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum 1 1) {t : Set.Iic (1 : ℝ≥0)}
    (ht : z.1 0 ≤ (t.1 : ℝ)) :
    (realizedJumpClock z.1).count (t.1 : ℝ) = 1 := by
  rw [realizedJumpClock_of_good z.1 hz.2]
  apply ((goodJumpClock z.1 hz.2).count_eq_succ_iff (t.1 : ℝ) 0).mpr
  constructor
  · simpa [goodJumpClock_jumpTime] using ht
  · exact lt_of_le_of_lt t.2 (second_jump_after_one hz)

private lemma rawVector_eq_zero_of_lt_firstGap (start : Lattice) {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum 1 1) {t : Set.Iic (1 : ℝ≥0)}
    (ht : (t.1 : ℝ) < z.1 0) :
    rawVector start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start 1 z) t = 0 := by
  funext i
  exact (rawPath_apply start z i t).trans (by
    rw [count_eq_zero_of_lt_firstGap start hz ht]
    simp [displacement_zero])

private lemma rawVector_eq_spatialJump_of_firstGap_le (start : Lattice) {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum 1 1) {t : Set.Iic (1 : ℝ≥0)}
    (ht : z.1 0 ≤ (t.1 : ℝ)) (i : Axis) :
    rawVector start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start 1 z) t i =
      latticeCoordinate i (spatialJump (z.2 0)) := by
  change diagonalJointRawPath start (jointCorrectedPastPath diagonalArrowObservable
    exitVisibilityDiagonalEnvironment start 1 z) i t = _
  rw [rawPath_apply, count_eq_one_of_firstGap_le start hz ht]
  simp [displacement_succ, displacement_zero]

private lemma rawVector_ne_zero_of_firstGap_le (start : Lattice) {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum 1 1) {t : Set.Iic (1 : ℝ≥0)}
    (ht : z.1 0 ≤ (t.1 : ℝ)) :
    rawVector start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start 1 z) t ≠ 0 := by
  intro hzero
  have hi := congrFun hzero (z.2 0).1
  rw [rawVector_eq_spatialJump_of_firstGap_le start hz ht] at hi
  have hzeroJump : latticeCoordinate (z.2 0).1 (spatialJump (z.2 0)) ≠ 0 := by
    rcases hC : z.2 0 with ⟨i, b⟩
    fin_cases i <;> cases b <;>
      norm_num [spatialJump, latticeCoordinate, InfiniteVolume.step]
  exact hzeroJump hi

/-- The rational-supremum map is exactly the first clock gap on the good
one-arrival stratum. -/
theorem jointInitialGapObservation_eq_firstGap (start : Lattice) {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum 1 1) :
    jointInitialGapObservation start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start 1 z) = z.1 0 := by
  let p := jointCorrectedPastPath diagonalArrowObservable
    exitVisibilityDiagonalEnvironment start 1 z
  have hg0 : 0 ≤ z.1 0 := (hz.2.positive 0).le
  have hg1 : z.1 0 ≤ 1 := by
    have hc := (goodJumpClock_count_eq_of_quenchedStraddle z hz.2 hz.1)
    have hle := ((goodJumpClock z.1 hz.2).count_eq_succ_iff (1 : ℝ) 0).mp hc |>.1
    simpa [goodJumpClock_jumpTime] using hle
  have hext : jointInitialGapExtended start p = ENNReal.ofReal (z.1 0) := by
    apply le_antisymm
    · apply iSup_le
      intro q
      by_cases hzero : rawVector start p (unitRationalTime q) = 0
      · rw [if_pos hzero]
        apply ENNReal.ofReal_le_ofReal
        by_contra hnot
        have hgt : z.1 0 < (q.1 : ℝ) := lt_of_not_ge hnot
        exact (rawVector_ne_zero_of_firstGap_le
          (t := unitRationalTime q) start hz hgt.le) hzero
      · rw [if_neg hzero]
        exact bot_le
    · apply le_of_forall_lt
      intro a ha
      obtain ⟨q, hq, haq, hqg⟩ := ENNReal.lt_iff_exists_rat_btwn.mp ha
      have hq0 : 0 ≤ (q : ℝ) := by exact_mod_cast hq
      have haq' : a < ENNReal.ofReal (q : ℝ) := by
        simpa only [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hq0] using haq
      have hqg' : ENNReal.ofReal (q : ℝ) < ENNReal.ofReal (z.1 0) := by
        simpa only [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hq0] using hqg
      have hqreal : (q : ℝ) < z.1 0 :=
        (ENNReal.ofReal_lt_ofReal_iff (hz.2.positive 0)).mp hqg'
      have hq1 : (q : ℝ) ≤ 1 := hqreal.le.trans hg1
      let qr : UnitRational := ⟨q, hq0, hq1⟩
      have hzero : rawVector start p (unitRationalTime qr) = 0 := by
        apply rawVector_eq_zero_of_lt_firstGap start hz
        exact hqreal
      have hscore : ENNReal.ofReal (q : ℝ) ≤ jointInitialGapExtended start p := by
        have h := le_iSup (fun r : UnitRational =>
          if rawVector start p (unitRationalTime r) = 0 then
            ENNReal.ofReal (r.1 : ℝ) else 0) qr
        rw [if_pos hzero] at h
        exact h
      exact haq'.trans_le hscore
  change (jointInitialGapExtended start p).toReal = z.1 0
  rw [hext, ENNReal.toReal_ofReal hg0]

/-- The terminal raw unit step recovers the actual first directed choice. -/
theorem jointInitialChoiceObservation_eq_firstChoice (start : Lattice) {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum 1 1) :
    jointInitialChoiceObservation start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start 1 z) = z.2 0 := by
  unfold jointInitialChoiceObservation choiceOfRawVector
  have ht0 : z.1 0 ≤ (terminalTime.1 : ℝ) := by
    have hc := (goodJumpClock_count_eq_of_quenchedStraddle z hz.2 hz.1)
    have hle := ((goodJumpClock z.1 hz.2).count_eq_succ_iff (1 : ℝ) 0).mp hc |>.1
    simpa [goodJumpClock_jumpTime, terminalTime] using hle
  have hraw (i : Axis) :
      rawVector start (jointCorrectedPastPath diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start 1 z) terminalTime i =
        latticeCoordinate i (spatialJump (z.2 0)) :=
    rawVector_eq_spatialJump_of_firstGap_le start hz ht0 i
  simp_rw [hraw]
  rcases z.2 0 with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    norm_num [spatialJump, latticeCoordinate, InfiniteVolume.step]

/-- Exact recovery of `realTimePast 0` on the good one-arrival stratum. -/
theorem jointInitialPastObservation_eq_realTimePast (start : Lattice) {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum 1 1) :
    jointInitialPastObservation start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start 1 z) = realTimePast 0 z := by
  apply Prod.ext
  · funext j
    have hjlt : j.1 < 1 := Finset.mem_range.mp j.2
    have hj : j.1 = 0 := by omega
    have hj' : j = ⟨0, by simp⟩ := Subtype.ext hj
    subst j
    simpa [jointInitialPastObservation, realTimePast, SquareIce.PoissonRestart.gapPrefix,
      DeterministicTime.quenchedGap] using jointInitialGapObservation_eq_firstGap start hz
  · funext j
    have hjle : j.1 ≤ 0 := Finset.mem_Iic.mp j.2
    have hj : j.1 = 0 := by omega
    have hj' : j = ⟨0, by simp⟩ := Subtype.ext hj
    subst j
    simpa [jointInitialPastObservation, realTimePast] using
      jointInitialChoiceObservation_eq_firstChoice start hz

/-- The factor preserves the actual restricted quenched strict-prefix law. -/
theorem map_jointInitialPastObservation_restrict_good_one (start : Lattice) :
    Measure.map (fun z => jointInitialPastObservation start
        (jointCorrectedPastPath diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start 1 z))
      ((independentQuenchedLaw exitVisibilityDiagonalEnvironment start).restrict
        (goodRealTimeStratum 1 1)) =
    Measure.map (realTimePast 0)
      ((independentQuenchedLaw exitVisibilityDiagonalEnvironment start).restrict
        (goodRealTimeStratum 1 1)) := by
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (measurableSet_goodRealTimeStratum 1 1)] with z hz
  exact jointInitialPastObservation_eq_realTimePast start hz

/-- On the positive-mass one-axis obstruction cylinder, the first gap is
exactly visible from both corrected axes. -/
theorem jointInitialGapObservation_of_mem_lostFirstGapCylinder
    (start : Lattice) {l u : ℝ} (hu : u ≤ 1) {z : QuenchedSpace}
    (hz : z ∈ lostFirstGapCylinder l u) (hgood : GoodRateTwoGaps z.1) :
    jointInitialGapObservation start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start 1 z) = z.1 0 :=
  jointInitialGapObservation_eq_firstGap start
    (mem_goodRealTimeStratum_one_of_mem_lostFirstGapCylinder hu hz hgood)

/-- The joint terminal displacement also recovers the south choice there. -/
theorem jointInitialChoiceObservation_of_mem_lostFirstGapCylinder
    (start : Lattice) {l u : ℝ} (hu : u ≤ 1) {z : QuenchedSpace}
    (hz : z ∈ lostFirstGapCylinder l u) (hgood : GoodRateTwoGaps z.1) :
    jointInitialChoiceObservation start (jointCorrectedPastPath diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start 1 z) = verticalChoices false 0 := by
  rw [jointInitialChoiceObservation_eq_firstChoice start
    (mem_goodRealTimeStratum_one_of_mem_lostFirstGapCylinder hu hz hgood)]
  exact hz.2.2

end

end SquareIce.FullPlaneWalk.CorrectedNaturalJointInitialVisibility
