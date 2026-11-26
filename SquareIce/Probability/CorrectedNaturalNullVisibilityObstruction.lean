/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

The positive-mass lost-prefix cylinder and the almost-everywhere obstruction
are new native work.
-/
import SquareIce.Probability.CorrectedNaturalPrefixLossClient

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Null completion cannot repair the lost one-axis strict prefix

The original lost-prefix client exhibits two individual paths with the same
corrected past and different strict clock prefixes.  This module strengthens
that obstruction to measurable almost-everywhere reconstruction.  On the
nonconstant diagonal-arrow observable, an explicit positive-mass cylinder has
one fixed corrected past but continuously varying first gap.  Consequently no
single path-dependent reconstructed prefix can be correct almost everywhere
on that cylinder.

The cylinder uses the actual independent rate-two clock and diagonal outgoing
kernel.  Its mass is computed as a product; no auxiliary probability model or
global Markov assumption is introduced.  The conclusion is only an
obstruction for this native one-axis observable.  It is not a theorem about
the full two-axis path, a general non-reconstruction theorem, or a QIP claim.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalNullVisibilityObstruction

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLoss
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLossClient

/-- The almost-everywhere form of the literal strict-prefix reconstruction
interface.  Only the pointwise equality on a good positive-count stratum is
relaxed; the path-dependent map and both measurability requirements remain. -/
structure CorrectedNaturalAEPrefixReconstruction
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) where
  stratum_measurable (k : ℕ) :
    MeasurableSet[correctedNaturalFiltration i F ω start s]
      (goodRealTimeStratum s k)
  reconstruct (a : ℕ) : (Set.Iic s → ℂ) → RealTimePastData a
  measurable_reconstruct (a : ℕ) : Measurable (reconstruct a)
  reconstruct_eq_realTimePast {a : ℕ} :
    ∀ᵐ z ∂independentQuenchedLaw ω start,
      z ∈ goodRealTimeStratum s (a + 1) →
        reconstruct a (correctedPastPath i F ω start s z) = realTimePast a z

/-- A one-arrival clock/choice cylinder on which the first gap varies and the
first move is vertical south.  Requiring the second gap to exceed one is a
simple explicit sufficient condition for the second arrival to be after one. -/
def lostFirstGapCylinder (l u : ℝ) : Set QuenchedSpace :=
  {z | z.1 0 ∈ Set.Ioc l u ∧ 1 < z.1 1 ∧
    z.2 0 = verticalChoices false 0}

lemma measurableSet_lostFirstGapCylinder (l u : ℝ) :
    MeasurableSet (lostFirstGapCylinder l u) := by
  unfold lostFirstGapCylinder
  measurability

/-- Every point of the cylinder with a good clock belongs to the literal
one-arrival good stratum at time one. -/
lemma mem_goodRealTimeStratum_one_of_mem_lostFirstGapCylinder
    {l u : ℝ} (hu : u ≤ 1) {z : QuenchedSpace}
    (hz : z ∈ lostFirstGapCylinder l u) (hgood : GoodRateTwoGaps z.1) :
    z ∈ goodRealTimeStratum 1 1 := by
  refine ⟨?_, hgood⟩
  have h0 : z.1 0 ≤ 1 := hz.1.2.trans hu
  have h1 : 1 < z.1 1 := hz.2.1
  have h0pos : 0 < z.1 0 := hgood.positive 0
  have h12 : 1 < z.1 0 + z.1 1 := by linarith
  simpa [DeterministicTime.quenchedStraddle, SquareIce.PoissonRestart.straddleEvent,
    SquareIce.PoissonRestart.arrival, DeterministicTime.quenchedGap,
    Finset.sum_range_succ] using And.intro h0 h12

private lemma hasLaw_firstChoice (ω : Environment) (start : Lattice) :
    HasLaw (fun z : QuenchedSpace => z.2 0) (choicePMF ω start).toMeasure
      (independentQuenchedLaw ω start) := by
  have hbase : HasLaw (fun C : ℕ → Choice => C 0) (choicePMF ω start).toMeasure
      (skeletonLaw ω start) :=
    ⟨(measurable_pi_apply 0).aemeasurable, skeletonLaw_map_zero ω start⟩
  exact hbase.fun_comp (hasLaw_independentQuenched_skeleton ω start)

private lemma hasLaw_firstTwoGaps (ω : Environment) (start : Lattice) :
    HasLaw (fun z : QuenchedSpace => (z.1 0, z.1 1))
      ((expMeasure (2 : ℝ)).prod (expMeasure (2 : ℝ)))
      (independentQuenchedLaw ω start) := by
  exact ((iIndepFun_quenchedGap ω start).indepFun (by decide : (0 : ℕ) ≠ 1)).hasLaw_prod
    (hasLaw_quenchedGap ω start 0) (hasLaw_quenchedGap ω start 1)

private lemma hasLaw_firstTwoGaps_firstChoice (ω : Environment) (start : Lattice) :
    HasLaw (fun z : QuenchedSpace => ((z.1 0, z.1 1), z.2 0))
      (((expMeasure (2 : ℝ)).prod (expMeasure (2 : ℝ))).prod
        (choicePMF ω start).toMeasure) (independentQuenchedLaw ω start) := by
  have hmClock : Measurable (fun g : RateTwoClockSpace => (g 0, g 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hmChoice : Measurable (fun C : ℕ → Choice => C 0) := measurable_pi_apply 0
  have hi := (indepFun_independentQuenched ω start).comp hmClock hmChoice
  exact hi.hasLaw_prod (hasLaw_firstTwoGaps ω start) (hasLaw_firstChoice ω start)

private lemma expMeasure_Ioc_of_nonneg {r l u : ℝ}
    (hr : 0 < r) (hl : 0 ≤ l) (hu : 0 ≤ u) :
    expMeasure r (Set.Ioc l u) =
      ENNReal.ofReal (Real.exp (-(r * l)) - Real.exp (-(r * u))) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [← ProbabilityTheory.measure_cdf (μ := expMeasure r),
    StieltjesFunction.measure_Ioc, ProbabilityTheory.cdf_expMeasure_eq hr,
    ProbabilityTheory.cdf_expMeasure_eq hr, if_pos hl, if_pos hu]
  congr 1
  ring

/-- Exact quenched mass of the lost-prefix cylinder.  All three factors are
native: two rate-two exponential coordinates and the first diagonal outgoing
choice. -/
theorem measure_lostFirstGapCylinder_diagonal
    (start : Lattice) {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) :
    independentQuenchedLaw exitVisibilityDiagonalEnvironment start
        (lostFirstGapCylinder (l := l) (u := u)) =
      ENNReal.ofReal (Real.exp (-(2 * l)) - Real.exp (-(2 * u))) *
        ENNReal.ofReal (Real.exp (-2)) * (1 / 2 : ℝ≥0∞) := by
  let P := independentQuenchedLaw exitVisibilityDiagonalEnvironment start
  have hset : MeasurableSet {q : (ℝ × ℝ) × Choice |
      q.1.1 ∈ Set.Ioc l u ∧ q.1.2 ∈ Set.Ioi 1 ∧
        q.2 = verticalChoices false 0} := by
    measurability
  have h := (hasLaw_firstTwoGaps_firstChoice
    exitVisibilityDiagonalEnvironment start).measure_eq hset
  change P (lostFirstGapCylinder l u) = _ at *
  rw [h]
  have hsetEq : {q : (ℝ × ℝ) × Choice |
      q.1.1 ∈ Set.Ioc l u ∧ q.1.2 ∈ Set.Ioi 1 ∧
        q.2 = verticalChoices false 0} =
      (Set.Ioc l u ×ˢ Set.Ioi 1) ×ˢ {verticalChoices false 0} := by
    ext q
    simp [and_assoc]
  rw [hsetEq]
  rw [Measure.prod_prod, Measure.prod_prod,
    PoissonRestart.expMeasure_Ioi (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 1),
    expMeasure_Ioc_of_nonneg (by norm_num : (0 : ℝ) < 2) hl hu,
    PMF.toMeasure_apply_singleton (choicePMF exitVisibilityDiagonalEnvironment start)
      (verticalChoices false 0) (measurableSet_singleton _),
    diagonal_verticalSouth_choicePMF]
  norm_num

/-- The concrete cylinder has nonzero quenched mass whenever its first-gap
interval is nonempty and nonnegative. -/
theorem measure_lostFirstGapCylinder_diagonal_ne_zero
    (start : Lattice) {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) :
    independentQuenchedLaw exitVisibilityDiagonalEnvironment start
        (lostFirstGapCylinder (l := l) (u := u)) ≠ 0 := by
  rw [measure_lostFirstGapCylinder_diagonal start hl (hl.trans hlu.le)]
  have hexp : 0 < Real.exp (-(2 * l)) - Real.exp (-(2 * u)) := by
    rw [sub_pos]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  exact mul_ne_zero (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hexp)
    (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))) (by norm_num)

/-- On the nonconstant diagonal-arrow client, every good-clock point in the
cylinder has the same nonconstant axis-zero corrected past `t ↦ -t`. -/
theorem correctedPastPath_of_mem_lostFirstGapCylinder
    (start : Lattice) {l u : ℝ} (hu : u ≤ 1) {z : QuenchedSpace}
    (hz : z ∈ lostFirstGapCylinder l u) (hgood : GoodRateTwoGaps z.1) :
    correctedPastPath 0 diagonalArrowObservable exitVisibilityDiagonalEnvironment start 1 z =
      fun t => -(t.1 : ℂ) := by
  have hstratum := mem_goodRealTimeStratum_one_of_mem_lostFirstGapCylinder hu hz hgood
  have hg : GoodRateTwoGaps z.1 := hgood
  funext t
  change continuousCorrectedProcess (realizedJumpClock z.1) 0 diagonalArrowObservable
    exitVisibilityDiagonalEnvironment start z.2 (t.1 : ℝ) = _
  rw [continuousCorrectedProcess_diagonalArrowObservable]
  rw [realizedJumpClock_of_good z.1 hg]
  have hs : (goodJumpClock z.1 hg).count (1 : ℝ) = 1 :=
    DeterministicTime.goodJumpClock_count_eq_of_quenchedStraddle z hg hstratum.1
  have ht : (goodJumpClock z.1 hg).count (t.1 : ℝ) ≤ 1 := by
    rw [← hs]
    exact (goodJumpClock z.1 hg).monotone_count t.2
  have hn : (goodJumpClock z.1 hg).count (t.1 : ℝ) = 0 ∨
      (goodJumpClock z.1 hg).count (t.1 : ℝ) = 1 := by omega
  rcases hn with hn | hn <;> rw [hn] <;>
    norm_num [displacement_succ, displacement_zero, spatialJump, latticeCoordinate,
      exitVisibilityDiagonalDrift, InfiniteVolume.step, hz.2.2, verticalChoices]

private lemma ae_firstGap_ne (start : Lattice) (q : ℝ) :
    ∀ᵐ z ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start, z.1 0 ≠ q := by
  let _ : NullSingletonClass (expMeasure (2 : ℝ)) := by
    unfold expMeasure gammaMeasure
    infer_instance
  have hzero : independentQuenchedLaw exitVisibilityDiagonalEnvironment start
      {z | z.1 0 = q} = 0 := by
    have h := (hasLaw_quenchedGap exitVisibilityDiagonalEnvironment start 0).measure_eq
      (p := fun x => x = q) (by simp)
    have heq : independentQuenchedLaw exitVisibilityDiagonalEnvironment start
        {z | z.1 0 = q} = expMeasure (2 : ℝ) {q} := by
      exact h
    rw [heq]
    exact measure_singleton q
  apply mem_ae_iff.mpr
  change independentQuenchedLaw exitVisibilityDiagonalEnvironment start
    {z | ¬ z.1 0 ≠ q} = 0
  simpa only [not_ne_iff] using hzero

/-- **Positive-mass obstruction to null-visible reconstruction.**  Even with
all original measurability fields retained, no path-dependent map reconstructs
the strict prefix almost everywhere on the good strata.  The bad set cannot be
removed as a null set: every such removal leaves two cylinder points with the
same corrected past and distinct first gaps. -/
theorem no_aePrefixReconstruction_diagonalArrow_lostFirstGap (start : Lattice) :
    CorrectedNaturalAEPrefixReconstruction 0 diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start 1 → False := by
  intro R
  let P := independentQuenchedLaw exitVisibilityDiagonalEnvironment start
  let E := lostFirstGapCylinder (2 / 3 : ℝ) (3 / 4 : ℝ)
  have hE : P E ≠ 0 := measure_lostFirstGapCylinder_diagonal_ne_zero start
    (by norm_num) (by norm_num)
  have hgood : ∀ᵐ z ∂P, GoodRateTwoGaps z.1 :=
    ae_goodRateTwoGaps_quenched exitVisibilityDiagonalEnvironment start
  have hEq : ∀ᵐ z ∂P, z ∈ E →
      R.reconstruct 0 (correctedPastPath 0 diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start 1 z) = realTimePast 0 z := by
    filter_upwards [R.reconstruct_eq_realTimePast (a := 0), hgood] with z hR hg
    intro hzE
    exact hR (mem_goodRealTimeStratum_one_of_mem_lostFirstGapCylinder
      (by norm_num) hzE hg)
  have hEqRestrict : ∀ᵐ z ∂P.restrict E,
      R.reconstruct 0 (correctedPastPath 0 diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start 1 z) = realTimePast 0 z := by
    filter_upwards [ae_restrict_of_ae hEq, ae_restrict_mem (measurableSet_lostFirstGapCylinder _ _)]
      with z h hzE
    exact h hzE
  have hGoodRestrict : ∀ᵐ w ∂P.restrict E, GoodRateTwoGaps w.1 := ae_restrict_of_ae hgood
  have hGoodEqRestrict : ∀ᵐ w ∂P.restrict E, GoodRateTwoGaps w.1 ∧
      R.reconstruct 0 (correctedPastPath 0 diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start 1 w) = realTimePast 0 w :=
    hGoodRestrict.and hEqRestrict
  obtain ⟨z, hzE, hzgood, hz⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hE hGoodEqRestrict
  have hEqNeRestrict : ∀ᵐ w ∂P.restrict E,
      w.1 0 ≠ z.1 0 ∧
        R.reconstruct 0 (correctedPastPath 0 diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start 1 w) = realTimePast 0 w := by
    filter_upwards [ae_restrict_of_ae (ae_firstGap_ne start (z.1 0)), hEqRestrict] with w hw hR
    exact ⟨hw, hR⟩
  have hGoodEqNeRestrict : ∀ᵐ w ∂P.restrict E, GoodRateTwoGaps w.1 ∧
      (w.1 0 ≠ z.1 0 ∧
        R.reconstruct 0 (correctedPastPath 0 diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start 1 w) = realTimePast 0 w) :=
    hGoodRestrict.and hEqNeRestrict
  obtain ⟨w, hwE, hwgood, hwne, hw⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hE hGoodEqNeRestrict
  have hpath : correctedPastPath 0 diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start 1 z =
      correctedPastPath 0 diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start 1 w := by
    rw [correctedPastPath_of_mem_lostFirstGapCylinder start (by norm_num) hzE hzgood,
      correctedPastPath_of_mem_lostFirstGapCylinder start (by norm_num) hwE hwgood]
  have hpast : realTimePast 0 z = realTimePast 0 w :=
    hz.symm.trans ((congrArg (R.reconstruct 0) hpath).trans hw)
  have hgap := congrArg (fun p => p.1 ⟨0, by simp⟩) hpast
  apply hwne
  simpa [realTimePast, SquareIce.PoissonRestart.gapPrefix,
    DeterministicTime.quenchedGap] using hgap.symm

/-- In particular, the all-time almost-everywhere reconstruction premise
needed for an adapted occupation version is unavailable already at time one. -/
theorem no_allTime_aePrefixReconstruction_diagonalArrow (start : Lattice) :
    (∀ s : ℝ≥0, CorrectedNaturalAEPrefixReconstruction 0 diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start s) → False := by
  intro R
  exact no_aePrefixReconstruction_diagonalArrow_lostFirstGap start (R 1)

end

end SquareIce.FullPlaneWalk.CorrectedNaturalNullVisibilityObstruction
