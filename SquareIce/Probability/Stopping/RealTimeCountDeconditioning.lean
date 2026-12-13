import SquareIce.Probability.Stopping.RealTimePreStoppingBridge

set_option maxHeartbeats 400000

/-!
# Count-stratum deconditioning at a fixed real time

The real-time pre-stopping bridge computes the next raw completed-jump
increment separately on every positive-count straddle. This module gives a
single globally measurable realization of that increment and its explicit
age--drift correction. The canonical count is used on the good clock fibre;
the value assigned on its known null complement is an explicit totalization,
not an additional probabilistic premise.

No identification with the natural path filtration, two-real-time martingale,
`thm:main`, or `qip` is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.PoissonRestart
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk.CompletedArrival

abbrev QuenchedSpace := RateTwoClockSpace × (ℕ → Choice)

/-- Strictly positive, nonexploding clock gaps form a measurable set. -/
lemma measurableSet_goodRateTwoGaps :
    MeasurableSet {g : RateTwoClockSpace | GoodRateTwoGaps g} := by
  have hset : {g : RateTwoClockSpace | GoodRateTwoGaps g} =
      (⋂ n, {g | 0 < g n}) ∩
        ⋂ q : ℕ, ⋃ n, {g | (q : ℝ) < SquareIce.FullPlaneWalk.arrivalTime g n} := by
    ext g
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
    constructor
    · intro hg
      exact ⟨hg.positive, fun q => hg.unbounded q⟩
    · rintro ⟨hpos, hunbounded⟩
      refine ⟨hpos, fun t => ?_⟩
      obtain ⟨q, hqt⟩ := exists_nat_gt t
      obtain ⟨n, hn⟩ := hunbounded q
      exact ⟨n, hqt.trans hn⟩
  rw [hset]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun n =>
      measurableSet_lt measurable_const (measurable_pi_apply n)
  · exact MeasurableSet.iInter fun q => MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (by
        unfold SquareIce.FullPlaneWalk.arrivalTime
        fun_prop)

lemma measurableSet_goodClock :
    MeasurableSet {z : QuenchedSpace | GoodRateTwoGaps z.1} := by
  exact measurableSet_goodRateTwoGaps.preimage measurable_fst

/-- The canonical count, totalized by zero off the good clock fibre. -/
noncomputable def realTimeStratifiedCount (s : ℝ≥0) (z : QuenchedSpace) : ℕ := by
  classical
  exact if GoodRateTwoGaps z.1 then count canonicalGap s z.1 else 0

lemma measurable_realTimeStratifiedCount (s : ℝ≥0) :
    Measurable (realTimeStratifiedCount s) := by
  classical
  unfold realTimeStratifiedCount
  apply Measurable.ite measurableSet_goodClock
  · exact (SquareIce.FixedTimePoisson.IncrementDeconditioning.measurable_count
      measurable_canonicalGap s).comp measurable_fst
  · exact measurable_const

/-- The `k`-th straddle restricted to the genuinely good clock fibre. -/
def goodRealTimeStratum (s : ℝ≥0) (k : ℕ) : Set QuenchedSpace :=
  quenchedStraddle (s : ℝ) k ∩ {z | GoodRateTwoGaps z.1}

lemma measurableSet_goodRealTimeStratum (s : ℝ≥0) (k : ℕ) :
    MeasurableSet (goodRealTimeStratum s k) :=
  (measurableSet_quenchedStraddle (s : ℝ) k).inter measurableSet_goodClock

lemma realTimeStratifiedCount_eq_of_mem_goodStratum {s : ℝ≥0} {k : ℕ}
    {z : QuenchedSpace} (hz : z ∈ goodRealTimeStratum s k) :
    realTimeStratifiedCount s z = k := by
  have hg : GoodRateTwoGaps z.1 := hz.2
  have hcount : count canonicalGap s z.1 = k :=
    SquareIce.FixedTimePoisson.IncrementDeconditioning.count_eq_of_mem_straddleEvent
      (ClockBridge.goodPathOfGoodRateTwoGaps z.1 hg) hz.1
  rw [realTimeStratifiedCount, if_pos hg]
  exact hcount

lemma realTimeStratifiedCount_eq_count_of_good {s : ℝ≥0} {z : QuenchedSpace}
    (hz : GoodRateTwoGaps z.1) :
    realTimeStratifiedCount s z = count canonicalGap s z.1 := by
  rw [realTimeStratifiedCount, if_pos hz]

/-- Exact disjointness also holds on any bad-fibre straddle overlaps. -/
lemma pairwise_disjoint_goodRealTimeStratum (s : ℝ≥0) :
    Pairwise (Disjoint on goodRealTimeStratum s) := by
  intro a b hab
  change Disjoint (goodRealTimeStratum s a) (goodRealTimeStratum s b)
  rw [Set.disjoint_left]
  intro z hza hzb
  apply hab
  have hca := realTimeStratifiedCount_eq_of_mem_goodStratum hza
  have hcb := realTimeStratifiedCount_eq_of_mem_goodStratum hzb
  exact hca.symm.trans hcb

lemma ae_mem_iUnion_goodRealTimeStratum
    (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    ∀ᵐ z ∂independentQuenchedLaw ω start,
      z ∈ ⋃ k, goodRealTimeStratum s k := by
  filter_upwards [ae_goodRateTwoGaps_quenched ω start,
    (quenchedStraddle_aePartition ω start s).2] with z hg hz
  obtain ⟨k, hk⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨k, hk, hg⟩

/-- The age--drift term on a fixed real-time stratum.  The positive case is
literally the right-hand side of the renewed pre-stopping bridge; the initial
case has age `s`. -/
def realTimeAgeDriftCorrection (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s : ℝ) (k : ℕ) (z : QuenchedSpace) : ℂ :=
  match k with
  | 0 => (s : ℂ) * continuousCorrectedDrift i F ω start z.2 0
  | a + 1 => (realTimeCurrentAge s (realTimePast a z).1 : ℂ) *
      continuousCorrectedDrift i F ω start (prefixChoices (frestrictLe a z.2)) (a + 1)

/-- The fixed-stratum raw innovation is its negated unfinished correction
minus the age--drift term. -/
lemma raw_eq_neg_unfinished_sub_ageCorrection_succ
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) (a : ℕ) (z : QuenchedSpace) :
    rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1) =
      -unfinishedStraddleCorrection i F ω start s (a + 1) z -
        realTimeAgeDriftCorrection i F ω start s (a + 1) z := by
  calc
    _ = realTimeNextRawInnovation i F ω start s
        (realTimePast a z, realTimeNext s a z) :=
      (realTimeNextRawInnovation_apply i F ω start s z).symm
    _ = -realTimeNextCorrection i F ω start
        (realTimePast a z, realTimeNext s a z) -
        realTimeAgeDriftCorrection i F ω start s (a + 1) z := rfl
    _ = _ := by rw [realTimeNextCorrection_apply]

/-- Initial-stratum age identity: the full first gap is age `s` plus the
exponential residual overshoot. -/
lemma raw_eq_neg_unfinished_sub_ageCorrection_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) (z : QuenchedSpace) :
    rawContinuousDynkinInnovation z.1 i F ω start z.2 0 =
      -unfinishedStraddleCorrection i F ω start s 0 z -
        realTimeAgeDriftCorrection i F ω start s 0 z := by
  have hover : quenchedOvershoot s 0 z = z.1 0 - s := by
    simp [quenchedOvershoot, SquareIce.PoissonRestart.overshoot,
      SquareIce.PoissonRestart.arrival, quenchedGap]
  unfold rawContinuousDynkinInnovation realTimeAgeDriftCorrection
    unfinishedStraddleCorrection
  rw [hover]
  unfold rateTwoCenteredHolding rateTwoCenteredValue
  push_cast
  ring

lemma raw_eq_neg_unfinished_sub_ageCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) (k : ℕ) (z : QuenchedSpace) :
    rawContinuousDynkinInnovation z.1 i F ω start z.2 k =
      -unfinishedStraddleCorrection i F ω start s k z -
        realTimeAgeDriftCorrection i F ω start s k z := by
  cases k with
  | zero => exact raw_eq_neg_unfinished_sub_ageCorrection_zero i F ω start s z
  | succ a => exact raw_eq_neg_unfinished_sub_ageCorrection_succ i F ω start s a z

/-- The past available before jump `k+1`; before the first jump it is the
bottom sigma-algebra instead of a fictional nonempty prefix. -/
@[instance_reducible] def realTimeStratumPast (k : ℕ) : MeasurableSpace QuenchedSpace :=
  match k with
  | 0 => ⊥
  | a + 1 => MeasurableSpace.comap (realTimePast a) inferInstance

lemma realTimeStratumPast_le (k : ℕ) :
    realTimeStratumPast k ≤ (inferInstance : MeasurableSpace QuenchedSpace) := by
  cases k with
  | zero => exact bot_le
  | succ a => exact (measurable_realTimePast a).comap_le

lemma realTimeAgeDriftCorrection_zero_eq_const
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) :
    realTimeAgeDriftCorrection i F ω start s 0 = fun _ =>
      (s : ℂ) * (drift i (translate start ω) +
        complexEnvironmentGenerator F.toFun (translate start ω)) := by
  funext z
  simp [realTimeAgeDriftCorrection, continuousCorrectedDrift, environmentSeen]

lemma stronglyMeasurable_realTimeAgeDriftCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) (k : ℕ) :
    StronglyMeasurable[realTimeStratumPast k]
      (realTimeAgeDriftCorrection i F ω start s k) := by
  cases k with
  | zero =>
      rw [realTimeAgeDriftCorrection_zero_eq_const]
      exact stronglyMeasurable_const
  | succ a =>
      change StronglyMeasurable[MeasurableSpace.comap (realTimePast a) inferInstance]
        (realTimeAgeDriftCorrection i F ω start s (a + 1))
      have hp : Measurable[MeasurableSpace.comap (realTimePast a) inferInstance]
          (realTimePast a) := Measurable.of_comap_le le_rfl
      have hc : Measurable[MeasurableSpace.comap (realTimePast a) inferInstance]
          (fun z : QuenchedSpace => frestrictLe a z.2) := measurable_snd.comp hp
      have hp1 : Measurable[MeasurableSpace.comap (realTimePast a) inferInstance]
          (fun z : QuenchedSpace => (realTimePast a z).1) := measurable_fst.comp hp
      apply StronglyMeasurable.mul
      · exact (Complex.measurable_ofReal.comp
          ((measurable_realTimeCurrentAge s a).comp hp1)).stronglyMeasurable
      · exact ((measurable_of_countable
          (fun h : (j : ↥(Finset.Iic a)) → Choice =>
            continuousCorrectedDrift i F ω start (prefixChoices h) (a + 1))).comp
          hc).stronglyMeasurable

lemma measurable_realTimeAgeDriftCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) (k : ℕ) :
    Measurable (realTimeAgeDriftCorrection i F ω start s k) := by
  exact (stronglyMeasurable_realTimeAgeDriftCorrection i F ω start s k).mono
    (realTimeStratumPast_le k) |>.measurable

/-- The next raw completed-jump increment at the realized real-time stratum. -/
noncomputable def realizedNextRawInnovation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : QuenchedSpace) : ℂ :=
  rawContinuousDynkinInnovation z.1 i F ω start z.2 (realTimeStratifiedCount s z)

/-- The exact negated age--drift candidate at the realized stratum. -/
noncomputable def realizedNegAgeDriftCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : QuenchedSpace) : ℂ :=
  -realTimeAgeDriftCorrection i F ω start (s : ℝ) (realTimeStratifiedCount s z) z

lemma measurable_rawContinuousDynkinInnovation_prod
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Measurable (fun p : QuenchedSpace × ℕ =>
      rawContinuousDynkinInnovation p.1.1 i F ω start p.1.2 p.2) := by
  apply measurable_from_prod_countable_left'
  · intro k
    exact ((stronglyMeasurable_rawContinuousDynkinInnovation_product
      i F ω start k).mono (completedJumpFiltration.le (k + 1))).measurable
  · intro k k' z hk'
    rw [measurableAtom_of_measurableSingletonClass] at hk'
    have hkk : k' = k := by simpa only [mem_singleton_iff] using hk'
    subst k'
    rfl

lemma measurable_realAgeDriftCorrection_prod
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) :
    Measurable (fun p : QuenchedSpace × ℕ =>
      realTimeAgeDriftCorrection i F ω start s p.2 p.1) := by
  apply measurable_from_prod_countable_left'
  · intro k
    exact measurable_realTimeAgeDriftCorrection i F ω start s k
  · intro k k' z hk'
    rw [measurableAtom_of_measurableSingletonClass] at hk'
    have hkk : k' = k := by simpa only [mem_singleton_iff] using hk'
    subst k'
    rfl

lemma measurable_realizedNextRawInnovation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : Measurable (realizedNextRawInnovation i F ω start s) := by
  let Z := QuenchedSpace
  have hpair : Measurable (fun p : Z × ℕ =>
      rawContinuousDynkinInnovation p.1.1 i F ω start p.1.2 p.2) :=
    measurable_rawContinuousDynkinInnovation_prod i F ω start
  have hcount : Measurable (fun z : Z => realTimeStratifiedCount s z) :=
    measurable_realTimeStratifiedCount s
  change Measurable ((fun p : Z × ℕ =>
    rawContinuousDynkinInnovation p.1.1 i F ω start p.1.2 p.2) ∘
      (fun z : Z => (z, realTimeStratifiedCount s z)))
  exact hpair.comp (measurable_id.prodMk hcount)

lemma measurable_realizedNegAgeDriftCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : Measurable (realizedNegAgeDriftCorrection i F ω start s) := by
  let Z := QuenchedSpace
  have hpair : Measurable (fun p : Z × ℕ =>
      realTimeAgeDriftCorrection i F ω start (s : ℝ) p.2 p.1) :=
    measurable_realAgeDriftCorrection_prod i F ω start (s : ℝ)
  have hcount : Measurable (fun z : Z => realTimeStratifiedCount s z) :=
    measurable_realTimeStratifiedCount s
  change Measurable (-((fun p : Z × ℕ =>
    realTimeAgeDriftCorrection i F ω start (s : ℝ) p.2 p.1) ∘
      (fun z : Z => (z, realTimeStratifiedCount s z))))
  exact (hpair.comp (measurable_id.prodMk hcount)).neg

lemma realizedNextRawInnovation_eq_of_mem_goodStratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} {k : ℕ} {z : QuenchedSpace} (hz : z ∈ goodRealTimeStratum s k) :
    realizedNextRawInnovation i F ω start s z =
      rawContinuousDynkinInnovation z.1 i F ω start z.2 k := by
  unfold realizedNextRawInnovation
  rw [realTimeStratifiedCount_eq_of_mem_goodStratum hz]

lemma realizedNegAgeDriftCorrection_eq_of_mem_goodStratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} {k : ℕ} {z : QuenchedSpace} (hz : z ∈ goodRealTimeStratum s k) :
    realizedNegAgeDriftCorrection i F ω start s z =
      -realTimeAgeDriftCorrection i F ω start (s : ℝ) k z := by
  unfold realizedNegAgeDriftCorrection
  rw [realTimeStratifiedCount_eq_of_mem_goodStratum hz]

/-- On a good stratum the age is between zero and the deterministic time,
so the age--drift norm has an index-free bound. -/
lemma norm_realTimeAgeDriftCorrection_le_of_mem_goodStratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} {k : ℕ} {z : QuenchedSpace} (hz : z ∈ goodRealTimeStratum s k) :
    ‖realTimeAgeDriftCorrection i F ω start (s : ℝ) k z‖ ≤
      (s : ℝ) * (1 + 8 * F.bound) := by
  have hB : 0 ≤ 1 + 8 * F.bound := by
    have hF : 0 ≤ F.bound :=
      (norm_nonneg (F.toFun (translate start ω))).trans (F.norm_le _)
    positivity
  cases k with
  | zero =>
      rw [realTimeAgeDriftCorrection, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg s.coe_nonneg]
      exact mul_le_mul_of_nonneg_left
        (norm_continuousCorrectedDrift_le i F ω start z.2 0) s.coe_nonneg
  | succ a =>
      have hsum : (∑ j : ↥(Finset.range (a + 1)), (realTimePast a z).1 j) =
          SquareIce.PoissonRestart.arrival quenchedGap (a + 1) z := by
        rw [show (∑ j : ↥(Finset.range (a + 1)), (realTimePast a z).1 j) =
          ∑ j ∈ Finset.range (a + 1), z.1 j by
            exact Finset.sum_attach (Finset.range (a + 1)) (fun j => z.1 j)]
        rfl
      have hage : realTimeCurrentAge (s : ℝ) (realTimePast a z).1 =
          (s : ℝ) - SquareIce.PoissonRestart.arrival quenchedGap (a + 1) z := by
        unfold realTimeCurrentAge
        rw [hsum]
      have harr : 0 ≤ SquareIce.PoissonRestart.arrival quenchedGap (a + 1) z := by
        unfold SquareIce.PoissonRestart.arrival
        exact Finset.sum_nonneg fun j _ => (hz.2.positive j).le
      have hage0 : 0 ≤ realTimeCurrentAge (s : ℝ) (realTimePast a z).1 := by
        rw [hage]
        exact sub_nonneg.mpr hz.1.1
      have hages : realTimeCurrentAge (s : ℝ) (realTimePast a z).1 ≤ (s : ℝ) := by
        rw [hage]
        linarith
      rw [realTimeAgeDriftCorrection, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hage0]
      calc
        _ ≤ realTimeCurrentAge (s : ℝ) (realTimePast a z).1 *
            (1 + 8 * F.bound) := mul_le_mul_of_nonneg_left
          (norm_continuousCorrectedDrift_le i F ω start
            (prefixChoices (frestrictLe a z.2)) (a + 1)) hage0
        _ ≤ (s : ℝ) * (1 + 8 * F.bound) :=
          mul_le_mul_of_nonneg_right hages hB

lemma integrable_realTimeAgeDriftCorrection_cond
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    Integrable (realTimeAgeDriftCorrection i F ω start (s : ℝ) k)
      ((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start hs k)
  apply Integrable.of_bound
    (measurable_realTimeAgeDriftCorrection i F ω start (s : ℝ) k).aestronglyMeasurable
    ((s : ℝ) * (1 + 8 * F.bound))
  filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le
    (ae_goodRateTwoGaps_quenched ω start),
    ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) k)] with z hg hz
  exact norm_realTimeAgeDriftCorrection_le_of_mem_goodStratum i F ω start ⟨hz, hg⟩

lemma integral_norm_realTimeAgeDriftCorrection_cond_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    (∫ z, ‖realTimeAgeDriftCorrection i F ω start (s : ℝ) k z‖
      ∂((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k])) ≤
        (s : ℝ) * (1 + 8 * F.bound) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start hs k)
  have hint := integrable_realTimeAgeDriftCorrection_cond i F ω start hs k
  calc
    _ ≤ ∫ _z : QuenchedSpace, (s : ℝ) * (1 + 8 * F.bound) ∂Q := by
      apply integral_mono_ae hint.norm (integrable_const _)
      filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le
        (ae_goodRateTwoGaps_quenched ω start),
        ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) k)] with z hg hz
      exact norm_realTimeAgeDriftCorrection_le_of_mem_goodStratum i F ω start ⟨hz, hg⟩
    _ = (s : ℝ) * (1 + 8 * F.bound) := by
      rw [integral_const, probReal_univ, one_smul]

/-- The conditional raw increment has a time-explicit bound obtained from the
uniform unfinished-jump estimate and the age correction. -/
lemma integral_norm_rawContinuousDynkinInnovation_cond_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    (∫ z, ‖rawContinuousDynkinInnovation z.1 i F ω start z.2 k‖
      ∂((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k])) ≤
      unfinishedJumpL1Bound F + (s : ℝ) * (1 + 8 * F.bound) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
  have hraw : Integrable (fun z : QuenchedSpace =>
      rawContinuousDynkinInnovation z.1 i F ω start z.2 k) Q :=
    integrable_cond_of_integrable (quenchedStraddle_ne_zero ω start hs k)
      (integrable_rawContinuousDynkinInnovation i F ω start k)
  have hunfinished := integrable_unfinishedStraddleCorrection_cond
    i F ω start (s.coe_pos.mpr hs) k
  have hage := integrable_realTimeAgeDriftCorrection_cond i F ω start hs k
  calc
    _ ≤ ∫ z, (‖unfinishedStraddleCorrection i F ω start (s : ℝ) k z‖ +
        ‖realTimeAgeDriftCorrection i F ω start (s : ℝ) k z‖) ∂Q := by
      apply integral_mono_ae hraw.norm (hunfinished.norm.add hage.norm)
      apply ae_of_all
      intro z
      change ‖rawContinuousDynkinInnovation z.1 i F ω start z.2 k‖ ≤
        ‖unfinishedStraddleCorrection i F ω start (s : ℝ) k z‖ +
          ‖realTimeAgeDriftCorrection i F ω start (s : ℝ) k z‖
      rw [raw_eq_neg_unfinished_sub_ageCorrection]
      calc
        _ ≤ ‖-unfinishedStraddleCorrection i F ω start (s : ℝ) k z‖ +
            ‖realTimeAgeDriftCorrection i F ω start (s : ℝ) k z‖ := norm_sub_le _ _
        _ = _ := by rw [norm_neg]
    _ = (∫ z, ‖unfinishedStraddleCorrection i F ω start (s : ℝ) k z‖ ∂Q) +
        ∫ z, ‖realTimeAgeDriftCorrection i F ω start (s : ℝ) k z‖ ∂Q := by
      rw [integral_add hunfinished.norm hage.norm]
    _ ≤ unfinishedJumpL1Bound F + (s : ℝ) * (1 + 8 * F.bound) :=
      add_le_add (integral_norm_unfinishedStraddleCorrection_cond_le
        i F ω start (s.coe_pos.mpr hs) k)
        (integral_norm_realTimeAgeDriftCorrection_cond_le i F ω start hs k)

/-- Total conditional expectation of the raw increment is minus that of the
age correction on every fixed stratum. -/
lemma integral_rawContinuousDynkinInnovation_cond_eq_neg_age
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    (∫ z, rawContinuousDynkinInnovation z.1 i F ω start z.2 k
      ∂((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k])) =
    ∫ z, -realTimeAgeDriftCorrection i F ω start (s : ℝ) k z
      ∂((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
  have hunfinished := integrable_unfinishedStraddleCorrection_cond
    i F ω start hs k
  have hage := integrable_realTimeAgeDriftCorrection_cond i F ω start hs k
  rw [show (fun z : QuenchedSpace =>
      rawContinuousDynkinInnovation z.1 i F ω start z.2 k) =
      (fun z => -unfinishedStraddleCorrection i F ω start (s : ℝ) k z -
        realTimeAgeDriftCorrection i F ω start (s : ℝ) k z) by
    funext z
    exact raw_eq_neg_unfinished_sub_ageCorrection i F ω start (s : ℝ) k z]
  have hneg : Integrable (fun z : QuenchedSpace =>
      -unfinishedStraddleCorrection i F ω start (s : ℝ) k z) Q := hunfinished.neg
  have hzero : (∫ z, unfinishedStraddleCorrection i F ω start (s : ℝ) k z ∂Q) = 0 :=
    integral_unfinishedStraddleCorrection_cond i F ω start hs k
  rw [integral_sub hneg hage, integral_neg, hzero, integral_neg]
  simp [Q]

/-- The initial and positive strata together: conditional on exactly their
pre-jump past, the next raw increment is minus the age--drift correction. -/
theorem condExp_realTimeRawInnovation_stratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    ((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k])[
      fun z => rawContinuousDynkinInnovation z.1 i F ω start z.2 k |
        realTimeStratumPast k] =ᵐ[
      (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]]
      fun z => -realTimeAgeDriftCorrection i F ω start (s : ℝ) k z := by
  cases k with
  | zero =>
      let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) 0]
      let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
        (quenchedStraddle_ne_zero ω start hs 0)
      have hraw : (∫ z, rawContinuousDynkinInnovation z.1 i F ω start z.2 0 ∂Q) =
          -((s : ℂ) * (drift i (translate start ω) +
            complexEnvironmentGenerator F.toFun (translate start ω))) := by
        rw [integral_rawContinuousDynkinInnovation_cond_eq_neg_age i F ω start hs 0,
          realTimeAgeDriftCorrection_zero_eq_const]
        simp
      change Q[fun z => rawContinuousDynkinInnovation z.1 i F ω start z.2 0 | ⊥] =ᵐ[Q]
        fun z => -realTimeAgeDriftCorrection i F ω start (s : ℝ) 0 z
      rw [condExp_bot, hraw, realTimeAgeDriftCorrection_zero_eq_const]
  | succ a =>
      simpa [realTimeStratumPast, realTimeAgeDriftCorrection] using
        (condExp_realTimeRawInnovation_succ i F ω start (s.coe_pos.mpr hs) a)

/-- Restricting to the good fibre changes no quenched integral on a fixed
straddle. -/
lemma goodRealTimeStratum_ae_eq_straddle
    (ω : Environment) (start : Lattice) (s : ℝ≥0) (k : ℕ) :
    goodRealTimeStratum s k =ᵐ[independentQuenchedLaw ω start]
      quenchedStraddle (s : ℝ) k := by
  filter_upwards [ae_goodRateTwoGaps_quenched ω start] with z hg
  apply propext
  change (z ∈ quenchedStraddle (s : ℝ) k ∧ GoodRateTwoGaps z.1) ↔
    z ∈ quenchedStraddle (s : ℝ) k
  simp [hg]

lemma realizedNextRawInnovation_ae_eq_on_straddle
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (k : ℕ) :
    realizedNextRawInnovation i F ω start s =ᵐ[
      (independentQuenchedLaw ω start).restrict (quenchedStraddle (s : ℝ) k)]
      fun z => rawContinuousDynkinInnovation z.1 i F ω start z.2 k := by
  filter_upwards [ae_restrict_of_ae (ae_goodRateTwoGaps_quenched ω start),
    ae_restrict_mem (measurableSet_quenchedStraddle (s : ℝ) k)] with z hg hz
  exact realizedNextRawInnovation_eq_of_mem_goodStratum i F ω start ⟨hz, hg⟩

lemma realizedNegAgeDriftCorrection_ae_eq_on_straddle
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (k : ℕ) :
    realizedNegAgeDriftCorrection i F ω start s =ᵐ[
      (independentQuenchedLaw ω start).restrict (quenchedStraddle (s : ℝ) k)]
      fun z => -realTimeAgeDriftCorrection i F ω start (s : ℝ) k z := by
  filter_upwards [ae_restrict_of_ae (ae_goodRateTwoGaps_quenched ω start),
    ae_restrict_mem (measurableSet_quenchedStraddle (s : ℝ) k)] with z hg hz
  exact realizedNegAgeDriftCorrection_eq_of_mem_goodStratum i F ω start ⟨hz, hg⟩

/-- A generic exact-countable-partition deconditioning lemma for the good
strata. -/
lemma integrable_of_integrableOn_goodRealTimeStrata
    (ω : Environment) (start : Lattice) (s : ℝ≥0)
    {f : QuenchedSpace → ℂ}
    (hint : ∀ k, IntegrableOn f (goodRealTimeStratum s k)
      (independentQuenchedLaw ω start))
    (hsum : Summable (fun k => ∫ z in goodRealTimeStratum s k, ‖f z‖
      ∂independentQuenchedLaw ω start)) :
    Integrable f (independentQuenchedLaw ω start) := by
  have h := integrableOn_iUnion_of_summable_integral_norm hint hsum
  change Integrable f ((independentQuenchedLaw ω start).restrict
    (⋃ k, goodRealTimeStratum s k)) at h
  rw [Measure.restrict_eq_self_of_ae_mem
    (ae_mem_iUnion_goodRealTimeStratum ω start s)] at h
  exact h

lemma integral_eq_tsum_goodRealTimeStrata
    (ω : Environment) (start : Lattice) (s : ℝ≥0)
    {f : QuenchedSpace → ℂ}
    (hint : ∀ k, IntegrableOn f (goodRealTimeStratum s k)
      (independentQuenchedLaw ω start))
    (hsum : Summable (fun k => ∫ z in goodRealTimeStratum s k, ‖f z‖
      ∂independentQuenchedLaw ω start)) :
    (∫ z, f z ∂independentQuenchedLaw ω start) =
      ∑' k, ∫ z in goodRealTimeStratum s k, f z ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  have hdisj : Pairwise (Function.onFun (AEDisjoint P) (goodRealTimeStratum s)) :=
    (pairwise_disjoint_goodRealTimeStratum s).mono fun _ _ h => h.aedisjoint
  have hUnion := integrableOn_iUnion_of_summable_integral_norm hint hsum
  calc
    _ = ∫ z in ⋃ k, goodRealTimeStratum s k, f z ∂P := by
      rw [Measure.restrict_eq_self_of_ae_mem
        (ae_mem_iUnion_goodRealTimeStratum ω start s)]
    _ = ∑' k, ∫ z in goodRealTimeStratum s k, f z ∂P := by
      exact integral_iUnion_ae
        (fun k => (measurableSet_goodRealTimeStratum s k).nullMeasurableSet)
        hdisj hUnion

lemma integrableOn_realizedNextRawInnovation_goodStratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (k : ℕ) :
    IntegrableOn (realizedNextRawInnovation i F ω start s)
      (goodRealTimeStratum s k) (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  have hbase : IntegrableOn (fun z : QuenchedSpace =>
      rawContinuousDynkinInnovation z.1 i F ω start z.2 k)
      (quenchedStraddle (s : ℝ) k) P :=
    (integrable_rawContinuousDynkinInnovation i F ω start k).integrableOn
  have hreal : IntegrableOn (realizedNextRawInnovation i F ω start s)
      (quenchedStraddle (s : ℝ) k) P :=
    hbase.congr (realizedNextRawInnovation_ae_eq_on_straddle i F ω start s k).symm
  change Integrable (realizedNextRawInnovation i F ω start s)
    (P.restrict (goodRealTimeStratum s k))
  rw [Measure.restrict_congr_set (goodRealTimeStratum_ae_eq_straddle ω start s k)]
  exact hreal

lemma integrableOn_realizedNegAgeDriftCorrection_goodStratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    IntegrableOn (realizedNegAgeDriftCorrection i F ω start s)
      (goodRealTimeStratum s k) (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  have hbase : IntegrableOn (fun z => -realTimeAgeDriftCorrection
      i F ω start (s : ℝ) k z) (quenchedStraddle (s : ℝ) k) P := by
    have hc := (integrable_realTimeAgeDriftCorrection_cond i F ω start hs k).neg
    exact integrable_restrict_of_integrable_cond
      (quenchedStraddle_ne_zero ω start hs k) hc
  have hreal : IntegrableOn (realizedNegAgeDriftCorrection i F ω start s)
      (quenchedStraddle (s : ℝ) k) P :=
    hbase.congr (realizedNegAgeDriftCorrection_ae_eq_on_straddle i F ω start s k).symm
  change Integrable (realizedNegAgeDriftCorrection i F ω start s)
    (P.restrict (goodRealTimeStratum s k))
  rw [Measure.restrict_congr_set (goodRealTimeStratum_ae_eq_straddle ω start s k)]
  exact hreal

lemma setIntegral_norm_realizedNextRawInnovation_goodStratum_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    (∫ z in goodRealTimeStratum s k, ‖realizedNextRawInnovation i F ω start s z‖
      ∂independentQuenchedLaw ω start) ≤
      (independentQuenchedLaw ω start).real (quenchedStraddle (s : ℝ) k) *
        (unfinishedJumpL1Bound F + (s : ℝ) * (1 + 8 * F.bound)) := by
  let P := independentQuenchedLaw ω start
  rw [Measure.restrict_congr_set (goodRealTimeStratum_ae_eq_straddle ω start s k)]
  have hnorm : (fun z => ‖realizedNextRawInnovation i F ω start s z‖) =ᵐ[
      P.restrict (quenchedStraddle (s : ℝ) k)]
      (fun z => ‖rawContinuousDynkinInnovation z.1 i F ω start z.2 k‖) := by
    filter_upwards [realizedNextRawInnovation_ae_eq_on_straddle i F ω start s k]
      with z hz
    rw [hz]
  rw [integral_congr_ae hnorm, setIntegral_eq_measureReal_mul_cond, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_norm_rawContinuousDynkinInnovation_cond_le i F ω start hs k)
    measureReal_nonneg

lemma setIntegral_norm_realizedNegAgeDriftCorrection_goodStratum_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    (∫ z in goodRealTimeStratum s k, ‖realizedNegAgeDriftCorrection i F ω start s z‖
      ∂independentQuenchedLaw ω start) ≤
      (independentQuenchedLaw ω start).real (quenchedStraddle (s : ℝ) k) *
        ((s : ℝ) * (1 + 8 * F.bound)) := by
  let P := independentQuenchedLaw ω start
  rw [Measure.restrict_congr_set (goodRealTimeStratum_ae_eq_straddle ω start s k)]
  have hnorm : (fun z => ‖realizedNegAgeDriftCorrection i F ω start s z‖) =ᵐ[
      P.restrict (quenchedStraddle (s : ℝ) k)]
      (fun z => ‖realTimeAgeDriftCorrection i F ω start (s : ℝ) k z‖) := by
    filter_upwards [realizedNegAgeDriftCorrection_ae_eq_on_straddle i F ω start s k]
      with z hz
    rw [hz, norm_neg]
  rw [integral_congr_ae hnorm, setIntegral_eq_measureReal_mul_cond, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_norm_realTimeAgeDriftCorrection_cond_le i F ω start hs k)
    measureReal_nonneg

lemma summable_norm_realizedNextRawInnovation_goodStrata
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    Summable (fun k => ∫ z in goodRealTimeStratum s k,
      ‖realizedNextRawInnovation i F ω start s z‖ ∂independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let C := unfinishedJumpL1Bound F + (s : ℝ) * (1 + 8 * F.bound)
  have hmajor : Summable (fun k => P.real (quenchedStraddle (s : ℝ) k) * C) := by
    have h := (summable_rateTwoPoissonWeight (s : ℝ)).mul_right C
    apply h.congr
    intro k
    rw [measureReal_quenchedStraddle]
  exact Summable.of_nonneg_of_le (fun k => integral_nonneg fun z => norm_nonneg _)
    (fun k => setIntegral_norm_realizedNextRawInnovation_goodStratum_le
      i F ω start hs k) hmajor

lemma summable_norm_realizedNegAgeDriftCorrection_goodStrata
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    Summable (fun k => ∫ z in goodRealTimeStratum s k,
      ‖realizedNegAgeDriftCorrection i F ω start s z‖ ∂independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let C := (s : ℝ) * (1 + 8 * F.bound)
  have hmajor : Summable (fun k => P.real (quenchedStraddle (s : ℝ) k) * C) := by
    have h := (summable_rateTwoPoissonWeight (s : ℝ)).mul_right C
    apply h.congr
    intro k
    rw [measureReal_quenchedStraddle]
  exact Summable.of_nonneg_of_le (fun k => integral_nonneg fun z => norm_nonneg _)
    (fun k => setIntegral_norm_realizedNegAgeDriftCorrection_goodStratum_le
      i F ω start hs k) hmajor

/-- Global L1 integrability of the exact raw increment at the realized count. -/
theorem integrable_realizedNextRawInnovation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    Integrable (realizedNextRawInnovation i F ω start s)
      (independentQuenchedLaw ω start) := by
  exact integrable_of_integrableOn_goodRealTimeStrata ω start s
    (integrableOn_realizedNextRawInnovation_goodStratum i F ω start s)
    (summable_norm_realizedNextRawInnovation_goodStrata i F ω start hs)

/-- Global L1 integrability of the retained nonzero age correction. -/
theorem integrable_realizedNegAgeDriftCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    Integrable (realizedNegAgeDriftCorrection i F ω start s)
      (independentQuenchedLaw ω start) := by
  exact integrable_of_integrableOn_goodRealTimeStrata ω start s
    (integrableOn_realizedNegAgeDriftCorrection_goodStratum i F ω start hs)
    (summable_norm_realizedNegAgeDriftCorrection_goodStrata i F ω start hs)

/-- A set belongs to the global pre-stopping past when it is genuinely
measurable and, on each exact good stratum, agrees with a set from that
stratum's literal pre-jump past.  Agreement on the stratum, rather than
measurability of the intersection itself, is essential: the straddle also
contains the future endpoint inequality. -/
@[instance_reducible] def realTimePreStoppingMeasurableSpace (s : ℝ≥0) : MeasurableSpace QuenchedSpace where
  MeasurableSet' A := MeasurableSet[(inferInstance : MeasurableSpace QuenchedSpace)] A ∧
    ∀ k, ∃ B : Set QuenchedSpace, MeasurableSet[realTimeStratumPast k] B ∧
      A ∩ goodRealTimeStratum s k = B ∩ goodRealTimeStratum s k
  measurableSet_empty := by
    refine ⟨MeasurableSet.empty, fun k => ⟨∅,
      (show MeasurableSet[realTimeStratumPast k] (∅ : Set QuenchedSpace) from
        @MeasurableSet.empty QuenchedSpace (realTimeStratumPast k)), ?_⟩⟩
    simp
  measurableSet_compl A hA := by
    refine ⟨hA.1.compl, fun k => ?_⟩
    obtain ⟨B, hB, hAB⟩ := hA.2 k
    refine ⟨Bᶜ, hB.compl, ?_⟩
    ext z
    by_cases hz : z ∈ goodRealTimeStratum s k
    · have hABz := Set.ext_iff.mp hAB z
      simp only [mem_inter_iff] at hABz
      have hABz' : z ∈ A ↔ z ∈ B := by simpa [hz] using hABz
      simp [hz, hABz']
    · simp [hz]
  measurableSet_iUnion A hA := by
    refine ⟨MeasurableSet.iUnion fun i => (hA i).1, fun k => ?_⟩
    choose B hB hAB using fun i => (hA i).2 k
    refine ⟨⋃ i, B i,
      (show MeasurableSet[realTimeStratumPast k] (⋃ i, B i) from
        MeasurableSet.iUnion hB), ?_⟩
    simp only [Set.iUnion_inter]
    exact iUnion_congr hAB

lemma realTimePreStoppingMeasurableSpace_le (s : ℝ≥0) :
    realTimePreStoppingMeasurableSpace s ≤
      (inferInstance : MeasurableSpace QuenchedSpace) := by
  intro A hA
  exact hA.1

/-- Every good stratum is itself visible in the global stratified past. -/
lemma measurableSet_goodRealTimeStratum_preStopping (s : ℝ≥0) (k : ℕ) :
    MeasurableSet[realTimePreStoppingMeasurableSpace s] (goodRealTimeStratum s k) := by
  refine ⟨measurableSet_goodRealTimeStratum s k, fun j => ?_⟩
  by_cases hkj : k = j
  · subst j
    exact ⟨Set.univ,
      (show MeasurableSet[realTimeStratumPast k] (Set.univ : Set QuenchedSpace) from
        MeasurableSet.univ), by simp⟩
  · refine ⟨∅,
      (show MeasurableSet[realTimeStratumPast j] (∅ : Set QuenchedSpace) from
        @MeasurableSet.empty QuenchedSpace (realTimeStratumPast j)), ?_⟩
    rw [Set.empty_inter]
    exact Set.disjoint_iff_inter_eq_empty.mp (pairwise_disjoint_goodRealTimeStratum s hkj)

/-- The global age correction is measurable for the stratified pre-jump past,
not merely for the ambient product sigma-algebra. -/
lemma measurable_realizedNegAgeDriftCorrection_preStopping
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    Measurable[realTimePreStoppingMeasurableSpace s]
      (realizedNegAgeDriftCorrection i F ω start s) := by
  intro C hC
  refine ⟨measurable_realizedNegAgeDriftCorrection i F ω start s hC, fun k => ?_⟩
  let B : Set QuenchedSpace :=
    (fun z => -realTimeAgeDriftCorrection i F ω start (s : ℝ) k z) ⁻¹' C
  refine ⟨B, ((stronglyMeasurable_realTimeAgeDriftCorrection
    i F ω start (s : ℝ) k).neg.measurable hC), ?_⟩
  ext z
  by_cases hz : z ∈ goodRealTimeStratum s k
  · have heq := realizedNegAgeDriftCorrection_eq_of_mem_goodStratum i F ω start hz
    simp [B, hz, heq]
  · simp [B, hz]

/-- Restricting an integral to a straddle and a further ambient-measurable set
is the corresponding conditional integral weighted by the straddle mass. -/
lemma setIntegral_quenchedStraddle_inter_eq_measureReal_mul_cond
    (ω : Environment) (start : Lattice) (s : ℝ≥0) (k : ℕ)
    (B : Set QuenchedSpace) (hB : MeasurableSet B) (f : QuenchedSpace → ℂ) :
    (∫ z in quenchedStraddle (s : ℝ) k ∩ B, f z ∂independentQuenchedLaw ω start) =
      (independentQuenchedLaw ω start).real (quenchedStraddle (s : ℝ) k) •
        ∫ z in B, f z ∂((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]) := by
  have h := setIntegral_eq_measureReal_mul_cond
    (P := independentQuenchedLaw ω start) (quenchedStraddle (s : ℝ) k) (B.indicator f)
  rw [integral_indicator hB, integral_indicator hB, Measure.restrict_restrict hB] at h
  simpa only [inter_comm] using h

/-- The exact test-set identity on one good stratum.  The set `B` below is
furnished by membership in the global pre-stopping past, so no future
straddle information is used in the conditional expectation. -/
lemma setIntegral_realized_on_goodStratum_of_preStopping
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) {A : Set QuenchedSpace}
    (hA : MeasurableSet[realTimePreStoppingMeasurableSpace s] A) (k : ℕ) :
    (∫ z in A ∩ goodRealTimeStratum s k,
      realizedNegAgeDriftCorrection i F ω start s z ∂independentQuenchedLaw ω start) =
    ∫ z in A ∩ goodRealTimeStratum s k,
      realizedNextRawInnovation i F ω start s z ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  let E := quenchedStraddle (s : ℝ) k
  let G := goodRealTimeStratum s k
  let Q := P[|E]
  obtain ⟨B, hBpast, hAB⟩ := hA.2 k
  have hB : MeasurableSet B := realTimeStratumPast_le k B hBpast
  have hsets : (A ∩ G : Set QuenchedSpace) =ᵐ[P] (E ∩ B : Set QuenchedSpace) := by
    filter_upwards [goodRealTimeStratum_ae_eq_straddle ω start s k] with z hz
    apply propext
    change (z ∈ A ∧ z ∈ G) ↔ (z ∈ E ∧ z ∈ B)
    have hAG : (z ∈ A ∧ z ∈ G) ↔ (z ∈ B ∧ z ∈ G) := by
      simpa only [mem_inter_iff] using Set.ext_iff.mp hAB z
    have hz' : z ∈ G ↔ z ∈ E := Iff.of_eq hz
    apply hAG.trans
    constructor
    · rintro ⟨hzB, hzG⟩
      exact ⟨hz'.mp hzG, hzB⟩
    · rintro ⟨hzE, hzB⟩
      exact ⟨hzB, hz'.mpr hzE⟩
  have hH : MeasurableSet (A ∩ G) := hA.1.inter (measurableSet_goodRealTimeStratum s k)
  have hrealNeg : (fun z => realizedNegAgeDriftCorrection i F ω start s z) =ᵐ[
      P.restrict (A ∩ G)] fun z => -realTimeAgeDriftCorrection i F ω start (s : ℝ) k z := by
    filter_upwards [ae_restrict_mem hH] with z hz
    exact realizedNegAgeDriftCorrection_eq_of_mem_goodStratum i F ω start hz.2
  have hrealRaw : (fun z => realizedNextRawInnovation i F ω start s z) =ᵐ[
      P.restrict (A ∩ G)] fun z => rawContinuousDynkinInnovation z.1 i F ω start z.2 k := by
    filter_upwards [ae_restrict_mem hH] with z hz
    exact realizedNextRawInnovation_eq_of_mem_goodStratum i F ω start hz.2
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start hs k)
  let _ : IsFiniteMeasure (Q.trim (realTimeStratumPast_le k)) :=
    isFiniteMeasure_trim (realTimeStratumPast_le k)
  let _ : SigmaFinite (Q.trim (realTimeStratumPast_le k)) := inferInstance
  have hrawInt : Integrable (fun z : QuenchedSpace =>
      rawContinuousDynkinInnovation z.1 i F ω start z.2 k) Q :=
    integrable_cond_of_integrable (quenchedStraddle_ne_zero ω start hs k)
      (integrable_rawContinuousDynkinInnovation i F ω start k)
  have hcond := condExp_realTimeRawInnovation_stratum i F ω start hs k
  have hcondB : ∫ z in B, rawContinuousDynkinInnovation z.1 i F ω start z.2 k ∂Q =
      ∫ z in B, -realTimeAgeDriftCorrection i F ω start (s : ℝ) k z ∂Q := by
    calc
      _ = ∫ z in B, Q[fun z => rawContinuousDynkinInnovation z.1 i F ω start z.2 k |
          realTimeStratumPast k] z ∂Q := by
        symm
        exact setIntegral_condExp (realTimeStratumPast_le k) hrawInt hBpast
      _ = _ := integral_congr_ae (ae_restrict_of_ae hcond)
  calc
    _ = ∫ z in A ∩ G, -realTimeAgeDriftCorrection i F ω start (s : ℝ) k z ∂P :=
      integral_congr_ae hrealNeg
    _ = ∫ z in E ∩ B, -realTimeAgeDriftCorrection i F ω start (s : ℝ) k z ∂P := by
      rw [Measure.restrict_congr_set hsets]
    _ = P.real E • ∫ z in B, -realTimeAgeDriftCorrection i F ω start (s : ℝ) k z ∂Q := by
      exact setIntegral_quenchedStraddle_inter_eq_measureReal_mul_cond
        ω start s k B hB (fun z => -realTimeAgeDriftCorrection i F ω start (s : ℝ) k z)
    _ = P.real E • ∫ z in B, rawContinuousDynkinInnovation z.1 i F ω start z.2 k ∂Q := by
      exact congrArg (P.real E • ·) hcondB.symm
    _ = ∫ z in E ∩ B, rawContinuousDynkinInnovation z.1 i F ω start z.2 k ∂P := by
      symm
      exact setIntegral_quenchedStraddle_inter_eq_measureReal_mul_cond
        ω start s k B hB (fun z => rawContinuousDynkinInnovation z.1 i F ω start z.2 k)
    _ = ∫ z in A ∩ G, rawContinuousDynkinInnovation z.1 i F ω start z.2 k ∂P := by
      rw [Measure.restrict_congr_set hsets]
    _ = _ := integral_congr_ae hrealRaw.symm

/-- Deconditioning over all good count strata gives the identity on every
set of the global pre-stopping past. -/
lemma setIntegral_realizedNegAgeDriftCorrection_eq_raw_of_preStopping
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) {A : Set QuenchedSpace}
    (hA : MeasurableSet[realTimePreStoppingMeasurableSpace s] A) :
    (∫ z in A, realizedNegAgeDriftCorrection i F ω start s z
      ∂independentQuenchedLaw ω start) =
    ∫ z in A, realizedNextRawInnovation i F ω start s z
      ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  let H : ℕ → Set QuenchedSpace := fun k => A ∩ goodRealTimeStratum s k
  have hHm : ∀ k, NullMeasurableSet (H k) P := fun k =>
    (hA.1.inter (measurableSet_goodRealTimeStratum s k)).nullMeasurableSet
  have hdisjExact : Pairwise (Disjoint on H) := by
    intro a b hab
    exact (pairwise_disjoint_goodRealTimeStratum s hab).mono
      (inter_subset_right) (inter_subset_right)
  have hdisj : Pairwise (Function.onFun (AEDisjoint P) H) :=
    hdisjExact.mono fun _ _ h => h.aedisjoint
  have hcover : (⋃ k, H k) =ᵐ[P] A := by
    filter_upwards [ae_mem_iUnion_goodRealTimeStratum ω start s] with z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    apply propext
    constructor
    · intro hzu
      obtain ⟨j, hzA, _⟩ := mem_iUnion.mp hzu
      exact hzA
    · intro hzA
      exact mem_iUnion.mpr ⟨k, hzA, hk⟩
  have hrawInt := integrable_realizedNextRawInnovation i F ω start hs
  have hnegInt := integrable_realizedNegAgeDriftCorrection i F ω start hs
  have hrawUnion : (∫ z in A, realizedNextRawInnovation i F ω start s z ∂P) =
      ∑' k, ∫ z in H k, realizedNextRawInnovation i F ω start s z ∂P := by
    calc
      _ = ∫ z in ⋃ k, H k, realizedNextRawInnovation i F ω start s z ∂P := by
        rw [Measure.restrict_congr_set hcover]
      _ = _ := integral_iUnion_ae hHm hdisj hrawInt.integrableOn
  have hnegUnion : (∫ z in A, realizedNegAgeDriftCorrection i F ω start s z ∂P) =
      ∑' k, ∫ z in H k, realizedNegAgeDriftCorrection i F ω start s z ∂P := by
    calc
      _ = ∫ z in ⋃ k, H k, realizedNegAgeDriftCorrection i F ω start s z ∂P := by
        rw [Measure.restrict_congr_set hcover]
      _ = _ := integral_iUnion_ae hHm hdisj hnegInt.integrableOn
  calc
    _ = ∑' k, ∫ z in H k, realizedNegAgeDriftCorrection i F ω start s z ∂P := hnegUnion
    _ = ∑' k, ∫ z in H k, realizedNextRawInnovation i F ω start s z ∂P := by
      apply tsum_congr
      intro k
      exact setIntegral_realized_on_goodStratum_of_preStopping i F ω start hs hA k
    _ = _ := hrawUnion.symm

/-- **Exact count-stratum deconditioning of the next raw increment.**  The
candidate is globally pre-stopping measurable and integrable.  No term in the
age correction is discarded. -/
theorem condExp_realizedNextRawInnovation_preStopping
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (independentQuenchedLaw ω start)[realizedNextRawInnovation i F ω start s |
      realTimePreStoppingMeasurableSpace s] =ᵐ[independentQuenchedLaw ω start]
      realizedNegAgeDriftCorrection i F ω start s := by
  let P := independentQuenchedLaw ω start
  have hm : realTimePreStoppingMeasurableSpace s ≤
      (inferInstance : MeasurableSpace QuenchedSpace) :=
    realTimePreStoppingMeasurableSpace_le s
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  let _ : SigmaFinite (P.trim hm) := inferInstance
  have hraw := integrable_realizedNextRawInnovation i F ω start hs
  have hneg := integrable_realizedNegAgeDriftCorrection i F ω start hs
  have hmain : realizedNegAgeDriftCorrection i F ω start s =ᵐ[P]
      P[realizedNextRawInnovation i F ω start s |
        realTimePreStoppingMeasurableSpace s] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hm hraw
    · intro A hA hμ
      exact hneg.integrableOn
    · intro A hA hμ
      exact setIntegral_realizedNegAgeDriftCorrection_eq_raw_of_preStopping
        i F ω start hs hA
    · exact (measurable_realizedNegAgeDriftCorrection_preStopping
        i F ω start s).aestronglyMeasurable
  exact hmain.symm

/-- The scalar consequence is deliberately only a corollary of the stronger
measurable test-set identity above. -/
theorem integral_realizedNextRawInnovation_eq_negAgeDriftCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (∫ z, realizedNextRawInnovation i F ω start s z ∂independentQuenchedLaw ω start) =
      ∫ z, realizedNegAgeDriftCorrection i F ω start s z
        ∂independentQuenchedLaw ω start := by
  have h := setIntegral_realizedNegAgeDriftCorrection_eq_raw_of_preStopping
    (A := Set.univ) i F ω start hs (@MeasurableSet.univ QuenchedSpace
      (realTimePreStoppingMeasurableSpace s))
  simpa only [Measure.restrict_univ] using h.symm

end

end SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
