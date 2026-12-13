import SquareIce.Probability.Martingale.ContinuousCorrectedNaturalTwoTime

/-! # The clock and choice history in real time

At time $t$, on the event of $k$ completed jumps, we retain the first $k$
holding times and choices. On the null set of bad clocks we allow all
ambient measurable events. We work with the original quenched probability.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory
open SquareIce.InfiniteVolume
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

namespace SquareIce.FullPlaneWalk

noncomputable section

lemma realTimeStratumPast_eq_completedJump (k : ℕ) :
    realTimeStratumPast k = completedJumpFiltration k := by
  refine le_antisymm (realTimeStratumPast_le_completedJump k) ?_
  cases k with
  | zero => exact le_rfl
  | succ k =>
    change ((Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
      (Filtration.piLE k (X := fun _ : ℕ => Choice))) ≤ _
    rw [completedJumpPast_eq_comap_prefix, completedJumpPrefix_eq_realTimePastToCompletedPrefix]
    exact ((measurable_realTimePastToCompletedPrefix k).comp
      (Measurable.of_comap_le le_rfl)).comap_le

private lemma measurable_arrival_completed {j k : ℕ} (h : j ≤ k) :
    Measurable[completedJumpFiltration k]
      (SquareIce.PoissonRestart.arrival quenchedGap j) := by
  cases k with
  | zero =>
    have : j = 0 := by omega
    rw [this, show SquareIce.PoissonRestart.arrival quenchedGap 0 = fun _ => 0 by
      funext z; exact poissonArrival_zero z]
    exact measurable_const
  | succ k => exact measurable_quenchedArrival h

lemma realTimePreStoppingMeasurableSpace_mono :
    Monotone realTimePreStoppingMeasurableSpace := by
  intro s t hst A hA
  refine ⟨hA.1, fun k => ?_⟩
  choose B hB hAB using hA.2
  let T (j : ℕ) := SquareIce.PoissonRestart.arrival quenchedGap j
  let E (j : ℕ) := B j ∩ {z | T j z ≤ (s : ℝ)} ∩
    {z | j < k → (s : ℝ) < T (j + 1) z}
  refine ⟨⋃ j, ⋃ (_ : j ≤ k), E j, ?_, ?_⟩
  · rw [realTimeStratumPast_eq_completedJump]
    apply MeasurableSet.iUnion
    intro j
    apply MeasurableSet.iUnion
    intro hj
    have hbj := completedJumpFiltration.mono hj _
      (realTimeStratumPast_le_completedJump j _ (hB j))
    refine (hbj.inter (measurableSet_le (measurable_arrival_completed hj) measurable_const)).inter ?_
    by_cases h : j < k
    · simp only [h, true_implies]
      exact measurableSet_lt measurable_const (measurable_arrival_completed h)
    · simp [h]
  · ext z
    constructor
    · rintro ⟨hz, ht⟩
      let j := (goodJumpClock z.1 ht.2).count (s : ℝ)
      have hj : j ≤ k :=
        ((goodJumpClock z.1 ht.2).monotone_count (NNReal.coe_le_coe.mpr hst)).trans_eq
          (goodJumpClock_count_eq_of_quenchedStraddle z ht.2 ht.1)
      have hm : z ∈ goodRealTimeStratum s j :=
        ⟨mem_quenchedStraddle_count z ht.2 s.coe_nonneg, ht.2⟩
      have hb := ((Set.ext_iff.mp (hAB j) z).mp ⟨hz, hm⟩).1
      exact ⟨mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, ⟨hb, hm.1.1⟩, fun _ => hm.1.2⟩⟩, ht⟩
    · rintro ⟨hz, ht⟩
      obtain ⟨j, hz⟩ := mem_iUnion.mp hz
      obtain ⟨hj, ⟨hb, hl⟩, hr⟩ := mem_iUnion.mp hz
      have h : (s : ℝ) < T (j + 1) z := by
        rcases hj.eq_or_lt with rfl | h
        · exact (NNReal.coe_le_coe.mpr hst).trans_lt ht.1.2
        · exact hr h
      exact ⟨((Set.ext_iff.mp (hAB j) z).mpr ⟨hb, ⟨hl, h⟩, ht.2⟩).1, ht⟩

/-- The observed holding times and choices through each real time. -/
def realTimeWalkFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace QuenchedSpace) where
  seq := realTimePreStoppingMeasurableSpace
  mono' := realTimePreStoppingMeasurableSpace_mono
  le' := realTimePreStoppingMeasurableSpace_le

lemma stronglyMeasurable_realTimeWalk_of_strata {s : ℝ≥0} {f : QuenchedSpace → ℝ}
    (hf : Measurable f) (g : ℕ → QuenchedSpace → ℝ)
    (hg : ∀ k, StronglyMeasurable[realTimeStratumPast k] (g k))
    (he : ∀ k, EqOn f (g k) (goodRealTimeStratum s k)) :
    StronglyMeasurable[realTimeWalkFiltration s] f := by
  apply Measurable.stronglyMeasurable
  intro A hA
  refine ⟨hf hA, fun k => ⟨g k ⁻¹' A, (hg k).measurable hA, ?_⟩⟩
  ext z
  by_cases hz : z ∈ goodRealTimeStratum s k
  · simp [hz, he k hz]
  · simp [hz]

end

end SquareIce.FullPlaneWalk
