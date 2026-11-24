import SquareIce.Probability.FiniteGridBoundedCorrectorSmallLag

/-!
# The first unfrozen bridge after a finite-grid stopping time

Wave 72 bounds the stopped corrector oscillation by the sum of the unconditional
clock-lag energies at every possible grid value.  This module first partitions
on the actual value of the finite-grid hitting time.  On the fibre where that
value is `s`, the corrector contribution is exactly its unfrozen increment from
`s` to `s + δ`.

The resulting integrated bridge budget retains every hitting fibre and every
actual path-dependent corrector increment.  It implies a sharper full stopped
second-moment bound and is itself bounded by Wave 72's cardinality envelope.
No independence or optional strong-Markov property is assumed, and no limit as
the mesh grows is asserted.
-/

open Filter Function MeasurableSpace MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.ArrivalPointProcess
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open ProbabilityTheory

private lemma integrable_nat_sq_poisson_two_mul_bridge_aux (δ : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure ((2 : ℝ≥0) * δ)) := by
  rw [ProbabilityTheory.integrable_poissonMeasure_iff]
  apply (SquareIce.summable_nat_sq_mul_rateTwoPoissonWeight (δ : ℝ)).congr
  intro n
  rw [Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
  simp only [SquareIce.rateTwoPoissonWeight, NNReal.coe_mul, NNReal.coe_ofNat]
  ring

private lemma integral_nat_sq_poisson_two_mul_bridge_aux (δ : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ^ 2 ∂poissonMeasure ((2 : ℝ≥0) * δ)) =
      (2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ) := by
  rw [ProbabilityTheory.integral_poissonMeasure'
    (integrable_nat_sq_poisson_two_mul_bridge_aux δ)]
  calc
    _ = ∑' n : ℕ, (n : ℝ) ^ 2 * SquareIce.rateTwoPoissonWeight (δ : ℝ) n := by
      apply tsum_congr
      intro n
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, SquareIce.rateTwoPoissonWeight,
        smul_eq_mul]
      ring
    _ = _ := SquareIce.tsum_nat_sq_mul_rateTwoPoissonWeight _

private lemma hasLaw_quenchedRealizedCount_lag_bridge_aux
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    HasLaw (fun z : QuenchedSpace =>
      realizedCount z.1 (s + δ) - realizedCount z.1 s)
      (poissonMeasure ((2 : ℝ≥0) * δ)) (independentQuenchedLaw ω start) := by
  have h := hasLaw_quenchedRealizedIncrement_of_canonical ω start s (s + δ)
    (hasLaw_canonical_count_sub s (s + δ) (le_add_of_nonneg_right (by exact zero_le)))
  simpa using h

private lemma integrable_quenchedRealizedCount_lag_sq_bridge_aux
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    Integrable (fun z : QuenchedSpace =>
      ((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2)
      (independentQuenchedLaw ω start) := by
  let N := fun z : QuenchedSpace => realizedCount z.1 (s + δ) - realizedCount z.1 s
  have hN := hasLaw_quenchedRealizedCount_lag_bridge_aux ω start s δ
  have hg : AEStronglyMeasurable (fun n : ℕ => (n : ℝ) ^ 2)
      ((independentQuenchedLaw ω start).map N) := by
    rw [hN.map_eq]
    exact (measurable_of_countable _).aestronglyMeasurable
  change Integrable (fun z => (N z : ℝ) ^ 2) (independentQuenchedLaw ω start)
  apply (integrable_map_measure hg hN.aemeasurable).1
  rw [hN.map_eq]
  exact integrable_nat_sq_poisson_two_mul_bridge_aux δ

private lemma integral_quenchedRealizedCount_lag_sq_bridge_aux
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    (∫ z : QuenchedSpace,
      ((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2
      ∂independentQuenchedLaw ω start) =
      (2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ) := by
  let N := fun z : QuenchedSpace => realizedCount z.1 (s + δ) - realizedCount z.1 s
  have hN := hasLaw_quenchedRealizedCount_lag_bridge_aux ω start s δ
  have hg : AEStronglyMeasurable (fun n : ℕ => (n : ℝ) ^ 2)
      ((independentQuenchedLaw ω start).map N) := by
    rw [hN.map_eq]
    exact (measurable_of_countable _).aestronglyMeasurable
  change (∫ z, (N z : ℝ) ^ 2 ∂independentQuenchedLaw ω start) = _
  calc
    _ = ∫ n : ℕ, (n : ℝ) ^ 2 ∂(independentQuenchedLaw ω start).map N :=
      (integral_map hN.aemeasurable hg).symm
    _ = ∫ n : ℕ, (n : ℝ) ^ 2 ∂poissonMeasure ((2 : ℝ≥0) * δ) := by rw [hN.map_eq]
    _ = _ := integral_nat_sq_poisson_two_mul_bridge_aux δ

private lemma exists_mem_finiteGridValues_bridge_aux
    {Ω : Type*} (X : ℝ≥0 → Ω → ℂ) (A : Set ℂ) (T : ℝ≥0) (grid : Finset ℝ≥0)
    (z : Ω) :
    ∃ s ∈ insert T grid, finiteGridHittingTime X A T grid z = (s : WithTop ℝ≥0) := by
  classical
  let hits := grid.filter fun s => X s z ∈ A
  by_cases hT : (T : WithTop ℝ≥0) ≤ hits.min
  · exact ⟨T, Finset.mem_insert_self _ _, by
      unfold finiteGridHittingTime
      exact min_eq_left hT⟩
  · have hne : hits.Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.min_empty] at hT
      exact hT le_top
    obtain ⟨s, hsmin⟩ := Finset.min_of_nonempty hne
    have hsmem : s ∈ hits := Finset.mem_of_min hsmin
    have hsgrid : s ∈ grid := (Finset.mem_filter.mp hsmem).1
    refine ⟨s, Finset.mem_insert_of_mem hsgrid, ?_⟩
    have hsT : (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := by
      rw [← hsmin]
      exact le_of_not_ge hT
    simp only [finiteGridHittingTime, hits, hsmin]
    exact min_eq_right hsT

/-- The actual corrector increment over the bridge beginning at a proposed
finite-grid hitting value `s`.  Its right endpoint is not frozen at a common
spatial value: both values still depend on the realized path and its counts. -/
noncomputable def correctedFiniteGridBridgeCorrectorIncrement
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (z : QuenchedSpace) : ℂ :=
  realizedCorrectorValue F ω start (s + δ) z - realizedCorrectorValue F ω start s z

/-- Integrated squared realized-clock lag on every finite-grid hitting fibre.
Only the interval beginning at the hitting value contributes on that fibre. -/
noncomputable def correctedFiniteGridBridgeClockBudget
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) : ℝ := by
  classical
  exact ∑ s ∈ insert S grid,
    ∫ z in {z | correctedFiniteGridHittingTime i F ω start A S grid z =
      (s : WithTop ℝ≥0)},
      (((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2)
      ∂independentQuenchedLaw ω start

private lemma measurable_realizedCorrectorValue_bridge_aux
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Measurable (realizedCorrectorValue F ω start s) := by
  exact F.measurable.comp ((measurable_subordinatedEnvironment ω start).comp
    (((measurable_realizedCount s).comp measurable_fst).prodMk measurable_snd))

private lemma integrable_normSq_bridge_aux
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    Integrable (fun z => Complex.normSq
      (correctedFiniteGridBridgeCorrectorIncrement F ω start s δ z))
      (independentQuenchedLaw ω start) := by
  apply Integrable.of_bound
    (Complex.continuous_normSq.measurable.comp
      ((measurable_realizedCorrectorValue_bridge_aux F ω start (s + δ)).sub
        (measurable_realizedCorrectorValue_bridge_aux F ω start s))).aestronglyMeasurable
    ((2 * F.bound) ^ 2)
  filter_upwards with z
  change ‖Complex.normSq (correctedFiniteGridBridgeCorrectorIncrement F ω start s δ z)‖ ≤
    (2 * F.bound) ^ 2
  rw [Real.norm_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
  have hB : 0 ≤ F.bound := (norm_nonneg _).trans (F.norm_le (translate start ω))
  have hnorm : ‖correctedFiniteGridBridgeCorrectorIncrement F ω start s δ z‖ ≤
      2 * F.bound := by
    calc
      _ ≤ ‖realizedCorrectorValue F ω start (s + δ) z‖ +
          ‖realizedCorrectorValue F ω start s z‖ := norm_sub_le _ _
      _ ≤ F.bound + F.bound := add_le_add (F.norm_le _) (F.norm_le _)
      _ = 2 * F.bound := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnorm

/-- **Exact first-bridge partition.** On the fibre where the native finite-grid
hitting time is `s`, the stopped corrector square is precisely the square of
`correctedFiniteGridBridgeCorrectorIncrement F ω start s δ`; all other summands
vanish.  No spatial invariance or count independence is used. -/
theorem normSq_correctedFiniteGridCorrectorIncrement_eq_sum_bridge
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) (z : QuenchedSpace) :
    Complex.normSq (correctedFiniteGridCorrectorIncrement
      i F ω start A S grid δ z) = ∑ s ∈ insert S grid,
      {z | correctedFiniteGridHittingTime i F ω start A S grid z =
        (s : WithTop ℝ≥0)}.indicator (fun z => Complex.normSq
          (correctedFiniteGridBridgeCorrectorIncrement F ω start s δ z)) z := by
  classical
  let τ : QuenchedSpace → WithTop ℝ≥0 := fun z =>
    correctedFiniteGridHittingTime i F ω start A S grid z
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  obtain ⟨s, hs, hτs⟩ := exists_mem_finiteGridValues_bridge_aux X A S grid z
  change τ z = (s : WithTop ℝ≥0) at hτs
  have htime : (τ z).untopA = s := by
    rw [hτs, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hdelayed : (τ z + (δ : WithTop ℝ≥0)).untopA = s + δ := by
    rw [hτs, ← WithTop.coe_add, WithTop.untopA_eq_untop WithTop.coe_ne_top,
      WithTop.untop_coe]
  have hstopped : correctedFiniteGridCorrectorIncrement i F ω start A S grid δ z =
      correctedFiniteGridBridgeCorrectorIncrement F ω start s δ z := by
    simp only [correctedFiniteGridCorrectorIncrement,
      correctedFiniteGridBridgeCorrectorIncrement, stoppedValue]
    change realizedCorrectorValue F ω start (τ z + (δ : WithTop ℝ≥0)).untopA z -
      realizedCorrectorValue F ω start (τ z).untopA z = _
    rw [htime, hdelayed]
  rw [hstopped]
  have hsum : (∑ b ∈ insert S grid,
      {z | correctedFiniteGridHittingTime i F ω start A S grid z =
        (b : WithTop ℝ≥0)}.indicator (fun z => Complex.normSq
          (correctedFiniteGridBridgeCorrectorIncrement F ω start b δ z)) z) =
      {z | correctedFiniteGridHittingTime i F ω start A S grid z =
        (s : WithTop ℝ≥0)}.indicator (fun z => Complex.normSq
          (correctedFiniteGridBridgeCorrectorIncrement F ω start s δ z)) z := by
    apply Finset.sum_eq_single s
    · intro b hb hbs
      have hbτ : z ∉ {z | correctedFiniteGridHittingTime i F ω start A S grid z =
          (b : WithTop ℝ≥0)} := by
        intro hbval
        apply hbs
        exact WithTop.coe_injective (hbval.symm.trans hτs)
      simp only [Set.indicator_of_notMem hbτ]
    · intro hsnot
      exact (hsnot hs).elim
  have hmem : z ∈ {z | correctedFiniteGridHittingTime i F ω start A S grid z =
      (s : WithTop ℝ≥0)} := hτs
  rw [hsum, Set.indicator_of_mem hmem]

/-- **Integrated first-bridge identity.** Each summand is a genuine set
integral on one hitting fibre of the actual unfrozen bridge corrector. -/
theorem integral_normSq_correctedFiniteGridCorrectorIncrement_eq_sum_bridge
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) :
    (∫ z, Complex.normSq (correctedFiniteGridCorrectorIncrement
      i F ω start A S grid δ z) ∂independentQuenchedLaw ω start) =
    ∑ s ∈ insert S grid,
      ∫ z in {z | correctedFiniteGridHittingTime i F ω start A S grid z =
        (s : WithTop ℝ≥0)}, Complex.normSq
          (correctedFiniteGridBridgeCorrectorIncrement F ω start s δ z)
        ∂independentQuenchedLaw ω start := by
  classical
  have hτ := isStoppingTime_correctedFiniteGridHittingTime i F ω start A hA S grid
  have hset (s : ℝ≥0) : MeasurableSet
      {z | correctedFiniteGridHittingTime i F ω start A S grid z =
        (s : WithTop ℝ≥0)} :=
    (correctedNaturalFiltration i F ω start).le s _ (hτ.measurableSet_eq s)
  calc
    _ = ∫ z, ∑ s ∈ insert S grid,
        {z | correctedFiniteGridHittingTime i F ω start A S grid z =
          (s : WithTop ℝ≥0)}.indicator (fun z => Complex.normSq
            (correctedFiniteGridBridgeCorrectorIncrement F ω start s δ z)) z
        ∂independentQuenchedLaw ω start := by
      apply integral_congr_ae
      filter_upwards with z
      exact normSq_correctedFiniteGridCorrectorIncrement_eq_sum_bridge
        i F ω start A S grid δ z
    _ = ∑ s ∈ insert S grid, ∫ z,
        {z | correctedFiniteGridHittingTime i F ω start A S grid z =
          (s : WithTop ℝ≥0)}.indicator (fun z => Complex.normSq
            (correctedFiniteGridBridgeCorrectorIncrement F ω start s δ z)) z
        ∂independentQuenchedLaw ω start := by
      apply integral_finsetSum
      intro s hs
      exact (integrable_normSq_bridge_aux F ω start s δ).indicator (hset s)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      exact integral_indicator (hset s)

/-- The retained fibre-wise clock budget is no larger than the old finite-sum
budget.  Restricting to each hitting fibre is the source of the refinement. -/
theorem correctedFiniteGridBridgeClockBudget_le_card
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) :
    correctedFiniteGridBridgeClockBudget i F ω start A S grid δ ≤
      ((insert S grid).card : ℝ) * ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) := by
  classical
  unfold correctedFiniteGridBridgeClockBudget
  calc
    _ ≤ ∑ s ∈ insert S grid, ∫ z : QuenchedSpace,
        (((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2)
        ∂independentQuenchedLaw ω start := by
      apply Finset.sum_le_sum
      intro s hs
      apply setIntegral_le_integral
        (integrable_quenchedRealizedCount_lag_sq_bridge_aux ω start s δ)
      filter_upwards with z
      exact sq_nonneg _
    _ = ∑ _s ∈ insert S grid, ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) := by
      apply Finset.sum_congr rfl
      intro s hs
      exact integral_quenchedRealizedCount_lag_sq_bridge_aux ω start s δ
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The stopped corrector energy is bounded by its retained first-bridge clock
budget.  The earlier exact identity is not replaced by unconditional lag
expectations, and the actual bound still contains every hitting fibre. -/
theorem integral_normSq_correctedFiniteGridCorrectorIncrement_le_bridgeBudget
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) :
    (∫ z, Complex.normSq (correctedFiniteGridCorrectorIncrement
      i F ω start A S grid δ z) ∂independentQuenchedLaw ω start) ≤
    (2 * F.bound) ^ 2 * correctedFiniteGridBridgeClockBudget
      i F ω start A S grid δ := by
  classical
  have hτ := isStoppingTime_correctedFiniteGridHittingTime i F ω start A hA S grid
  have hset (s : ℝ≥0) : MeasurableSet
      {z | correctedFiniteGridHittingTime i F ω start A S grid z =
        (s : WithTop ℝ≥0)} :=
    (correctedNaturalFiltration i F ω start).le s _ (hτ.measurableSet_eq s)
  rw [integral_normSq_correctedFiniteGridCorrectorIncrement_eq_sum_bridge
    i F ω start A hA S grid δ]
  unfold correctedFiniteGridBridgeClockBudget
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  rw [← integral_const_mul]
  apply setIntegral_mono_on
    (integrable_normSq_bridge_aux F ω start s δ).integrableOn
    (((integrable_quenchedRealizedCount_lag_sq_bridge_aux ω start s δ).const_mul
      ((2 * F.bound) ^ 2)).integrableOn) (hset s)
  intro z hz
  exact normSq_realizedCorrectorValue_sub_le_clockSq F ω start s δ z

/-- **Windowed stopped-increment bound with the first unfrozen bridge retained.**
Unlike Wave 72's closed cardinality envelope, the corrector term is the actual
fibre-wise integrated bridge budget.  The walker and occupied-drift terms keep
their previous explicit constants. -/
theorem integral_normSq_correctedFiniteGridStoppedIncrement_le_bridgeWindow
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) :
    (∫ z, Complex.normSq (correctedFiniteGridStoppedIncrement
      i F ω start A S grid δ z) ∂independentQuenchedLaw ω start) ≤
    3 * (((insert S grid).card : ℝ) * ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
      (2 * F.bound) ^ 2 * correctedFiniteGridBridgeClockBudget
        i F ω start A S grid δ + (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) := by
  calc
    _ ≤ 3 * (((insert S grid).card : ℝ) * ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
        (∫ z, Complex.normSq (correctedFiniteGridCorrectorIncrement
          i F ω start A S grid δ z) ∂independentQuenchedLaw ω start) +
        (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) :=
      integral_normSq_correctedFiniteGridStoppedIncrement_le
        i F ω start A hA S grid δ
    _ ≤ _ := by
      gcongr
      exact integral_normSq_correctedFiniteGridCorrectorIncrement_le_bridgeBudget
        i F ω start A hA S grid δ

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
