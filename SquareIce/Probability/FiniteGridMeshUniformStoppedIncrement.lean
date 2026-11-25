import SquareIce.Probability.RestartHittingFibre

/-!
# Mesh-uniform small lags at corrected finite-grid hitting times

On each value fibre of the literal corrected finite-grid hitting time, the
future clock lag is independent of the corrected spatial past. Partitioning
the stopped squared clock lag on those fibres therefore removes the finite-sum
cardinality loss, for the walker as well as for the corrector.

This file proves the resulting exact stopped-clock second moment and a
cardinality-free small-lag estimate for the full walker--corrector--drift
increment. The stopping time remains the actual spatial hitting time and the
bounded observable is arbitrary. No uniform all-time modulus, Aldous
condition for every stopping time, path tightness, or FCLT is asserted.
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

private lemma integrable_nat_sq_poisson_meshUniform_aux (δ : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure ((2 : ℝ≥0) * δ)) := by
  rw [ProbabilityTheory.integrable_poissonMeasure_iff]
  apply (SquareIce.summable_nat_sq_mul_rateTwoPoissonWeight (δ : ℝ)).congr
  intro n
  rw [Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
  simp only [SquareIce.rateTwoPoissonWeight, NNReal.coe_mul, NNReal.coe_ofNat]
  ring

private lemma integrable_realizedClockLag_sq_meshUniform_aux
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    Integrable (fun z : QuenchedSpace => ((realizedClockLag s δ z : ℕ) : ℝ) ^ 2)
      (independentQuenchedLaw ω start) := by
  let N := realizedClockLag s δ
  have hN := hasLaw_realizedClockLag ω start s δ
  have hg : AEStronglyMeasurable (fun n : ℕ => (n : ℝ) ^ 2)
      ((independentQuenchedLaw ω start).map N) := by
    rw [hN.map_eq]
    exact (measurable_of_countable _).aestronglyMeasurable
  change Integrable (fun z => (N z : ℝ) ^ 2) (independentQuenchedLaw ω start)
  apply (integrable_map_measure hg hN.aemeasurable).1
  rw [hN.map_eq]
  exact integrable_nat_sq_poisson_meshUniform_aux δ

private lemma exists_mem_finiteGridValues_meshUniform_aux
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (S : ℝ≥0) (grid : Finset ℝ≥0) (z : QuenchedSpace) :
    ∃ s ∈ insert S grid, correctedFiniteGridHittingTime i F ω start A S grid z =
      (s : WithTop ℝ≥0) := by
  classical
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let hits := grid.filter fun s => X s z ∈ A
  by_cases hS : (S : WithTop ℝ≥0) ≤ hits.min
  · exact ⟨S, Finset.mem_insert_self _ _, by
      change min (S : WithTop ℝ≥0) hits.min = (S : WithTop ℝ≥0)
      exact min_eq_left hS⟩
  · have hne : hits.Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.min_empty] at hS
      exact hS le_top
    obtain ⟨s, hsmin⟩ := Finset.min_of_nonempty hne
    have hsmem : s ∈ hits := Finset.mem_of_min hsmin
    have hsgrid : s ∈ grid := (Finset.mem_filter.mp hsmem).1
    refine ⟨s, Finset.mem_insert_of_mem hsgrid, ?_⟩
    have hsS : (s : WithTop ℝ≥0) ≤ (S : WithTop ℝ≥0) := by
      rw [← hsmin]
      exact le_of_not_ge hS
    change min (S : WithTop ℝ≥0) hits.min = (s : WithTop ℝ≥0)
    rw [hsmin]
    exact min_eq_right hsS

private lemma normSq_latticeCoordinate_le_sqNorm_meshUniform_aux (i : Axis)
    (x : Lattice) : Complex.normSq (latticeCoordinate i x) ≤ SquareIce.sqNorm x := by
  fin_cases i
  · simpa [latticeCoordinate, SquareIce.Environment.Torus.displacementCoordinate,
      Complex.normSq_intCast, pow_two] using
      SquareIce.Environment.Torus.sq_cast_displacementCoordinate_le_sqNorm (0 : Axis) x
  · simpa [latticeCoordinate, SquareIce.Environment.Torus.displacementCoordinate,
      Complex.normSq_intCast, pow_two] using
      SquareIce.Environment.Torus.sq_cast_displacementCoordinate_le_sqNorm (1 : Axis) x

private lemma normSq_latticeCoordinate_displacement_sub_le_meshUniform_aux
    (i : Axis) (start : Lattice) (C : ℕ → Choice) {a b : ℕ} (hab : a ≤ b) :
    Complex.normSq (latticeCoordinate i (displacement start C b) -
      latticeCoordinate i (displacement start C a)) ≤ ((b - a : ℕ) : ℝ) ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h := normSq_latticeCoordinate_le_sqNorm_meshUniform_aux i
    (displacement start C (a + d) - displacement start C a)
  have hlag := sqNorm_delayedFullPlane_le start C a d
  have hcoord : latticeCoordinate i (displacement start C (a + d)) -
      latticeCoordinate i (displacement start C a) =
      latticeCoordinate i (displacement start C (a + d) - displacement start C a) := by
    fin_cases i <;> simp [latticeCoordinate]
  rw [hcoord, Nat.add_sub_cancel_left]
  exact h.trans hlag

private lemma normSq_add_add_le_three_meshUniform_aux (a b c : ℂ) :
    Complex.normSq (a + b + c) ≤
      3 * (Complex.normSq a + Complex.normSq b + Complex.normSq c) := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have hnorm : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add_left (norm_add_le a b) _)
  have hsq : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnorm
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖),
    sq_nonneg (‖b‖ - ‖c‖)]

private lemma normSq_integral_subordinate_sub_le_meshUniform_aux
    (clock : JumpClock) (A : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ n, ‖A n‖ ≤ C) {s t : ℝ} (hst : s ≤ t) :
    Complex.normSq ((∫ u in (0 : ℝ)..t, A (clock.count u)) -
      ∫ u in (0 : ℝ)..s, A (clock.count u)) ≤ C ^ 2 * (t - s) ^ 2 := by
  have hI := intervalIntegral.integral_add_adjacent_intervals
    (clock.intervalIntegrable_subordinate A 0 s)
    (clock.intervalIntegrable_subordinate A s t)
  have heq : (∫ u in (0 : ℝ)..t, A (clock.count u)) -
      ∫ u in (0 : ℝ)..s, A (clock.count u) = ∫ u in s..t, A (clock.count u) := by
    rw [← hI]
    abel
  rw [heq, Complex.normSq_eq_norm_sq]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := s) (b := t) (C := C) (fun x _ => hA (clock.count x))
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hnorm
  have hs := (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg hC (sub_nonneg.mpr hst))).2 hnorm
  calc
    _ ≤ (C * (t - s)) ^ 2 := hs
    _ = C ^ 2 * (t - s) ^ 2 := by ring

private lemma normSq_realizedOccupiedPrimitive_sub_le_meshUniform_aux
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) (s δ : ℝ≥0) :
    Complex.normSq
      ((∫ u in (0 : ℝ)..((s + δ : ℝ≥0) : ℝ),
          continuousCorrectedDrift i F ω start z.2 ((realizedJumpClock z.1).count u)) -
        ∫ u in (0 : ℝ)..(s : ℝ),
          continuousCorrectedDrift i F ω start z.2 ((realizedJumpClock z.1).count u)) ≤
      (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2 := by
  have hB : 0 ≤ F.bound := (norm_nonneg _).trans (F.norm_le (translate start ω))
  have h := normSq_integral_subordinate_sub_le_meshUniform_aux (realizedJumpClock z.1)
    (continuousCorrectedDrift i F ω start z.2) (1 + 8 * F.bound)
    (by positivity) (norm_continuousCorrectedDrift_le i F ω start z.2)
    (s := (s : ℝ)) (t := ((s + δ : ℝ≥0) : ℝ))
    (by exact_mod_cast le_add_of_nonneg_right (by exact zero_le))
  simpa only [NNReal.coe_add, add_sub_cancel_left] using h

/-- The squared clock lag from the actual corrected spatial hitting time to
its delayed value has the unconditional rate-two Poisson second moment. The
finite grid and target set do not enter the right-hand side. -/
theorem integral_realizedCount_correctedFiniteGridStoppedLag_sq_eq_rateTwoSecondMoment
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) :
    let τ : QuenchedSpace → WithTop ℝ≥0 := fun z =>
      correctedFiniteGridHittingTime i F ω start A S grid z
    (∫ z : QuenchedSpace,
      ((realizedCount z.1 ((τ z).untopA + δ) - realizedCount z.1 (τ z).untopA : ℕ) : ℝ) ^ 2
      ∂independentQuenchedLaw ω start) = (2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ) := by
  classical
  let τ : QuenchedSpace → WithTop ℝ≥0 := fun z =>
    correctedFiniteGridHittingTime i F ω start A S grid z
  let values : Finset ℝ≥0 := insert S grid
  let fibre : ℝ≥0 → Set QuenchedSpace := fun s => {z | τ z = (s : WithTop ℝ≥0)}
  let fixedSq : ℝ≥0 → QuenchedSpace → ℝ := fun s z =>
    ((realizedClockLag s δ z : ℕ) : ℝ) ^ 2
  let stoppedSq : QuenchedSpace → ℝ := fun z =>
    ((realizedCount z.1 ((τ z).untopA + δ) - realizedCount z.1 (τ z).untopA : ℕ) : ℝ) ^ 2
  have hset (s : ℝ≥0) : MeasurableSet (fibre s) := by
    exact correctedPastSigma_le i F ω start s _
      (measurableSet_correctedFiniteGridHittingTime_eq_past i F ω start A hA S grid s)
  have hInt (s : ℝ≥0) : Integrable (fixedSq s) (independentQuenchedLaw ω start) :=
    integrable_realizedClockLag_sq_meshUniform_aux ω start s δ
  have hpoint (z : QuenchedSpace) : stoppedSq z =
      ∑ s ∈ values, (fibre s).indicator (fixedSq s) z := by
    obtain ⟨s, hs, hτs⟩ := exists_mem_finiteGridValues_meshUniform_aux
      i F ω start A S grid z
    change τ z = (s : WithTop ℝ≥0) at hτs
    have htime : (τ z).untopA = s := by
      rw [hτs, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    have hvalue : stoppedSq z = fixedSq s z := by
      simp only [stoppedSq, fixedSq, realizedClockLag, htime]
    have hsum : (∑ b ∈ values, (fibre b).indicator (fixedSq b) z) =
        (fibre s).indicator (fixedSq s) z := by
      apply Finset.sum_eq_single s
      · intro b hb hbs
        apply Set.indicator_of_notMem
        intro hzb
        apply hbs
        exact WithTop.coe_injective (hzb.symm.trans hτs)
      · intro hsnot
        exact (hsnot hs).elim
    rw [hvalue, hsum, Set.indicator_of_mem (s := fibre s) (a := z) hτs]
  change (∫ z, stoppedSq z ∂independentQuenchedLaw ω start) = _
  calc
    _ = ∫ z, ∑ s ∈ values, (fibre s).indicator (fixedSq s) z
        ∂independentQuenchedLaw ω start := by
      apply integral_congr_ae
      filter_upwards with z
      exact hpoint z
    _ = ∑ s ∈ values, ∫ z, (fibre s).indicator (fixedSq s) z
        ∂independentQuenchedLaw ω start := by
      apply integral_finsetSum
      intro s hs
      exact (hInt s).indicator (hset s)
    _ = ∑ s ∈ values, ∫ z in fibre s, fixedSq s z
        ∂independentQuenchedLaw ω start := by
      apply Finset.sum_congr rfl
      intro s hs
      exact integral_indicator (hset s)
    _ = correctedFiniteGridBridgeClockBudget i F ω start A S grid δ := by
      rfl
    _ = _ := correctedFiniteGridBridgeClockBudget_eq_rateTwoSecondMoment
      i F ω start A hA S grid δ

/-- **Mesh-cardinality-free stopped small-lag estimate.** The actual delayed
increment from the corrected finite-grid spatial hitting time is controlled
by one rate-two Poisson second moment and the deterministic occupied-drift
bound. There is no factor `card (insert S grid)`, no constancy or smallness
assumption on `F`, and no further clock-independence premise. -/
theorem integral_normSq_correctedFiniteGridStoppedIncrement_le_meshUniform
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) :
    (∫ z, Complex.normSq (correctedFiniteGridStoppedIncrement
      i F ω start A S grid δ z) ∂independentQuenchedLaw ω start) ≤
    3 * ((1 + (2 * F.bound) ^ 2) * ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
      (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) := by
  classical
  let τ : QuenchedSpace → WithTop ℝ≥0 := fun z =>
    correctedFiniteGridHittingTime i F ω start A S grid z
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let K : ℝ≥0 → QuenchedSpace → ℂ := realizedCorrectorValue F ω start
  let values : Finset ℝ≥0 := insert S grid
  let fibre : ℝ≥0 → Set QuenchedSpace := fun s => {z | τ z = (s : WithTop ℝ≥0)}
  let fixedSq : ℝ≥0 → QuenchedSpace → ℝ := fun s z =>
    ((realizedClockLag s δ z : ℕ) : ℝ) ^ 2
  let stoppedSq : QuenchedSpace → ℝ := fun z =>
    ((realizedCount z.1 ((τ z).untopA + δ) - realizedCount z.1 (τ z).untopA : ℕ) : ℝ) ^ 2
  have hset (s : ℝ≥0) : MeasurableSet (fibre s) := by
    exact correctedPastSigma_le i F ω start s _
      (measurableSet_correctedFiniteGridHittingTime_eq_past i F ω start A hA S grid s)
  have hInt (s : ℝ≥0) : Integrable (fixedSq s) (independentQuenchedLaw ω start) :=
    integrable_realizedClockLag_sq_meshUniform_aux ω start s δ
  have hpointSum (z : QuenchedSpace) : stoppedSq z =
      ∑ s ∈ values, (fibre s).indicator (fixedSq s) z := by
    obtain ⟨s, hs, hτs⟩ := exists_mem_finiteGridValues_meshUniform_aux
      i F ω start A S grid z
    change τ z = (s : WithTop ℝ≥0) at hτs
    have htime : (τ z).untopA = s := by
      rw [hτs, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    have hvalue : stoppedSq z = fixedSq s z := by
      simp only [stoppedSq, fixedSq, realizedClockLag, htime]
    have hsum : (∑ b ∈ values, (fibre b).indicator (fixedSq b) z) =
        (fibre s).indicator (fixedSq s) z := by
      apply Finset.sum_eq_single s
      · intro b hb hbs
        apply Set.indicator_of_notMem
        intro hzb
        apply hbs
        exact WithTop.coe_injective (hzb.symm.trans hτs)
      · intro hsnot
        exact (hsnot hs).elim
    rw [hvalue, hsum, Set.indicator_of_mem (s := fibre s) (a := z) hτs]
  have hstoppedInt : Integrable stoppedSq (independentQuenchedLaw ω start) := by
    have hsumInt : Integrable (fun z => ∑ s ∈ values, (fibre s).indicator (fixedSq s) z)
        (independentQuenchedLaw ω start) := by
      apply integrable_finsetSum
      intro s hs
      exact (hInt s).indicator (hset s)
    exact hsumInt.congr (ae_of_all _ fun z => (hpointSum z).symm)
  have hclock := integral_realizedCount_correctedFiniteGridStoppedLag_sq_eq_rateTwoSecondMoment
    i F ω start A hA S grid δ
  change (∫ z, stoppedSq z ∂independentQuenchedLaw ω start) =
    (2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ) at hclock
  have hpoint : (fun z => Complex.normSq (correctedFiniteGridStoppedIncrement
      i F ω start A S grid δ z)) ≤ᵐ[independentQuenchedLaw ω start]
      fun z => 3 * ((1 + (2 * F.bound) ^ 2) * stoppedSq z +
        (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) := by
    filter_upwards with z
    obtain ⟨s, hs, hτs⟩ := exists_mem_finiteGridValues_meshUniform_aux
      i F ω start A S grid z
    change τ z = (s : WithTop ℝ≥0) at hτs
    have htime : (τ z).untopA = s := by
      rw [hτs, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    have hdelayed : (τ z + (δ : WithTop ℝ≥0)).untopA = s + δ := by
      rw [hτs, ← WithTop.coe_add, WithTop.untopA_eq_untop WithTop.coe_ne_top,
        WithTop.untop_coe]
    let a : ℂ := latticeCoordinate i (displacement start z.2 (realizedCount z.1 (s + δ))) -
      latticeCoordinate i (displacement start z.2 (realizedCount z.1 s))
    let b : ℂ := K (s + δ) z - K s z
    let c : ℂ :=
      (∫ u in (0 : ℝ)..((s + δ : ℝ≥0) : ℝ),
          continuousCorrectedDrift i F ω start z.2 ((realizedJumpClock z.1).count u)) -
        ∫ u in (0 : ℝ)..(s : ℝ),
          continuousCorrectedDrift i F ω start z.2 ((realizedJumpClock z.1).count u)
    have hdecomp : stoppedValue X (fun z => τ z + (δ : WithTop ℝ≥0)) z -
        stoppedValue X τ z = a + b + (-c) := by
      simp only [stoppedValue, htime, hdelayed]
      dsimp [a, b, c, K, X, realizedCorrectorValue, ClockBridge.realizedCount]
      unfold continuousCorrectedProcess continuousCorrectedState
      ring
    have hsq : stoppedSq z =
        ((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2 := by
      simp only [stoppedSq, htime]
    have ha : Complex.normSq a ≤ stoppedSq z := by
      rw [hsq]
      dsimp [a]
      exact normSq_latticeCoordinate_displacement_sub_le_meshUniform_aux
        i start z.2 (monotone_realizedCount z.1
          (le_add_of_nonneg_right (by exact zero_le)))
    have hb : Complex.normSq b ≤ (2 * F.bound) ^ 2 * stoppedSq z := by
      rw [hsq]
      exact normSq_realizedCorrectorValue_sub_le_clockSq F ω start s δ z
    have hc : Complex.normSq (-c) ≤ (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2 := by
      rw [Complex.normSq_neg]
      exact normSq_realizedOccupiedPrimitive_sub_le_meshUniform_aux
        i F ω start z s δ
    change Complex.normSq (stoppedValue X (fun z => τ z + (δ : WithTop ℝ≥0)) z -
      stoppedValue X τ z) ≤ _
    calc
      _ = Complex.normSq (a + b + (-c)) := congrArg Complex.normSq hdecomp
      _ ≤ 3 * (Complex.normSq a + Complex.normSq b + Complex.normSq (-c)) :=
        normSq_add_add_le_three_meshUniform_aux a b (-c)
      _ ≤ 3 * (stoppedSq z + (2 * F.bound) ^ 2 * stoppedSq z +
          (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) := by
        gcongr
      _ = _ := by ring
  have hrightInt : Integrable (fun z => 3 * ((1 + (2 * F.bound) ^ 2) * stoppedSq z +
      (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2)) (independentQuenchedLaw ω start) :=
    ((hstoppedInt.const_mul (1 + (2 * F.bound) ^ 2)).add
      (integrable_const _)).const_mul 3
  calc
    _ ≤ ∫ z, 3 * ((1 + (2 * F.bound) ^ 2) * stoppedSq z +
        (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) ∂independentQuenchedLaw ω start := by
      exact integral_mono_of_nonneg
        (ae_of_all _ fun z => Complex.normSq_nonneg _) hrightInt hpoint
    _ = 3 * ((1 + (2 * F.bound) ^ 2) *
        (∫ z, stoppedSq z ∂independentQuenchedLaw ω start) +
        (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) := by
      rw [integral_const_mul, integral_add (hstoppedInt.const_mul _)
        (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
    _ = _ := by rw [hclock]

/-- Uniform small-lag control over an arbitrary family of targets and finite
grids. Only a common bound on the observables is required; in particular,
`(insert (S j) (grid j)).card` may be unbounded in `j`. This is a statement
for the specified spatial-hitting increments, not for a supremum over all
stopping times or all paths. -/
theorem eventually_integral_normSq_correctedFiniteGridStoppedIncrement_le_meshUniform_family
    {ι : Type*} (i : Axis) (F : ι → BoundedObservable)
    (ω : Environment) (start : Lattice) (A : ι → Set ℂ)
    (hA : ∀ j, MeasurableSet (A j)) (S : ι → ℝ≥0)
    (grid : ι → Finset ℝ≥0) (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ j, (F j).bound ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, ∀ j,
      (∫ z, Complex.normSq (correctedFiniteGridStoppedIncrement
        i (F j) ω start (A j) (S j) (grid j) δ z)
        ∂independentQuenchedLaw ω start) ≤ ε := by
  let U := fun δ : ℝ≥0 =>
    3 * ((1 + (2 * B) ^ 2) * ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
      (1 + 8 * B) ^ 2 * (δ : ℝ) ^ 2)
  have hU : Tendsto U (𝓝 0) (𝓝 0) := by
    have h := (by fun_prop : Continuous U).tendsto 0
    simpa [U] using h
  have hevent : ∀ᶠ δ : ℝ≥0 in 𝓝 0, U δ < ε :=
    hU.eventually (gt_mem_nhds hε)
  filter_upwards [hevent.filter_mono nhdsWithin_le_nhds] with δ hδ j
  have hFj : 0 ≤ (F j).bound :=
    (norm_nonneg ((F j).toFun (translate start ω))).trans ((F j).norm_le _)
  have hclock : 0 ≤ (2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ) := by positivity
  have hbound : (∫ z, Complex.normSq (correctedFiniteGridStoppedIncrement
      i (F j) ω start (A j) (S j) (grid j) δ z)
      ∂independentQuenchedLaw ω start) ≤ U δ := by
    calc
      _ ≤ 3 * ((1 + (2 * (F j).bound) ^ 2) *
          ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
          (1 + 8 * (F j).bound) ^ 2 * (δ : ℝ) ^ 2) :=
        integral_normSq_correctedFiniteGridStoppedIncrement_le_meshUniform
          i (F j) ω start (A j) (hA j) (S j) (grid j) δ
      _ ≤ U δ := by
        have htwice : 0 ≤ 2 * (F j).bound := by positivity
        have htwice_le : 2 * (F j).bound ≤ 2 * B := by linarith [hF j]
        have hsquare : (2 * (F j).bound) ^ 2 ≤ (2 * B) ^ 2 :=
          (sq_le_sq₀ htwice (by positivity)).2 htwice_le
        have hcorrector : (1 + (2 * (F j).bound) ^ 2) ≤ 1 + (2 * B) ^ 2 := by
          linarith
        have hdrift : (1 + 8 * (F j).bound) ^ 2 ≤ (1 + 8 * B) ^ 2 := by
          apply (sq_le_sq₀ (by positivity) (by positivity)).2
          linarith [hF j]
        dsimp [U]
        gcongr
  exact hbound.trans hδ.le

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
