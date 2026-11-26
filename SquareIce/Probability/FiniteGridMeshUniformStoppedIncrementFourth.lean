/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.FiniteGridMeshUniformStoppedIncrement
import SquareIce.Probability.QuenchedJ1AnnealedEndpointFourth

set_option maxHeartbeats 1000000

/-!
# Mesh-uniform fourth moments for small stopped lags

At a literal corrected finite-grid spatial hitting time, the future clock lag
is independent of the corrected spatial past on every value fibre.  This file
upgrades the existing second-moment calculation to the exact fourth moment and
uses it for a lag-sensitive fourth-moment bound on the full corrected
walker--corrector--drift increment.  The target, finite grid and observable
are arbitrary, and no grid-cardinality factor occurs.

The stopped times belong to the corrected-natural filtration.  The estimate
is only for these finite-grid spatial hitting windows, not for arbitrary
optional times, a simultaneous path maximum, Aldous tightness or a corrector
removal theorem.
-/

open Filter Finset Function MeasurableSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.FixedTimePoisson

/-- The exact fourth moment of a rate-two Poisson count over a lag. -/
noncomputable def rateTwoLagFourthMoment (δ : ℝ≥0) : ℝ :=
  (2 * (δ : ℝ)) ^ 4 + 6 * (2 * (δ : ℝ)) ^ 3 +
    7 * (2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)

private lemma integrable_nat_fourth_poisson_meshFourth (δ : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ) ^ 4) (poissonMeasure ((2 : ℝ≥0) * δ)) := by
  have hrate : (2 : ℝ≥0) * δ = clockRate (δ : ℝ) δ.2 := by
    ext
    rfl
  rw [hrate]
  exact integrable_nat_fourth_clock (δ : ℝ) δ.2

/-- Exact fourth moment of a fixed-start realized clock lag. -/
theorem integral_realizedClockLag_fourth
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    (∫ z : QuenchedSpace, ((realizedClockLag s δ z : ℕ) : ℝ) ^ 4
      ∂independentQuenchedLaw ω start) = rateTwoLagFourthMoment δ := by
  have hN := hasLaw_realizedClockLag ω start s δ
  calc
    _ = ∫ n : ℕ, (n : ℝ) ^ 4 ∂poissonMeasure ((2 : ℝ≥0) * δ) := by
      exact hN.integral_comp
        (measurable_of_countable (fun n : ℕ => (n : ℝ) ^ 4)).aestronglyMeasurable
    _ = ∫ n : ℕ, (n : ℝ) ^ 4 ∂Po(clockRate (δ : ℝ) δ.2) := by
      congr 2
    _ = _ := by
      simpa only [rateTwoLagFourthMoment] using
        (integral_nat_fourth_clock (δ : ℝ) δ.2)

private lemma integrable_realizedClockLag_fourth_meshFourth
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    Integrable (fun z : QuenchedSpace => ((realizedClockLag s δ z : ℕ) : ℝ) ^ 4)
      (independentQuenchedLaw ω start) := by
  let hN := hasLaw_realizedClockLag ω start s δ
  have hg : AEStronglyMeasurable (fun n : ℕ => (n : ℝ) ^ 4)
      ((independentQuenchedLaw ω start).map (realizedClockLag s δ)) := by
    rw [hN.map_eq]
    exact (measurable_of_countable _).aestronglyMeasurable
  change Integrable (fun z => ((realizedClockLag s δ z : ℕ) : ℝ) ^ 4)
    (independentQuenchedLaw ω start)
  apply (integrable_map_measure hg hN.aemeasurable).1
  rw [hN.map_eq]
  exact integrable_nat_fourth_poisson_meshFourth δ

/-- Independence evaluates the fourth lag moment on any event in the actual
corrected spatial past. -/
theorem setIntegral_realizedClockLag_fourth_of_correctedPast
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (E : Set QuenchedSpace)
    (hE : MeasurableSet[correctedPastSigma i F ω start s] E) :
    (∫ z in E, ((realizedClockLag s δ z : ℕ) : ℝ) ^ 4
      ∂independentQuenchedLaw ω start) =
      (independentQuenchedLaw ω start).real E * rateTwoLagFourthMoment δ := by
  have hInd : Indep (correctedPastSigma i F ω start s)
      (MeasurableSpace.comap (realizedClockLag s δ) inferInstance)
      (independentQuenchedLaw ω start) := by
    exact (IndepFun_iff_Indep (correctedPastPath i F ω start s) (realizedClockLag s δ)
      (independentQuenchedLaw ω start)).mp
      (indepFun_correctedPastPath_realizedClockLag i F ω start s δ)
  calc
    _ = (independentQuenchedLaw ω start).real E *
        ∫ z : QuenchedSpace, ((realizedClockLag s δ z : ℕ) : ℝ) ^ 4
          ∂independentQuenchedLaw ω start := by
      exact Indep.setIntegral_eq_mul (correctedPastSigma_le i F ω start s) hInd
        (measurable_realizedClockLag s δ).aemeasurable hE
        (measurable_of_countable (fun n : ℕ => (n : ℝ) ^ 4)).aestronglyMeasurable
    _ = _ := by rw [integral_realizedClockLag_fourth]

/-- Exact fourth moment on each literal finite-grid hitting fibre. -/
theorem setIntegral_realizedClockLag_fourth_correctedFiniteGridHittingFibre
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0)
    (s δ : ℝ≥0) :
    (∫ z in {z | correctedFiniteGridHittingTime i F ω start A S grid z =
        (s : WithTop ℝ≥0)}, ((realizedClockLag s δ z : ℕ) : ℝ) ^ 4
      ∂independentQuenchedLaw ω start) =
      (independentQuenchedLaw ω start).real
        {z | correctedFiniteGridHittingTime i F ω start A S grid z =
          (s : WithTop ℝ≥0)} * rateTwoLagFourthMoment δ := by
  exact setIntegral_realizedClockLag_fourth_of_correctedPast i F ω start s δ _
    (measurableSet_correctedFiniteGridHittingTime_eq_past i F ω start A hA S grid s)

private lemma exists_mem_finiteGridValues_meshFourth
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

private lemma stoppedLag_fourth_data
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) :
    let τ : QuenchedSpace → WithTop ℝ≥0 := fun z =>
      correctedFiniteGridHittingTime i F ω start A S grid z
    Integrable (fun z : QuenchedSpace =>
      ((realizedCount z.1 ((τ z).untopA + δ) - realizedCount z.1 (τ z).untopA : ℕ) : ℝ) ^ 4)
      (independentQuenchedLaw ω start) ∧
    (∫ z : QuenchedSpace,
      ((realizedCount z.1 ((τ z).untopA + δ) - realizedCount z.1 (τ z).untopA : ℕ) : ℝ) ^ 4
      ∂independentQuenchedLaw ω start) = rateTwoLagFourthMoment δ := by
  classical
  let τ : QuenchedSpace → WithTop ℝ≥0 := fun z =>
    correctedFiniteGridHittingTime i F ω start A S grid z
  let values : Finset ℝ≥0 := insert S grid
  let fibre : ℝ≥0 → Set QuenchedSpace := fun s => {z | τ z = (s : WithTop ℝ≥0)}
  let fixedFourth : ℝ≥0 → QuenchedSpace → ℝ := fun s z =>
    ((realizedClockLag s δ z : ℕ) : ℝ) ^ 4
  let stoppedFourth : QuenchedSpace → ℝ := fun z =>
    ((realizedCount z.1 ((τ z).untopA + δ) - realizedCount z.1 (τ z).untopA : ℕ) : ℝ) ^ 4
  have hset (s : ℝ≥0) : MeasurableSet (fibre s) := by
    exact correctedPastSigma_le i F ω start s _
      (measurableSet_correctedFiniteGridHittingTime_eq_past i F ω start A hA S grid s)
  have hInt (s : ℝ≥0) : Integrable (fixedFourth s) (independentQuenchedLaw ω start) := by
    exact integrable_realizedClockLag_fourth_meshFourth ω start s δ
  have hpoint (z : QuenchedSpace) : stoppedFourth z =
      ∑ s ∈ values, (fibre s).indicator (fixedFourth s) z := by
    obtain ⟨s, hs, hτs⟩ := exists_mem_finiteGridValues_meshFourth
      i F ω start A S grid z
    change τ z = (s : WithTop ℝ≥0) at hτs
    have htime : (τ z).untopA = s := by
      rw [hτs, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    have hvalue : stoppedFourth z = fixedFourth s z := by
      simp only [stoppedFourth, fixedFourth, realizedClockLag, htime]
    have hsum : (∑ b ∈ values, (fibre b).indicator (fixedFourth b) z) =
        (fibre s).indicator (fixedFourth s) z := by
      apply Finset.sum_eq_single s
      · intro b hb hbs
        apply Set.indicator_of_notMem
        intro hzb
        apply hbs
        exact WithTop.coe_injective (hzb.symm.trans hτs)
      · intro hsnot
        exact (hsnot hs).elim
    rw [hvalue, hsum, Set.indicator_of_mem (s := fibre s) (a := z) hτs]
  have hmass : ∑ s ∈ values, (independentQuenchedLaw ω start).real (fibre s) = 1 := by
    have hsum := correctedFiniteGridBridgeClockBudget_eq_sum_hittingMass_mul
      i F ω start A hA S grid 1
    rw [correctedFiniteGridBridgeClockBudget_eq_rateTwoSecondMoment
      i F ω start A hA] at hsum
    have hmuleq : (∑ s ∈ values,
        (independentQuenchedLaw ω start).real (fibre s)) * 6 = 6 := by
      calc
        _ = ∑ s ∈ values, (independentQuenchedLaw ω start).real (fibre s) *
            ((2 * ((1 : ℝ≥0) : ℝ)) ^ 2 + 2 * ((1 : ℝ≥0) : ℝ)) := by
          rw [Finset.sum_mul]
          norm_num
        _ = (2 * ((1 : ℝ≥0) : ℝ)) ^ 2 + 2 * ((1 : ℝ≥0) : ℝ) := by
          simpa only [values, fibre, τ] using hsum.symm
        _ = 6 := by norm_num
    nlinarith
  refine ⟨?_, ?_⟩
  · have hsumInt : Integrable (fun z => ∑ s ∈ values, (fibre s).indicator (fixedFourth s) z)
        (independentQuenchedLaw ω start) := by
      apply integrable_finsetSum
      intro s hs
      exact (hInt s).indicator (hset s)
    exact hsumInt.congr (ae_of_all _ fun z => (hpoint z).symm)
  change (∫ z, stoppedFourth z ∂independentQuenchedLaw ω start) = _
  calc
    _ = ∫ z, ∑ s ∈ values, (fibre s).indicator (fixedFourth s) z
        ∂independentQuenchedLaw ω start := by
      apply integral_congr_ae
      filter_upwards with z
      exact hpoint z
    _ = ∑ s ∈ values, ∫ z, (fibre s).indicator (fixedFourth s) z
        ∂independentQuenchedLaw ω start := by
      apply integral_finsetSum
      intro s hs
      exact (hInt s).indicator (hset s)
    _ = ∑ s ∈ values, ∫ z in fibre s, fixedFourth s z
        ∂independentQuenchedLaw ω start := by
      apply Finset.sum_congr rfl
      intro s hs
      exact integral_indicator (hset s)
    _ = ∑ s ∈ values, (independentQuenchedLaw ω start).real (fibre s) *
        rateTwoLagFourthMoment δ := by
      apply Finset.sum_congr rfl
      intro s hs
      exact setIntegral_realizedClockLag_fourth_correctedFiniteGridHittingFibre
        i F ω start A hA S grid s δ
    _ = rateTwoLagFourthMoment δ := by
      rw [← Finset.sum_mul, hmass, one_mul]

private lemma normSq_latticeCoordinate_le_sqNorm_meshFourth (i : Axis)
    (x : Lattice) : Complex.normSq (latticeCoordinate i x) ≤ SquareIce.sqNorm x := by
  fin_cases i
  · simpa [latticeCoordinate, SquareIce.Environment.Torus.displacementCoordinate,
      Complex.normSq_intCast, pow_two] using
      SquareIce.Environment.Torus.sq_cast_displacementCoordinate_le_sqNorm (0 : Axis) x
  · simpa [latticeCoordinate, SquareIce.Environment.Torus.displacementCoordinate,
      Complex.normSq_intCast, pow_two] using
      SquareIce.Environment.Torus.sq_cast_displacementCoordinate_le_sqNorm (1 : Axis) x

private lemma normSq_latticeCoordinate_displacement_sub_le_meshFourth
    (i : Axis) (start : Lattice) (C : ℕ → Choice) {a b : ℕ} (hab : a ≤ b) :
    Complex.normSq (latticeCoordinate i (displacement start C b) -
      latticeCoordinate i (displacement start C a)) ≤ ((b - a : ℕ) : ℝ) ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h := normSq_latticeCoordinate_le_sqNorm_meshFourth i
    (displacement start C (a + d) - displacement start C a)
  have hlag := sqNorm_delayedFullPlane_le start C a d
  have hcoord : latticeCoordinate i (displacement start C (a + d) - displacement start C a) =
      latticeCoordinate i (displacement start C (a + d)) -
        latticeCoordinate i (displacement start C a) := by
    fin_cases i <;> simp [latticeCoordinate]
  rw [← hcoord, Nat.add_sub_cancel_left]
  exact h.trans hlag

private lemma normSq_add_add_le_three_meshFourth (a b c : ℂ) :
    Complex.normSq (a + b + c) ≤
      3 * (Complex.normSq a + Complex.normSq b + Complex.normSq c) := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have hnorm : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add_left (norm_add_le a b) _)
  have hsq : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnorm
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]

private lemma norm_fourth_add_add_le_meshFourth (a b c : ℂ) :
    ‖a + b + c‖ ^ 4 ≤ 27 * (‖a‖ ^ 4 + ‖b‖ ^ 4 + ‖c‖ ^ 4) := by
  have h := normSq_add_add_le_three_meshFourth a b c
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  have hpow := pow_le_pow_left₀ (sq_nonneg ‖a + b + c‖) h 2
  calc
    ‖a + b + c‖ ^ 4 = (‖a + b + c‖ ^ 2) ^ 2 := by ring
    _ ≤ (3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2)) ^ 2 := hpow
    _ ≤ 27 * (‖a‖ ^ 4 + ‖b‖ ^ 4 + ‖c‖ ^ 4) := by
      nlinarith [sq_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2),
        sq_nonneg (‖a‖ ^ 2 - ‖c‖ ^ 2), sq_nonneg (‖b‖ ^ 2 - ‖c‖ ^ 2)]

private lemma normSq_integral_subordinate_sub_le_meshFourth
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

private lemma normSq_realizedOccupiedPrimitive_sub_le_meshFourth
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) (s δ : ℝ≥0) :
    Complex.normSq
      ((∫ u in (0 : ℝ)..((s + δ : ℝ≥0) : ℝ),
          continuousCorrectedDrift i F ω start z.2 ((realizedJumpClock z.1).count u)) -
        ∫ u in (0 : ℝ)..(s : ℝ),
          continuousCorrectedDrift i F ω start z.2 ((realizedJumpClock z.1).count u)) ≤
      (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2 := by
  have hB : 0 ≤ F.bound := (norm_nonneg _).trans (F.norm_le (translate start ω))
  have h := normSq_integral_subordinate_sub_le_meshFourth (realizedJumpClock z.1)
    (continuousCorrectedDrift i F ω start z.2) (1 + 8 * F.bound)
    (by positivity) (norm_continuousCorrectedDrift_le i F ω start z.2)
    (s := (s : ℝ)) (t := ((s + δ : ℝ≥0) : ℝ))
    (by exact_mod_cast le_add_of_nonneg_right (by exact zero_le))
  simpa only [NNReal.coe_add, add_sub_cancel_left] using h

/-- The mesh-uniform fourth-moment lag envelope.  Its leading small-lag term is
linear in `δ`; the remaining term is quartic. -/
noncomputable def correctedFiniteGridStoppedFourthBudget
    (F : BoundedObservable) (δ : ℝ≥0) : ℝ :=
  27 * ((1 + (2 * F.bound) ^ 4) * rateTwoLagFourthMoment δ +
    (1 + 8 * F.bound) ^ 4 * (δ : ℝ) ^ 4)

/-- **Mesh-cardinality-free stopped fourth-moment small-lag estimate.**  The
walker, corrector and occupied-current drift are all retained.  The exact
future-clock law on each literal hitting fibre supplies the rate-two fourth
moment, without any independence assumption on the spatial increments. -/
theorem integral_norm_correctedFiniteGridStoppedIncrement_fourth_le_meshUniform
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) :
    (∫ z, ‖correctedFiniteGridStoppedIncrement
      i F ω start A S grid δ z‖ ^ 4 ∂independentQuenchedLaw ω start) ≤
      correctedFiniteGridStoppedFourthBudget F δ := by
  classical
  let τ : QuenchedSpace → WithTop ℝ≥0 := fun z =>
    correctedFiniteGridHittingTime i F ω start A S grid z
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let K : ℝ≥0 → QuenchedSpace → ℂ := realizedCorrectorValue F ω start
  let stoppedFourth : QuenchedSpace → ℝ := fun z =>
    ((realizedCount z.1 ((τ z).untopA + δ) - realizedCount z.1 (τ z).untopA : ℕ) : ℝ) ^ 4
  have hstoppedInt : Integrable stoppedFourth (independentQuenchedLaw ω start) := by
    exact (stoppedLag_fourth_data i F ω start A hA S grid δ).1
  have hclock : (∫ z, stoppedFourth z ∂independentQuenchedLaw ω start) =
      rateTwoLagFourthMoment δ := by
    exact (stoppedLag_fourth_data i F ω start A hA S grid δ).2
  have hpoint : (fun z => ‖correctedFiniteGridStoppedIncrement
      i F ω start A S grid δ z‖ ^ 4) ≤ᵐ[independentQuenchedLaw ω start]
      fun z => 27 * ((1 + (2 * F.bound) ^ 4) * stoppedFourth z +
        (1 + 8 * F.bound) ^ 4 * (δ : ℝ) ^ 4) := by
    filter_upwards with z
    obtain ⟨s, hs, hτs⟩ := exists_mem_finiteGridValues_meshFourth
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
    change ‖stoppedValue X (fun z => τ z + (δ : WithTop ℝ≥0)) z -
      stoppedValue X τ z‖ ^ 4 ≤ _
    have hstopped : stoppedFourth z =
        ((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 4 := by
      simp only [stoppedFourth, htime]
    have ha2 : Complex.normSq a ≤
        ((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2 := by
      dsimp [a]
      exact normSq_latticeCoordinate_displacement_sub_le_meshFourth
        i start z.2 (monotone_realizedCount z.1
          (le_add_of_nonneg_right (by exact zero_le)))
    have ha : ‖a‖ ^ 4 ≤ stoppedFourth z := by
      calc
        ‖a‖ ^ 4 = (Complex.normSq a) ^ 2 := by
          rw [Complex.normSq_eq_norm_sq]
          ring
        _ ≤ (((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (Complex.normSq_nonneg _) ha2 2
        _ = stoppedFourth z := by rw [hstopped]; ring
    have hb2 : Complex.normSq b ≤ (2 * F.bound) ^ 2 *
        ((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2 := by
      exact normSq_realizedCorrectorValue_sub_le_clockSq F ω start s δ z
    have hb : ‖b‖ ^ 4 ≤ (2 * F.bound) ^ 4 * stoppedFourth z := by
      calc
        ‖b‖ ^ 4 = (Complex.normSq b) ^ 2 := by
          rw [Complex.normSq_eq_norm_sq]
          ring
        _ ≤ ((2 * F.bound) ^ 2 *
            ((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (Complex.normSq_nonneg _) hb2 2
        _ = (2 * F.bound) ^ 4 * stoppedFourth z := by rw [hstopped]; ring
    have hc2 : Complex.normSq c ≤ (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2 := by
      exact normSq_realizedOccupiedPrimitive_sub_le_meshFourth
        i F ω start z s δ
    have hc : ‖-c‖ ^ 4 ≤ (1 + 8 * F.bound) ^ 4 * (δ : ℝ) ^ 4 := by
      calc
        ‖-c‖ ^ 4 = (Complex.normSq c) ^ 2 := by
          rw [norm_neg, Complex.normSq_eq_norm_sq]
          ring
        _ ≤ ((1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (Complex.normSq_nonneg _) hc2 2
        _ = (1 + 8 * F.bound) ^ 4 * (δ : ℝ) ^ 4 := by ring
    calc
      _ = ‖a + b + (-c)‖ ^ 4 := congrArg (fun v : ℂ => ‖v‖ ^ 4) hdecomp
      _ ≤ 27 * (‖a‖ ^ 4 + ‖b‖ ^ 4 + ‖-c‖ ^ 4) :=
        norm_fourth_add_add_le_meshFourth a b (-c)
      _ ≤ 27 * (stoppedFourth z + (2 * F.bound) ^ 4 * stoppedFourth z +
          (1 + 8 * F.bound) ^ 4 * (δ : ℝ) ^ 4) := by gcongr
      _ = _ := by ring
  have hrightInt : Integrable (fun z => 27 *
      ((1 + (2 * F.bound) ^ 4) * stoppedFourth z +
        (1 + 8 * F.bound) ^ 4 * (δ : ℝ) ^ 4))
      (independentQuenchedLaw ω start) :=
    ((hstoppedInt.const_mul (1 + (2 * F.bound) ^ 4)).add
      (integrable_const _)).const_mul 27
  calc
    _ ≤ ∫ z, 27 * ((1 + (2 * F.bound) ^ 4) * stoppedFourth z +
        (1 + 8 * F.bound) ^ 4 * (δ : ℝ) ^ 4) ∂independentQuenchedLaw ω start := by
      exact integral_mono_of_nonneg
        (ae_of_all _ fun z => pow_nonneg (norm_nonneg _) 4) hrightInt hpoint
    _ = 27 * ((1 + (2 * F.bound) ^ 4) *
        (∫ z, stoppedFourth z ∂independentQuenchedLaw ω start) +
        (1 + 8 * F.bound) ^ 4 * (δ : ℝ) ^ 4) := by
      rw [integral_const_mul, integral_add (hstoppedInt.const_mul _)
        (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
    _ = correctedFiniteGridStoppedFourthBudget F δ := by
      rw [hclock]
      rfl

/-- For a lag of at most one, the exact Poisson polynomial has the explicit
linear bound `94 * δ`. -/
theorem rateTwoLagFourthMoment_le_ninety_four_mul_of_le_one
    {δ : ℝ≥0} (hδ : δ ≤ 1) :
    rateTwoLagFourthMoment δ ≤ 94 * (δ : ℝ) := by
  have hd : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ
  have hd0 : (0 : ℝ) ≤ δ := δ.2
  have hrem : 0 ≤ (δ : ℝ) * (1 - (δ : ℝ)) :=
    mul_nonneg hd0 (sub_nonneg.mpr hd)
  have hrem2 : 0 ≤ (δ : ℝ) ^ 2 * (1 - (δ : ℝ)) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hd)
  have hrem3 : 0 ≤ (δ : ℝ) ^ 3 * (1 - (δ : ℝ)) :=
    mul_nonneg (pow_nonneg hd0 3) (sub_nonneg.mpr hd)
  have h2 : (δ : ℝ) ^ 2 ≤ δ := by nlinarith
  have h3 : (δ : ℝ) ^ 3 ≤ (δ : ℝ) ^ 2 := by nlinarith
  have h4 : (δ : ℝ) ^ 4 ≤ (δ : ℝ) ^ 3 := by nlinarith
  unfold rateTwoLagFourthMoment
  nlinarith

/-- The full fourth-moment lag budget is therefore linear for every
`sufficiently small` lag, with constants depending only on the observable. -/
theorem correctedFiniteGridStoppedFourthBudget_le_linear_of_le_one
    (F : BoundedObservable) {δ : ℝ≥0} (hδ : δ ≤ 1) :
    correctedFiniteGridStoppedFourthBudget F δ ≤
      27 * ((1 + (2 * F.bound) ^ 4) * 94 +
        (1 + 8 * F.bound) ^ 4) * (δ : ℝ) := by
  have hclock := rateTwoLagFourthMoment_le_ninety_four_mul_of_le_one hδ
  have hd : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ
  have hd0 : (0 : ℝ) ≤ δ := δ.2
  have h4 : (δ : ℝ) ^ 4 ≤ δ := by
    have hrem : 0 ≤ (δ : ℝ) * (1 - (δ : ℝ)) :=
      mul_nonneg hd0 (sub_nonneg.mpr hd)
    have hrem3 : 0 ≤ (δ : ℝ) ^ 3 * (1 - (δ : ℝ)) :=
      mul_nonneg (pow_nonneg hd0 3) (sub_nonneg.mpr hd)
    nlinarith
  unfold correctedFiniteGridStoppedFourthBudget
  calc
    _ ≤ 27 * ((1 + (2 * F.bound) ^ 4) * (94 * (δ : ℝ)) +
        (1 + 8 * F.bound) ^ 4 * (δ : ℝ)) := by gcongr
    _ = _ := by ring

/-- The explicit fourth-moment envelope tends to zero with the lag. -/
theorem tendsto_correctedFiniteGridStoppedFourthBudget (F : BoundedObservable) :
    Tendsto (correctedFiniteGridStoppedFourthBudget F) (𝓝 0) (𝓝 0) := by
  have h : Continuous (correctedFiniteGridStoppedFourthBudget F) := by
    unfold correctedFiniteGridStoppedFourthBudget rateTwoLagFourthMoment
    fun_prop
  simpa [correctedFiniteGridStoppedFourthBudget, rateTwoLagFourthMoment] using h.tendsto 0

/-- Every fixed observable and finite-grid hitting family has eventually
arbitrarily small stopped fourth moment, with the same explicit budget as the
pointwise-in-lag theorem. -/
theorem eventually_integral_norm_correctedFiniteGridStoppedIncrement_fourth_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0,
      (∫ z, ‖correctedFiniteGridStoppedIncrement
        i F ω start A S grid δ z‖ ^ 4 ∂independentQuenchedLaw ω start) ≤ ε := by
  have hevent : ∀ᶠ δ : ℝ≥0 in 𝓝 0,
      correctedFiniteGridStoppedFourthBudget F δ < ε :=
    (tendsto_correctedFiniteGridStoppedFourthBudget F).eventually (gt_mem_nhds hε)
  filter_upwards [hevent.filter_mono nhdsWithin_le_nhds] with δ hδ
  exact (integral_norm_correctedFiniteGridStoppedIncrement_fourth_le_meshUniform
    i F ω start A hA S grid δ).trans hδ.le

/-- Exact stopped fourth clock moment.  Summing the fourth moments on all
literal hitting fibres removes every cardinality factor. -/
theorem integral_realizedCount_correctedFiniteGridStoppedLag_fourth_eq
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) :
    let τ : QuenchedSpace → WithTop ℝ≥0 := fun z =>
      correctedFiniteGridHittingTime i F ω start A S grid z
    (∫ z : QuenchedSpace,
      ((realizedCount z.1 ((τ z).untopA + δ) - realizedCount z.1 (τ z).untopA : ℕ) : ℝ) ^ 4
      ∂independentQuenchedLaw ω start) = rateTwoLagFourthMoment δ :=
  (stoppedLag_fourth_data i F ω start A hA S grid δ).2

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
