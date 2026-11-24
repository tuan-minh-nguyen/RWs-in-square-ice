import SquareIce.Probability.FiniteGridCorrectedStopping
import SquareIce.Probability.CanonicalNaturalFiltration
import SquareIce.Probability.CanonicalDisjointIntervalLaw
import SquareIce.Probability.FullPlaneDelayedMoments

/-!
# Finite-grid small-lag clock and corrector bounds

For a finite-valued time `τ`, the square of the realized clock lag is dominated
by the sum of the deterministic-lag count squares at all possible values of
`τ`. Fixed-time Poisson second moments therefore give a bound depending on
the number of possible values, without asserting optional strong Markov
stationarity.

Applied to the actual continuous corrected path and its finite-grid hitting
time, this separates the walker displacement, the bounded-observable corrector,
and the occupied drift. The drift contributes an explicit `O(δ²)` term and
the clock contributes an explicit `O_grid(δ)` term. The corrector oscillation
is retained literally. A constant-corrector specialization consequently has
an explicitly vanishing finite-grid bound. No mesh-uniform bound, general
Aldous condition, tightness, bracket convergence or QIP assertion is made.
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

private lemma integrable_nat_sq_poisson_two_mul (δ : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure ((2 : ℝ≥0) * δ)) := by
  rw [ProbabilityTheory.integrable_poissonMeasure_iff]
  apply (SquareIce.summable_nat_sq_mul_rateTwoPoissonWeight (δ : ℝ)).congr
  intro n
  rw [Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
  simp only [SquareIce.rateTwoPoissonWeight, NNReal.coe_mul, NNReal.coe_ofNat,
    ]
  ring

private lemma integral_nat_sq_poisson_two_mul (δ : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ^ 2 ∂poissonMeasure ((2 : ℝ≥0) * δ)) =
      (2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ) := by
  rw [ProbabilityTheory.integral_poissonMeasure' (integrable_nat_sq_poisson_two_mul δ)]
  calc
    _ = ∑' n : ℕ, (n : ℝ) ^ 2 * SquareIce.rateTwoPoissonWeight (δ : ℝ) n := by
      apply tsum_congr
      intro n
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, SquareIce.rateTwoPoissonWeight,
        smul_eq_mul]
      ring
    _ = _ := SquareIce.tsum_nat_sq_mul_rateTwoPoissonWeight _

private lemma hasLaw_quenchedRealizedCount_lag
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    HasLaw (fun z : QuenchedSpace =>
      realizedCount z.1 (s + δ) - realizedCount z.1 s)
      (poissonMeasure ((2 : ℝ≥0) * δ)) (independentQuenchedLaw ω start) := by
  have h := hasLaw_quenchedRealizedIncrement_of_canonical ω start s (s + δ)
    (hasLaw_canonical_count_sub s (s + δ) (le_add_of_nonneg_right (by exact zero_le)))
  simpa using h

private lemma integrable_quenchedRealizedCount_lag_sq
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    Integrable (fun z : QuenchedSpace =>
      ((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2)
      (independentQuenchedLaw ω start) := by
  let N := fun z : QuenchedSpace => realizedCount z.1 (s + δ) - realizedCount z.1 s
  have hN := hasLaw_quenchedRealizedCount_lag ω start s δ
  have hg : AEStronglyMeasurable (fun n : ℕ => (n : ℝ) ^ 2)
      ((independentQuenchedLaw ω start).map N) := by
    rw [hN.map_eq]
    exact (measurable_of_countable _).aestronglyMeasurable
  change Integrable (fun z => (N z : ℝ) ^ 2) (independentQuenchedLaw ω start)
  apply (integrable_map_measure hg hN.aemeasurable).1
  rw [hN.map_eq]
  exact integrable_nat_sq_poisson_two_mul δ

private lemma integral_quenchedRealizedCount_lag_sq
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    (∫ z : QuenchedSpace,
      ((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2
      ∂independentQuenchedLaw ω start) =
      (2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ) := by
  let N := fun z : QuenchedSpace => realizedCount z.1 (s + δ) - realizedCount z.1 s
  have hN := hasLaw_quenchedRealizedCount_lag ω start s δ
  have hg : AEStronglyMeasurable (fun n : ℕ => (n : ℝ) ^ 2)
      ((independentQuenchedLaw ω start).map N) := by
    rw [hN.map_eq]
    exact (measurable_of_countable _).aestronglyMeasurable
  change (∫ z, (N z : ℝ) ^ 2 ∂independentQuenchedLaw ω start) = _
  calc
    _ = ∫ n : ℕ, (n : ℝ) ^ 2 ∂(independentQuenchedLaw ω start).map N :=
      (integral_map hN.aemeasurable hg).symm
    _ = ∫ n : ℕ, (n : ℝ) ^ 2 ∂poissonMeasure ((2 : ℝ≥0) * δ) := by rw [hN.map_eq]
    _ = _ := integral_nat_sq_poisson_two_mul δ

/-- **Finite-range stopped clock-lag estimate.** Only the listed possible
values of `τ` are needed; no stopping-time or optional strong-Markov hypothesis
is used. The explicit cardinality factor is the price of this finite-grid
argument, so this is not a mesh-uniform Aldous estimate. -/
theorem integral_realizedCount_finiteStoppedLag_sq_le
    (ω : Environment) (start : Lattice) (τ : QuenchedSpace → WithTop ℝ≥0)
    (values : Finset ℝ≥0)
    (hτ : ∀ z, ∃ s ∈ values, τ z = (s : WithTop ℝ≥0)) (δ : ℝ≥0) :
    (∫ z : QuenchedSpace,
      ((realizedCount z.1 ((τ z).untopA + δ) - realizedCount z.1 (τ z).untopA : ℕ) : ℝ) ^ 2
      ∂independentQuenchedLaw ω start) ≤
    (values.card : ℝ) * ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) := by
  classical
  let fixedSq := fun (s : ℝ≥0) (z : QuenchedSpace) =>
    ((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2
  let stoppedSq := fun z : QuenchedSpace =>
    ((realizedCount z.1 ((τ z).untopA + δ) - realizedCount z.1 (τ z).untopA : ℕ) : ℝ) ^ 2
  have hInt (s : ℝ≥0) : Integrable (fixedSq s) (independentQuenchedLaw ω start) :=
    integrable_quenchedRealizedCount_lag_sq ω start s δ
  have hsumInt : Integrable (fun z => ∑ s ∈ values, fixedSq s z)
      (independentQuenchedLaw ω start) :=
    integrable_finsetSum values (fun s _ => hInt s)
  have hpoint : stoppedSq ≤ᵐ[independentQuenchedLaw ω start]
      fun z => ∑ s ∈ values, fixedSq s z := by
    filter_upwards with z
    obtain ⟨s, hs, hτs⟩ := hτ z
    have heq : stoppedSq z = fixedSq s z := by
      simp only [stoppedSq, fixedSq, hτs]
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    rw [heq]
    exact Finset.single_le_sum (f := fun t => fixedSq t z) (fun t _ => sq_nonneg _) hs
  calc
    _ ≤ ∫ z, ∑ s ∈ values, fixedSq s z ∂independentQuenchedLaw ω start :=
      integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) hsumInt hpoint
    _ = ∑ s ∈ values, ∫ z, fixedSq s z ∂independentQuenchedLaw ω start :=
      integral_finsetSum values (fun s _ => hInt s)
    _ = _ := by
      simp_rw [fixedSq, integral_quenchedRealizedCount_lag_sq]
      rw [Finset.sum_const, nsmul_eq_mul]

private lemma exists_mem_finiteGridValues
    {Ω : Type*} (X : ℝ≥0 → Ω → ℂ) (A : Set ℂ) (T : ℝ≥0) (grid : Finset ℝ≥0)
    (z : Ω) :
    ∃ s ∈ insert T grid, finiteGridHittingTime X A T grid z = (s : WithTop ℝ≥0) := by
  classical
  let hits := grid.filter fun s => X s z ∈ A
  by_cases hT : (T : WithTop ℝ≥0) ≤ hits.min
  · exact ⟨T, Finset.mem_insert_self _ _, by unfold finiteGridHittingTime; exact min_eq_left hT⟩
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


/-- The bounded-observable part of the literal continuous corrected state,
before subtracting its initial value and the occupied-drift primitive. -/
noncomputable def realizedCorrectorValue (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s : ℝ≥0) (z : QuenchedSpace) : ℂ :=
  F.toFun (environmentSeen ω start z.2 (realizedCount z.1 s))

private lemma measurable_realizedCorrectorValue (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Measurable (realizedCorrectorValue F ω start s) := by
  exact F.measurable.comp ((measurable_subordinatedEnvironment ω start).comp
    (((measurable_realizedCount s).comp measurable_fst).prodMk measurable_snd))

private lemma normSq_latticeCoordinate_le_sqNorm (i : Axis) (x : Lattice) :
    Complex.normSq (latticeCoordinate i x) ≤ SquareIce.sqNorm x := by
  fin_cases i
  · simpa [latticeCoordinate, SquareIce.Environment.Torus.displacementCoordinate,
      Complex.normSq_intCast, pow_two] using
      SquareIce.Environment.Torus.sq_cast_displacementCoordinate_le_sqNorm (0 : Axis) x
  · simpa [latticeCoordinate, SquareIce.Environment.Torus.displacementCoordinate,
      Complex.normSq_intCast, pow_two] using
      SquareIce.Environment.Torus.sq_cast_displacementCoordinate_le_sqNorm (1 : Axis) x

private lemma normSq_latticeCoordinate_displacement_sub_le
    (i : Axis) (start : Lattice) (C : ℕ → Choice) {a b : ℕ} (hab : a ≤ b) :
    Complex.normSq (latticeCoordinate i (displacement start C b) -
      latticeCoordinate i (displacement start C a)) ≤ ((b - a : ℕ) : ℝ) ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h := normSq_latticeCoordinate_le_sqNorm i
    (displacement start C (a + d) - displacement start C a)
  have hlag := sqNorm_delayedFullPlane_le start C a d
  have hcoord : latticeCoordinate i (displacement start C (a + d)) -
      latticeCoordinate i (displacement start C a) =
      latticeCoordinate i (displacement start C (a + d) - displacement start C a) := by
    fin_cases i <;> simp [latticeCoordinate]
  rw [hcoord, Nat.add_sub_cancel_left]
  exact h.trans hlag

private lemma normSq_add_add_le_three (a b c : ℂ) :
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

private lemma normSq_integral_subordinate_sub_le (clock : JumpClock) (A : ℕ → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hA : ∀ n, ‖A n‖ ≤ C) {s t : ℝ} (hst : s ≤ t) :
    Complex.normSq ((∫ u in (0 : ℝ)..t, A (clock.count u)) -
      ∫ u in (0 : ℝ)..s, A (clock.count u)) ≤ C ^ 2 * (t - s) ^ 2 := by
  have hI := intervalIntegral.integral_add_adjacent_intervals
    (clock.intervalIntegrable_subordinate A 0 s)
    (clock.intervalIntegrable_subordinate A s t)
  have heq : (∫ u in (0 : ℝ)..t, A (clock.count u)) -
      ∫ u in (0 : ℝ)..s, A (clock.count u) =
      ∫ u in s..t, A (clock.count u) := by
    rw [← hI]
    abel
  rw [heq, Complex.normSq_eq_norm_sq]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := s) (b := t) (C := C) (fun x _ => hA (clock.count x))
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hnorm
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (sub_nonneg.mpr hst))).2 hnorm
  calc
    _ ≤ (C * (t - s)) ^ 2 := hs
    _ = C ^ 2 * (t - s) ^ 2 := by ring

private lemma normSq_realizedOccupiedPrimitive_sub_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) (s δ : ℝ≥0) :
    Complex.normSq
      ((∫ u in (0 : ℝ)..((s + δ : ℝ≥0) : ℝ),
          continuousCorrectedDrift i F ω start z.2 ((realizedJumpClock z.1).count u)) -
        ∫ u in (0 : ℝ)..(s : ℝ),
          continuousCorrectedDrift i F ω start z.2 ((realizedJumpClock z.1).count u)) ≤
      (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2 := by
  have hB : 0 ≤ F.bound := (norm_nonneg _).trans (F.norm_le (translate start ω))
  have h := normSq_integral_subordinate_sub_le (realizedJumpClock z.1)
    (continuousCorrectedDrift i F ω start z.2) (1 + 8 * F.bound)
    (by positivity) (norm_continuousCorrectedDrift_le i F ω start z.2)
    (s := (s : ℝ)) (t := ((s + δ : ℝ≥0) : ℝ))
    (by exact_mod_cast le_add_of_nonneg_right (by exact zero_le))
  simpa only [NNReal.coe_add, add_sub_cancel_left] using h

private lemma measurable_stoppedValue_of_finite_values
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 inferInstance}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (values : Finset ℝ≥0)
    (hvalues : ∀ z, ∃ s ∈ values, τ z = (s : WithTop ℝ≥0))
    {u : ℝ≥0 → Ω → ℂ} (hu : ∀ s, Measurable (u s)) :
    Measurable (stoppedValue u τ) := by
  classical
  rw [stoppedValue_eq_of_mem_finset (fun z => by
    obtain ⟨s, hs, hτs⟩ := hvalues z
    exact ⟨s, hs, hτs.symm⟩)]
  rw [Finset.sum_fn]
  apply Finset.measurable_sum
  intro s hs
  exact (hu s).indicator (ℱ.le s _ (hτ.measurableSet_eq s))



private lemma integrable_normSq_sub_of_bounded
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g : Ω → ℂ} (hfm : Measurable f) (hgm : Measurable g) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ z, ‖f z‖ ≤ B) (hg : ∀ z, ‖g z‖ ≤ B) :
    Integrable (fun z => Complex.normSq (f z - g z)) μ := by
  apply Integrable.of_bound
    (Complex.continuous_normSq.measurable.comp (hfm.sub hgm)).aestronglyMeasurable
    ((2 * B) ^ 2)
  filter_upwards with z
  change ‖Complex.normSq (f z - g z)‖ ≤ (2 * B) ^ 2
  rw [Real.norm_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
  have hfg : ‖f z - g z‖ ≤ 2 * B := by
    calc
      ‖f z - g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hf z) (hg z)
      _ = 2 * B := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hfg


/-- The delayed-minus-stopped increment of the literal continuous corrected
trajectory at its finite-grid hitting time. -/
noncomputable def correctedFiniteGridStoppedIncrement
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) (z : QuenchedSpace) : ℂ :=
  stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ))
      (fun z => correctedFiniteGridHittingTime i F ω start A S grid z +
        (δ : WithTop ℝ≥0)) z -
    stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ))
      (correctedFiniteGridHittingTime i F ω start A S grid) z

/-- The bounded-observable corrector part of the same delayed stopped
increment. -/
noncomputable def correctedFiniteGridCorrectorIncrement
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) (z : QuenchedSpace) : ℂ :=
  stoppedValue (realizedCorrectorValue F ω start)
      (fun z => correctedFiniteGridHittingTime i F ω start A S grid z +
        (δ : WithTop ℝ≥0)) z -
    stoppedValue (realizedCorrectorValue F ω start)
      (correctedFiniteGridHittingTime i F ω start A S grid) z

/-- **Finite-grid corrected small-lag bound with explicit corrector residual.**
At every measurable target and every finite grid, the walker-clock term is at
most `K * ((2δ)^2 + 2δ)` and the occupied-drift term is at most
`(1 + 8 * F.bound)^2 * δ^2`. The actual stopped corrector oscillation is not
discarded or replaced by a statistical premise. Since `K = card (insert S grid)`,
this does not assert a mesh-uniform Aldous estimate. -/
theorem integral_normSq_correctedFiniteGridStoppedIncrement_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) :
    (∫ z, Complex.normSq (correctedFiniteGridStoppedIncrement
      i F ω start A S grid δ z) ∂independentQuenchedLaw ω start) ≤
    3 * (((insert S grid).card : ℝ) * ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
      (∫ z, Complex.normSq (correctedFiniteGridCorrectorIncrement
        i F ω start A S grid δ z) ∂independentQuenchedLaw ω start) +
      (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) := by
  classical
  let τ : QuenchedSpace → WithTop ℝ≥0 := fun z =>
    correctedFiniteGridHittingTime i F ω start A S grid z
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let K : ℝ≥0 → QuenchedSpace → ℂ := realizedCorrectorValue F ω start
  let values : Finset ℝ≥0 := insert S grid
  let fixedSq := fun (s : ℝ≥0) (z : QuenchedSpace) =>
    ((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2
  let corrSq := fun z : QuenchedSpace =>
    Complex.normSq (stoppedValue K (fun z => τ z + (δ : WithTop ℝ≥0)) z -
      stoppedValue K τ z)
  have hvalues : ∀ z, ∃ s ∈ values, τ z = (s : WithTop ℝ≥0) := by
    intro z
    exact exists_mem_finiteGridValues
      (fun (t : ℝ≥0) (z : QuenchedSpace) => X t z) A S grid z
  have hvaluesDelayed (z : QuenchedSpace) :
      ∃ s ∈ values.image (fun s => s + δ), τ z + (δ : WithTop ℝ≥0) =
        (s : WithTop ℝ≥0) := by
    obtain ⟨s, hs, hτs⟩ := hvalues z
    refine ⟨s + δ, Finset.mem_image.mpr ⟨s, hs, rfl⟩, ?_⟩
    rw [hτs, WithTop.coe_add]
  have hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ :=
    isStoppingTime_correctedFiniteGridHittingTime i F ω start A hA S grid
  have hτδ : IsStoppingTime (correctedNaturalFiltration i F ω start)
      (fun z => τ z + (δ : WithTop ℝ≥0)) := hτ.add_nnreal δ
  have hmK : Measurable (stoppedValue K τ) := by
    apply measurable_stoppedValue_of_finite_values hτ values hvalues
    intro s
    exact measurable_realizedCorrectorValue F ω start s
  have hmKδ : Measurable (stoppedValue K (fun z => τ z + (δ : WithTop ℝ≥0))) := by
    apply measurable_stoppedValue_of_finite_values hτδ
      (values.image (fun s => s + δ)) hvaluesDelayed
    intro s
    exact measurable_realizedCorrectorValue F ω start s
  have hB : 0 ≤ F.bound := (norm_nonneg _).trans (F.norm_le (translate start ω))
  have hKbound (σ : QuenchedSpace → WithTop ℝ≥0) (z : QuenchedSpace) :
      ‖stoppedValue K σ z‖ ≤ F.bound := by
    exact F.norm_le _
  have hcorrInt : Integrable corrSq (independentQuenchedLaw ω start) := by
    exact integrable_normSq_sub_of_bounded hmKδ hmK hB
      (hKbound _) (hKbound _)
  have hInt (s : ℝ≥0) : Integrable (fixedSq s) (independentQuenchedLaw ω start) :=
    integrable_quenchedRealizedCount_lag_sq ω start s δ
  have hsumInt : Integrable (fun z => ∑ s ∈ values, fixedSq s z)
      (independentQuenchedLaw ω start) :=
    integrable_finsetSum values (fun s _ => hInt s)
  have hsumCorrInt : Integrable (fun z => (∑ s ∈ values, fixedSq s z) + corrSq z)
      (independentQuenchedLaw ω start) := hsumInt.add hcorrInt
  have hrightInt : Integrable
      (fun z => 3 * ((∑ s ∈ values, fixedSq s z) + corrSq z +
        (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2))
      (independentQuenchedLaw ω start) := by
    exact (((hsumCorrInt).add (integrable_const _)).const_mul 3)
  have hpoint : (fun z => Complex.normSq
      (stoppedValue X (fun z => τ z + (δ : WithTop ℝ≥0)) z - stoppedValue X τ z)) ≤ᵐ[
        independentQuenchedLaw ω start]
      fun z => 3 * ((∑ s ∈ values, fixedSq s z) + corrSq z +
        (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) := by
    filter_upwards with z
    obtain ⟨s, hs, hτs⟩ := hvalues z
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
    have ha : Complex.normSq a ≤
        ((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2 := by
      dsimp [a]
      exact normSq_latticeCoordinate_displacement_sub_le i start z.2
        (monotone_realizedCount z.1 (le_add_of_nonneg_right (by exact zero_le)))
    have hc : Complex.normSq (-c) ≤ (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2 := by
      rw [Complex.normSq_neg]
      exact normSq_realizedOccupiedPrimitive_sub_le i F ω start z s δ
    have hN : ((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2 ≤
        ∑ r ∈ values, fixedSq r z := by
      exact Finset.single_le_sum (f := fun r => fixedSq r z)
        (fun r _ => sq_nonneg _) hs
    have hb : b = stoppedValue K (fun z => τ z + (δ : WithTop ℝ≥0)) z -
        stoppedValue K τ z := by
      simp only [b, stoppedValue, htime, hdelayed]
    calc
      _ = Complex.normSq (a + b + (-c)) := congrArg Complex.normSq hdecomp
      _ ≤ 3 * (Complex.normSq a + Complex.normSq b + Complex.normSq (-c)) :=
        normSq_add_add_le_three a b (-c)
      _ ≤ 3 * (((realizedCount z.1 (s + δ) - realizedCount z.1 s : ℕ) : ℝ) ^ 2 +
          Complex.normSq b + (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) := by
        gcongr
      _ ≤ 3 * ((∑ r ∈ values, fixedSq r z) + corrSq z +
          (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) := by
        rw [hb]
        dsimp only [corrSq]
        gcongr
  calc
    _ ≤ ∫ z, 3 * ((∑ s ∈ values, fixedSq s z) + corrSq z +
        (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) ∂independentQuenchedLaw ω start :=
      integral_mono_of_nonneg (ae_of_all _ fun z => Complex.normSq_nonneg _)
        hrightInt hpoint
    _ = 3 * ((values.card : ℝ) * ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
        (∫ z, corrSq z ∂independentQuenchedLaw ω start) +
        (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) := by
      rw [integral_const_mul, integral_add hsumCorrInt (integrable_const _),
        integral_add hsumInt hcorrInt, integral_const, probReal_univ, one_smul,
        integral_finsetSum values (fun s _ => hInt s)]
      simp_rw [fixedSq, integral_quenchedRealizedCount_lag_sq]
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = _ := rfl


/-- In the constant-corrector case, the same bound has only its explicit
clock and occupied-drift terms. This is a bounded special case, not a claim
that the square-ice corrector is constant in general. -/
theorem integral_normSq_correctedFiniteGridStoppedIncrement_le_of_const
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hF : ∀ η ξ, F.toFun η = F.toFun ξ)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) :
    (∫ z, Complex.normSq (correctedFiniteGridStoppedIncrement
      i F ω start A S grid δ z) ∂independentQuenchedLaw ω start) ≤
    3 * (((insert S grid).card : ℝ) * ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
      (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) := by
  have hzero : correctedFiniteGridCorrectorIncrement i F ω start A S grid δ = 0 := by
    funext z
    unfold correctedFiniteGridCorrectorIncrement stoppedValue realizedCorrectorValue
    simp only [hF _ (translate start ω), sub_self]
    rfl
  have h := integral_normSq_correctedFiniteGridStoppedIncrement_le
    i F ω start A hA S grid δ
  rw [hzero] at h
  simpa using h

/-- **Constant-corrector finite-grid Aldous limit.** For every fixed target
and grid, the actual delayed stopped corrected second moment tends to zero
with the lag. The explicit grid-cardinality factor remains visible in the
upper envelope, and no uniformity over targets or grids is claimed. -/
theorem tendsto_integral_normSq_correctedFiniteGridStoppedIncrement_of_const
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hF : ∀ η ξ, F.toFun η = F.toFun ξ)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) :
    Tendsto (fun δ : ℝ≥0 => ∫ z, Complex.normSq (correctedFiniteGridStoppedIncrement
      i F ω start A S grid δ z) ∂independentQuenchedLaw ω start)
      (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero
    (fun δ => integral_nonneg (fun z => Complex.normSq_nonneg _))
    (fun δ => integral_normSq_correctedFiniteGridStoppedIncrement_le_of_const
      i F ω start hF A hA S grid δ)
  have h := (by fun_prop : Continuous (fun δ : ℝ≥0 =>
    3 * (((insert S grid).card : ℝ) * ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
      (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2))).tendsto 0
  have hw := h.mono_left (show 𝓝[>] (0 : ℝ≥0) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  simpa using hw

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
