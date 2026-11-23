/-
One-interval deconditioning for the canonical exponential clock.

The partition/counting argument is new project-owned work. Inspected public
background is recorded in BACKGROUND.md; no later-toolchain source is imported.
The principal theorem isolates exactly the conditional residual-count inputs
that remain necessary for an unconditional increment law. It does not assert
independent increments or a continuous-time martingale.
-/
import SquareIce.Probability.ClockBridge
import SquareIce.Probability.ExponentialRestart

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory

namespace SquareIce.FixedTimePoisson.IncrementDeconditioning

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk ArrivalCount
open SquareIce.PoissonRestart

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Arrival sums are globally measurable whenever all gaps are. -/
lemma measurable_arrivalTime {T : ℕ → Ω → ℝ}
    (hTm : ∀ i, Measurable (T i)) (n : ℕ) : Measurable (arrivalTime T n) := by
  unfold arrivalTime
  exact Finset.measurable_sum _ (fun i _ ↦ hTm i)

/-- Global measurability of the explicit `Set.ncard` count, including on
non-good fibres. This is the same construction used by the root's canonical
fixed-time fidelity module, generalized to arbitrary measurable gaps. -/
lemma measurable_count {T : ℕ → Ω → ℝ}
    (hTm : ∀ i, Measurable (T i)) (t : ℝ≥0) : Measurable (count T t) := by
  unfold count
  apply measurable_ncard.comp
  apply MeasurableEquiv.setOfPred.measurable.comp
  apply measurable_pi_lambda
  intro n
  exact measurableSet_setOfPred.mp
    (measurableSet_le (measurable_arrivalTime hTm (n + 1)) measurable_const)

/-- Independent rate-two exponential coordinates assemble into a law for the
whole sequence on the actual canonical infinite-product measure. -/
theorem hasLaw_canonicalGapMeasure_of_independent_marginals
    {U : ℕ → Ω → ℝ}
    (hU : ∀ i, HasLaw (U i) (expMeasure (2 : ℝ)) P) (hi : iIndepFun U P) :
    HasLaw (fun ω i ↦ U i ω) canonicalGapMeasure P := by
  let _ : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  unfold canonicalGapMeasure
  exact hi.hasLaw_infinitePi hU (aemeasurable_pi_lambda _ fun i ↦ (hU i).aemeasurable)

/-- Mapping a whole canonical-gap-sequence law through the fixed-time count
gives its Poisson law. No residual marginal or increment law is assumed. -/
theorem hasLaw_count_comp_of_hasLaw_canonicalGapMeasure
    {U : Ω → (ℕ → ℝ)} (hU : HasLaw U canonicalGapMeasure P) (u : ℝ≥0) :
    HasLaw (fun ω ↦ count canonicalGap u (U ω))
      (poissonMeasure ((2 : ℝ≥0) * u)) P := by
  simpa only [Function.comp_def] using (hasLaw_canonicalCount u).comp hU

/-- Independence from a whole residual sequence descends to its canonical
count, by global measurability of the count functional. -/
theorem indepFun_comp_canonicalCount {k : ℕ} {T : ℕ → Ω → ℝ}
    {U : Ω → (ℕ → ℝ)}
    (hind : IndepFun (gapPrefix T k) U P) (u : ℝ≥0) :
    IndepFun (gapPrefix T k) (fun ω ↦ count canonicalGap u (U ω)) P := by
  have h := hind.comp measurable_id (measurable_count measurable_canonicalGap u)
  simpa only [Function.comp_def, id_eq] using h

/-- A common conditional law on a countable measurable partition, with null
strata allowed, deconditions to the same law. Unlike a finite-sum version,
this theorem uses countable additivity directly and does not require every
stratum to have positive mass. -/
theorem hasLaw_of_hasLaw_cond_countable_partition [IsProbabilityMeasure P]
    {X : Ω → ℕ} {ν : Measure ℕ} {E : ℕ → Set Ω}
    (hX : AEMeasurable X P) (hE : ∀ k, MeasurableSet (E k))
    (hdisjoint : Pairwise (Function.onFun (AEDisjoint P) E))
    (hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ k, E k)
    (hcond : ∀ k, P (E k) ≠ 0 → HasLaw X ν P[|E k]) :
    HasLaw X ν P := by
  refine ⟨hX, Measure.ext_of_singleton fun n ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hX (measurableSet_singleton n)]
  let A : Set Ω := X ⁻¹' {n}
  have hA : ∀ k, NullMeasurableSet (E k ∩ A) P := fun k ↦
    (hE k).nullMeasurableSet.inter (hX.nullMeasurableSet_preimage (measurableSet_singleton n))
  have hdA : Pairwise (Function.onFun (AEDisjoint P) (fun k ↦ E k ∩ A)) := by
    intro i j hij
    exact (hdisjoint hij).mono inter_subset_left inter_subset_left
  have hAU : A =ᵐ[P] ⋃ k, E k ∩ A := by
    filter_upwards [hcover] with ω hω
    apply propext
    constructor
    · intro hωA
      obtain ⟨k, hk⟩ := mem_iUnion.mp hω
      exact mem_iUnion.mpr ⟨k, hk, hωA⟩
    · intro hω
      obtain ⟨k, hk⟩ := mem_iUnion.mp hω
      exact hk.2
  have hP_union : P (⋃ k, E k) = 1 := by
    have hU : (⋃ k, E k) =ᵐ[P] (univ : Set Ω) := by
      filter_upwards [hcover] with ω hω
      apply propext
      exact ⟨fun _ ↦ trivial, fun _ ↦ hω⟩
    rw [measure_congr hU, measure_univ]
  have hsum : ∑' k, P (E k) = 1 := by
    calc
      _ = P (⋃ k, E k) :=
        (measure_iUnion₀ hdisjoint (fun k ↦ (hE k).nullMeasurableSet)).symm
      _ = 1 := hP_union
  have hsection : ∀ k, P (E k ∩ A) = P (E k) * ν {n} := by
    intro k
    by_cases hk : P (E k) = 0
    · rw [hk, zero_mul]
      exact measure_mono_null inter_subset_left hk
    · have hc := (hcond k hk).measure_eq (p := fun x : ℕ ↦ x ∈ ({n} : Set ℕ))
        (measurableSet_singleton n)
      change P[|E k] A = ν {n} at hc
      rw [← cond_mul_eq_inter (hE k) A P, hc, mul_comm]
  calc
    P (X ⁻¹' {n}) = P A := rfl
    _ = P (⋃ k, E k ∩ A) := measure_congr hAU
    _ = ∑' k, P (E k ∩ A) := measure_iUnion₀ hdA hA
    _ = ∑' k, P (E k) * ν {n} := tsum_congr hsection
    _ = (∑' k, P (E k)) * ν {n} := ENNReal.tsum_mul_right
    _ = ν {n} := by rw [hsum, one_mul]

/-- Every good exponential path lies in the straddle stratum indexed by its
actual right-continuous count. This covers the initial stratum and includes
arrivals at the left endpoint of an interval. -/
theorem mem_iUnion_straddleEvent {T : ℕ → Ω → ℝ} {ω : Ω}
    (hgood : GoodPath T ω) (s : ℝ≥0) :
    ω ∈ ⋃ k, straddleEvent T (s : ℝ) k := by
  apply mem_iUnion.mpr
  refine ⟨count T s ω, ?_⟩
  cases hk : count T s ω with
  | zero =>
      change arrival T 0 ω ≤ (s : ℝ) ∧ (s : ℝ) < arrival T 1 ω
      have hz : (s : ℝ) < arrivalTime T 1 ω :=
        (arrivalNCard_eq_zero_iff T ω hgood (s : ℝ)).mp hk
      exact ⟨by simp [arrival], hz⟩
  | succ n =>
      change arrival T (n + 1) ω ≤ (s : ℝ) ∧ (s : ℝ) < arrival T (n + 1 + 1) ω
      have hs := (arrivalNCard_eq_succ_iff T ω hgood (s : ℝ) n).mp hk
      exact hs

/-- On the `k`-th straddle event the count at the left endpoint is exactly
`k`. In particular the initial event gives count zero, not count one. -/
theorem count_eq_of_mem_straddleEvent {T : ℕ → Ω → ℝ} {ω : Ω}
    (hgood : GoodPath T ω) {s : ℝ≥0} {k : ℕ}
    (hk : ω ∈ straddleEvent T (s : ℝ) k) :
    count T s ω = k := by
  cases k with
  | zero =>
      apply (arrivalNCard_eq_zero_iff T ω hgood (s : ℝ)).mpr
      exact hk.2
  | succ n =>
      apply (arrivalNCard_eq_succ_iff T ω hgood (s : ℝ) n).mpr
      exact hk

/-- The constant zero variable has Poisson-law zero on every probability
space; this is used only for honest boundary cases, not as an increment
construction. -/
theorem hasLaw_zero_poisson [IsProbabilityMeasure P] :
    HasLaw (fun _ : Ω ↦ (0 : ℕ)) (poissonMeasure 0) P := by
  refine ⟨aemeasurable_const, ?_⟩
  simp only [Measure.map_const, measure_univ, one_smul]
  apply Measure.ext_of_singleton
  intro n
  cases n <;> simp [poissonMeasure_singleton]

/-- At equal endpoints the natural-number increment is definitionally zero. -/
theorem hasLaw_count_sub_self [IsProbabilityMeasure P]
    (T : ℕ → Ω → ℝ) (r t : ℝ≥0) :
    HasLaw (fun ω ↦ count T t ω - count T t ω) (poissonMeasure (r * (t - t))) P := by
  simpa using (hasLaw_zero_poisson (Ω := Ω) (P := P)).congr
    (Filter.Eventually.of_forall fun ω ↦ by simp)

/-- Removed conditioning from exact residual-count laws on all positive-mass
straddle events. The premise concerns only `N_t - k`, not the desired
unconditional increment; the substitution `N_s = k` is proved here. -/
theorem hasLaw_count_sub_of_conditional_stratified [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r : ℝ≥0} (hr : 0 < r)
    (hTm : ∀ i, Measurable (T i))
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P)
    {s t : ℝ≥0} (_hs : 0 < s) (_hst : s ≤ t)
    (hresidual : ∀ k, P (straddleEvent T (s : ℝ) k) ≠ 0 →
      HasLaw (fun ω ↦ count T t ω - k) (poissonMeasure (r * (t - s)))
        P[|straddleEvent T (s : ℝ) k]) :
    HasLaw (fun ω ↦ count T t ω - count T s ω) (poissonMeasure (r * (t - s))) P := by
  let E : ℕ → Set Ω := fun k ↦ straddleEvent T (s : ℝ) k
  have hgood : ∀ᵐ ω ∂P, GoodPath T ω := SquareIce.FullPlaneWalk.ClockBridge.ae_goodPath hr hT hind
  have hE : ∀ k, MeasurableSet (E k) := fun k ↦ measurableSet_straddleEvent hTm (s : ℝ) k
  have hdisjoint : Pairwise (Function.onFun (AEDisjoint P) E) := by
    intro i j hij
    change AEDisjoint P (E i) (E j)
    rw [AEDisjoint]
    apply measure_mono_null_ae (t := ∅) ?_ measure_empty
    filter_upwards [hgood] with ω hω
    rintro ⟨hi, hj⟩
    have hci := count_eq_of_mem_straddleEvent hω hi
    have hcj := count_eq_of_mem_straddleEvent hω hj
    exact hij (hci.symm.trans hcj)
  have hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ k, E k := by
    filter_upwards [hgood] with ω hω
    exact mem_iUnion_straddleEvent hω s
  have hmeas : AEMeasurable (fun ω ↦ count T t ω - count T s ω) P :=
    ((hasLaw_count hr hT hind t).aemeasurable).sub (hasLaw_count hr hT hind s).aemeasurable
  apply hasLaw_of_hasLaw_cond_countable_partition hmeas hE hdisjoint hcover
  intro k hk
  have hgcond : ∀ᵐ ω ∂P[|E k], GoodPath T ω :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le hgood
  have hecond : ∀ᵐ ω ∂P[|E k], ω ∈ E k := ae_cond_mem (hE k)
  apply (hresidual k hk).congr
  filter_upwards [hgcond, hecond] with ω hω hωE
  rw [count_eq_of_mem_straddleEvent hω hωE]

/-- At zero the left count vanishes on the good fibre, so the unconditional
increment law is exactly the already checked fixed-time law. -/
theorem hasLaw_count_sub_zero [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r : ℝ≥0} (hr : 0 < r)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P) (t : ℝ≥0) :
    HasLaw (fun ω ↦ count T t ω - count T 0 ω) (poissonMeasure (r * (t - 0))) P := by
  have hgood : ∀ᵐ ω ∂P, GoodPath T ω := SquareIce.FullPlaneWalk.ClockBridge.ae_goodPath hr hT hind
  have h := (hasLaw_count hr hT hind t).congr (Y := fun ω ↦ count T t ω - count T 0 ω) ?_
  · simpa using h
  · filter_upwards [hgood] with ω hω
    have hz : count T 0 ω = 0 := arrivalNCardNN_zero T ω hω
    simp [hz]

/-- The two names for the concrete infinite-product gap law are definitionally
equal; this dictionary does not construct a second independence proof. -/
theorem rateTwoGapLaw_eq_canonicalGapMeasure :
    SquareIce.FullPlaneWalk.rateTwoGapLaw = canonicalGapMeasure := by
  rfl

/-- All deterministic-time straddle events of the literal rate-two product law
have positive mass when `s > 0`. -/
theorem rateTwo_straddleEvent_ne_zero {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    SquareIce.FullPlaneWalk.rateTwoGapLaw
      (straddleEvent canonicalGap (s : ℝ) k) ≠ 0 := by
  exact straddleEvent_ne_zero (P := SquareIce.FullPlaneWalk.rateTwoGapLaw)
    (T := canonicalGap) (r := (2 : ℝ)) (s := (s : ℝ)) (by norm_num)
    (NNReal.coe_pos.mpr hs) SquareIce.FullPlaneWalk.hasLaw_rateTwoGap
    SquareIce.FullPlaneWalk.iIndepFun_rateTwoGap k

/-- Literal `RateTwoClockSpace` specialization. Only the conditional residual
count laws remain as premises. The product measure, exponential coordinate
laws, and coordinate independence are the existing root declarations. -/
theorem hasLaw_rateTwo_count_sub_of_conditional_stratified
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    (hresidual : ∀ k,
      HasLaw (fun g : SquareIce.FullPlaneWalk.RateTwoClockSpace ↦
        count canonicalGap t g - k) (poissonMeasure ((2 : ℝ≥0) * (t - s)))
        SquareIce.FullPlaneWalk.rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k]) :
    HasLaw (fun g : SquareIce.FullPlaneWalk.RateTwoClockSpace ↦
      count canonicalGap t g - count canonicalGap s g)
      (poissonMeasure ((2 : ℝ≥0) * (t - s))) SquareIce.FullPlaneWalk.rateTwoGapLaw := by
  apply hasLaw_count_sub_of_conditional_stratified
    (P := SquareIce.FullPlaneWalk.rateTwoGapLaw) (T := canonicalGap) (r := (2 : ℝ≥0))
    (by norm_num) measurable_canonicalGap SquareIce.FullPlaneWalk.hasLaw_rateTwoGap
    SquareIce.FullPlaneWalk.iIndepFun_rateTwoGap hs hst
  intro k _hk
  exact hresidual k

/-- The zero-start case on the same literal rate-two measure requires no
restart premise. -/
theorem hasLaw_rateTwo_count_sub_zero (t : ℝ≥0) :
    HasLaw (fun g : SquareIce.FullPlaneWalk.RateTwoClockSpace ↦
      count canonicalGap t g - count canonicalGap 0 g)
      (poissonMeasure ((2 : ℝ≥0) * (t - 0))) SquareIce.FullPlaneWalk.rateTwoGapLaw := by
  exact hasLaw_count_sub_zero (P := SquareIce.FullPlaneWalk.rateTwoGapLaw)
    (T := canonicalGap) (r := (2 : ℝ≥0)) (by norm_num)
    SquareIce.FullPlaneWalk.hasLaw_rateTwoGap SquareIce.FullPlaneWalk.iIndepFun_rateTwoGap t

/-- The equal-endpoint case on the literal rate-two measure also requires no
restart premise. -/
theorem hasLaw_rateTwo_count_sub_self (t : ℝ≥0) :
    HasLaw (fun g : SquareIce.FullPlaneWalk.RateTwoClockSpace ↦
      count canonicalGap t g - count canonicalGap t g)
      (poissonMeasure ((2 : ℝ≥0) * (t - t))) SquareIce.FullPlaneWalk.rateTwoGapLaw := by
  exact hasLaw_count_sub_self (P := SquareIce.FullPlaneWalk.rateTwoGapLaw)
    canonicalGap (2 : ℝ≥0) t

end SquareIce.FixedTimePoisson.IncrementDeconditioning
