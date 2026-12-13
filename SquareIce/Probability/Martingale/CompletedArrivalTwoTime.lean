import SquareIce.Probability.Occupation.DeterministicTimeCentering
import Mathlib.Probability.Martingale.OptionalSampling

/-!
# Two completed-arrival times and the exact corrected-process residue

The stopping-time sigma algebra at the first arrival strictly after `s` is
used literally. In particular, it contains that next arrival and choice; it
is not silently identified with the smaller continuous-path past at `s`.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.CompletedArrival

noncomputable section

variable {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Ordered deterministic times give ordered first-completed-arrival indices,
including the extended value on fibres with no such arrival. -/
theorem firstArrivalAfter_mono {s t : ℝ} (hst : s ≤ t) :
    firstArrivalAfter s ≤ firstArrivalAfter t := by
  intro z
  unfold firstArrivalAfter
  by_cases hs : ∃ n, s < SquareIce.PoissonRestart.arrival DeterministicTime.quenchedGap n z
  · rw [dif_pos hs]
    by_cases ht : ∃ n, t < SquareIce.PoissonRestart.arrival DeterministicTime.quenchedGap n z
    · rw [dif_pos ht]
      exact WithTop.coe_le_coe.mpr (Nat.find_le (hst.trans_lt (Nat.find_spec ht)))
    · rw [dif_neg ht]
      exact le_top
  · have ht : ¬ ∃ n, t < SquareIce.PoissonRestart.arrival DeterministicTime.quenchedGap n z :=
      fun ht => hs (ht.imp fun n hn => hst.trans_lt hn)
    rw [dif_neg hs, dif_neg ht]

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
/-- Finite stopping values are bounded by the initial value and the total
variation of a larger finite stopping time. -/
theorem norm_stoppedValue_le_initial_add_tsum_norm_stoppedIncrement
    {f : ℕ → Ω → E} {ρ τ : Ω → WithTop ℕ} {ω : Ω} {r m : ℕ}
    (hρ : ρ ω = (r : WithTop ℕ)) (hτ : τ ω = (m : WithTop ℕ))
    (hρτ : ρ ω ≤ τ ω)
    (hs : Summable fun k => ‖stoppedIncrement f τ k ω‖) :
    ‖stoppedValue f ρ ω‖ ≤ ‖f 0 ω‖ + ∑' k, ‖stoppedIncrement f τ k ω‖ := by
  have hrm : r ≤ m := by exact_mod_cast hρ.symm.trans_le (hρτ.trans_eq hτ)
  have hterm (k : ℕ) :
      ‖stoppedIncrement f ρ k ω‖ ≤ ‖stoppedIncrement f τ k ω‖ := by
    rw [stoppedIncrement_of_eq hρ, stoppedIncrement_of_eq hτ]
    by_cases hk : k < r
    · rw [if_pos hk, if_pos (hk.trans_le hrm)]
    · rw [if_neg hk]
      simp only [norm_zero]
      exact norm_nonneg _
  have hsr : Summable fun k => ‖stoppedIncrement f ρ k ω‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs
  rw [stoppedValue_eq_initial_add_tsum_stoppedIncrement_of_eq hρ]
  calc
    ‖f 0 ω + ∑' k, stoppedIncrement f ρ k ω‖ ≤
        ‖f 0 ω‖ + ‖∑' k, stoppedIncrement f ρ k ω‖ := norm_add_le _ _
    _ ≤ ‖f 0 ω‖ + ∑' k, ‖stoppedIncrement f ρ k ω‖ :=
      add_le_add le_rfl (norm_tsum_le_tsum_norm hsr)
    _ ≤ ‖f 0 ω‖ + ∑' k, ‖stoppedIncrement f τ k ω‖ :=
      add_le_add le_rfl (hsr.tsum_le_tsum hterm hs)

/-- Integrable stopped variation supplied by a summable stopping-time tail. -/
def stoppedAbsVariation (f : ℕ → Ω → E) (τ : Ω → WithTop ℕ) : Ω → ℝ :=
  fun ω => ‖f 0 ω‖ + ∑' k, ‖stoppedIncrement f τ k ω‖


variable {f : ℕ → Ω → E} {ℱ : Filtration ℕ m0} {τ : Ω → WithTop ℕ}
  [SigmaFiniteFiltration μ ℱ]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The integrated stopped increments are summable under the same uniform
conditional increment and tail hypotheses as optional stopping. -/
theorem summable_integral_norm_stoppedIncrement
    (hf : Martingale f ℱ μ) (hτ : IsStoppingTime ℱ τ)
    {C : ℝ} (_hC : 0 ≤ C)
    (hcond : ∀ (k : ℕ) (A : Set Ω), MeasurableSet[ℱ k] A →
      (∫ ω in A, ‖f (k + 1) ω - f k ω‖ ∂μ) ≤ C * μ.real A)
    (htail : Summable fun k : ℕ => μ.real {ω | (k : WithTop ℕ) < τ ω}) :
    Summable fun k => ∫ ω, ‖stoppedIncrement f τ k ω‖ ∂μ := by
  apply Summable.of_nonneg_of_le
    (g := fun k : ℕ => ∫ ω, ‖stoppedIncrement f τ k ω‖ ∂μ)
    (f := fun k : ℕ => C * μ.real {ω | (k : WithTop ℕ) < τ ω})
  · intro k
    exact integral_nonneg fun ω => norm_nonneg _
  · exact integral_norm_stoppedIncrement_le hf hτ hcond
  · exact htail.mul_left C

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem integrable_stoppedAbsVariation
    (hf : Martingale f ℱ μ) (hτ : IsStoppingTime ℱ τ)
    {C : ℝ} (hC : 0 ≤ C)
    (hcond : ∀ (k : ℕ) (A : Set Ω), MeasurableSet[ℱ k] A →
      (∫ ω in A, ‖f (k + 1) ω - f k ω‖ ∂μ) ≤ C * μ.real A)
    (htail : Summable fun k : ℕ => μ.real {ω | (k : WithTop ℕ) < τ ω}) :
    Integrable (stoppedAbsVariation (m0 := m0) f τ) μ := by
  have hnorm := summable_integral_norm_stoppedIncrement hf hτ hC hcond htail
  have hint (k : ℕ) : Integrable (fun ω => ‖stoppedIncrement f τ k ω‖) μ :=
    (integrable_stoppedIncrement hf hτ k).norm
  have hnorm' : Summable fun k => ∫ ω, ‖(fun x => ‖stoppedIncrement f τ k x‖) ω‖ ∂μ := by
    simpa only [Real.norm_eq_abs, abs_norm] using hnorm
  have hsum : Integrable (fun ω => ∑' k, ‖stoppedIncrement f τ k ω‖) μ :=
    integrable_tsum_of_summable_integral_norm' hint hnorm'
  exact (hf.integrable 0).norm.add hsum

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The summable integrated variation also gives pointwise almost-everywhere
summability, which is what dominates every bounded truncation. -/
theorem ae_summable_norm_stoppedIncrement
    (hf : Martingale f ℱ μ) (hτ : IsStoppingTime ℱ τ)
    {C : ℝ} (hC : 0 ≤ C)
    (hcond : ∀ (k : ℕ) (A : Set Ω), MeasurableSet[ℱ k] A →
      (∫ ω in A, ‖f (k + 1) ω - f k ω‖ ∂μ) ≤ C * μ.real A)
    (htail : Summable fun k : ℕ => μ.real {ω | (k : WithTop ℕ) < τ ω}) :
    ∀ᵐ ω ∂μ, Summable fun k => ‖stoppedIncrement f τ k ω‖ := by
  have hnorm := summable_integral_norm_stoppedIncrement hf hτ hC hcond htail
  have hint (k : ℕ) := integrable_stoppedIncrement hf hτ k
  have hlin (k : ℕ) : (∫⁻ ω, ‖stoppedIncrement f τ k ω‖ₑ ∂μ) =
      ‖∫ ω, ‖stoppedIncrement f τ k ω‖ ∂μ‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hint k).norm, ENNReal.coe_nnreal_eq, coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg (stoppedIncrement f τ k ω))]
    simp only [coe_nnnorm]
  have htop : (∑' k, ∫⁻ ω, ‖stoppedIncrement f τ k ω‖ₑ ∂μ) ≠ ∞ := by
    rw [funext hlin]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hnorm.abs)
  have hm (k : ℕ) : AEMeasurable (fun ω => ‖stoppedIncrement f τ k ω‖ₑ) μ :=
    (hint k).1.enorm
  have htop' := htop
  rw [← lintegral_tsum hm] at htop'
  have hnn : ∀ᵐ ω ∂μ, Summable fun k => (‖stoppedIncrement f τ k ω‖₊ : ℝ) := by
    refine (ae_lt_top' (AEMeasurable.tsum hm) htop').mono ?_
    intro ω hω
    rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
    exact hω.ne
  filter_upwards [hnn] with ω hω
  simpa only [coe_nnnorm] using hω



omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
/-- Truncating a finite extended stopping time at larger and larger natural
bounds gives eventual constancy of the stopped value. -/
theorem tendsto_stoppedValue_min_const
    {f : ℕ → Ω → E} {τ : Ω → WithTop ℕ} {ω : Ω} (hτ : τ ω ≠ ⊤) :
    Tendsto (fun n : ℕ => stoppedValue f (fun x => min (τ x) (n : WithTop ℕ)) ω)
      atTop (𝓝 (stoppedValue f τ ω)) := by
  lift τ ω to ℕ using hτ with m hm
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop m] with n hn
  have hle : τ ω ≤ (n : WithTop ℕ) := by
    rw [← hm]
    exact WithTop.coe_le_coe.mpr hn
  change f (τ ω).untopA ω = f (min (τ ω) (n : WithTop ℕ)).untopA ω
  rw [min_eq_left hle]

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
/-- The common stopped variation dominates each natural truncation. -/
theorem norm_stoppedValue_min_const_le_stoppedAbsVariation
    {f : ℕ → Ω → E} {τ : Ω → WithTop ℕ} {ω : Ω} (hτ : τ ω ≠ ⊤)
    (hs : Summable fun k => ‖stoppedIncrement f τ k ω‖) (n : ℕ) :
    ‖stoppedValue f (fun x => min (τ x) (n : WithTop ℕ)) ω‖ ≤
      stoppedAbsVariation (m0 := m0) f τ ω := by
  lift τ ω to ℕ using hτ with m hm
  have hρ : min (τ ω) (n : WithTop ℕ) = ((min m n : ℕ) : WithTop ℕ) := by
    rw [← hm]
    exact (WithTop.coe_min m n).symm
  have hρτ : min (τ ω) (n : WithTop ℕ) ≤ τ ω := min_le_left _ _
  have hbound := norm_stoppedValue_le_initial_add_tsum_norm_stoppedIncrement
    (f := f) (ρ := fun x => min (τ x) (n : WithTop ℕ)) (τ := τ) (ω := ω)
    hρ hm.symm hρτ hs
  simpa only [stoppedAbsVariation] using hbound



/-- **Unbounded optional sampling with absolute stopped variation.**  The
larger stopping time is almost surely finite; both stopping times have the
summable tails and the martingale has the uniform conditional increment bound
used by the optional-stopping theorem. -/
theorem stoppedValue_ae_eq_condExp_of_le_unbounded
    (hf : Martingale f ℱ μ) (hτ : IsStoppingTime ℱ τ) {σ : Ω → WithTop ℕ}
    (hσ : IsStoppingTime ℱ σ) (hστ : σ ≤ τ) (hτfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    {C : ℝ} (hC : 0 ≤ C)
    (hcond : ∀ (k : ℕ) (A : Set Ω), MeasurableSet[ℱ k] A →
      (∫ ω in A, ‖f (k + 1) ω - f k ω‖ ∂μ) ≤ C * μ.real A)
    (htailτ : Summable fun k : ℕ => μ.real {ω | (k : WithTop ℕ) < τ ω})
    (htailσ : Summable fun k : ℕ => μ.real {ω | (k : WithTop ℕ) < σ ω}) :
    stoppedValue f σ =ᵐ[μ] μ[stoppedValue f τ | hσ.measurableSpace] := by
  let σn : ℕ → Ω → WithTop ℕ := fun n ω => min (σ ω) (n : WithTop ℕ)
  let τn : ℕ → Ω → WithTop ℕ := fun n ω => min (τ ω) (n : WithTop ℕ)
  have hσfin : ∀ᵐ ω ∂μ, σ ω ≠ ⊤ :=
    hτfin.mono fun ω hω => ne_top_of_le_ne_top hω (hστ ω)
  have hσn (n : ℕ) : IsStoppingTime ℱ (σn n) := hσ.min_const n
  have hτn (n : ℕ) : IsStoppingTime ℱ (τn n) := hτ.min_const n
  have hσn_int (n : ℕ) : Integrable (stoppedValue f (σn n)) μ :=
    integrable_stoppedValue ℕ (hσn n) hf.integrable (fun _ => min_le_right _ _)
  have hτn_int (n : ℕ) : Integrable (stoppedValue f (τn n)) μ :=
    integrable_stoppedValue ℕ (hτn n) hf.integrable (fun _ => min_le_right _ _)
  have hprog := hf.stronglyAdapted.isStronglyProgressive_of_discrete
  have hbounded (n : ℕ) : stoppedValue f (σn n) =ᵐ[μ]
      μ[stoppedValue f (τn n) | hσ.measurableSpace] := by
    have h := hf.stoppedValue_min_ae_eq_condExp (hτn n) hσ
      (fun _ => min_le_right _ _)
    have hmin : (fun ω => min (σ ω) (τn n ω)) = σn n := by
      funext ω
      dsimp only [σn, τn]
      rw [← min_assoc, min_eq_left (hστ ω)]
    rw [hmin] at h
    exact h
  have hself (n : ℕ) : μ[stoppedValue f (σn n) | hσ.measurableSpace] =
      stoppedValue f (σn n) := by
    apply condExp_of_stronglyMeasurable hσ.measurableSpace_le
    · exact (measurable_stoppedValue hprog (hσn n)).stronglyMeasurable.mono
        ((hσn n).measurableSpace_mono hσ (fun _ => min_le_left _ _))
    · exact hσn_int n
  have hstep (n : ℕ) : μ[stoppedValue f (σn n) | hσ.measurableSpace] =ᵐ[μ]
      μ[stoppedValue f (τn n) | hσ.measurableSpace] := by
    rw [hself n]
    exact hbounded n
  have hVσ : Integrable (stoppedAbsVariation (m0 := m0) f σ) μ :=
    integrable_stoppedAbsVariation hf hσ hC hcond htailσ
  have hVτ : Integrable (stoppedAbsVariation (m0 := m0) f τ) μ :=
    integrable_stoppedAbsVariation hf hτ hC hcond htailτ
  have hsσ := ae_summable_norm_stoppedIncrement hf hσ hC hcond htailσ
  have hsτ := ae_summable_norm_stoppedIncrement hf hτ hC hcond htailτ
  have hlimσ : ∀ᵐ ω ∂μ, Tendsto (fun n => stoppedValue f (σn n) ω) atTop
      (𝓝 (stoppedValue f σ ω)) := by
    filter_upwards [hσfin] with ω hω
    exact tendsto_stoppedValue_min_const hω
  have hlimτ : ∀ᵐ ω ∂μ, Tendsto (fun n => stoppedValue f (τn n) ω) atTop
      (𝓝 (stoppedValue f τ ω)) := by
    filter_upwards [hτfin] with ω hω
    exact tendsto_stoppedValue_min_const hω
  have hdomσ (n : ℕ) : ∀ᵐ ω ∂μ, ‖stoppedValue f (σn n) ω‖ ≤
      stoppedAbsVariation (m0 := m0) f σ ω := by
    filter_upwards [hσfin, hsσ] with ω hω hs
    exact norm_stoppedValue_min_const_le_stoppedAbsVariation hω hs n
  have hdomτ (n : ℕ) : ∀ᵐ ω ∂μ, ‖stoppedValue f (τn n) ω‖ ≤
      stoppedAbsVariation (m0 := m0) f τ ω := by
    filter_upwards [hτfin, hsτ] with ω hω hs
    exact norm_stoppedValue_min_const_le_stoppedAbsVariation hω hs n
  have hlim := tendsto_condExp_unique
    (fun n => stoppedValue f (σn n)) (fun n => stoppedValue f (τn n))
    (stoppedValue f σ) (stoppedValue f τ) hσn_int hτn_int hlimσ hlimτ
    (stoppedAbsVariation (m0 := m0) f σ) hVσ
    (stoppedAbsVariation (m0 := m0) f τ) hVτ hdomσ hdomτ hstep
  have hσ_int : Integrable (stoppedValue f σ) μ :=
    integrable_stoppedValue_of_summable_tail hf hσ hσfin hC hcond htailσ
  have hselfTop : μ[stoppedValue f σ | hσ.measurableSpace] = stoppedValue f σ := by
    apply condExp_of_stronglyMeasurable hσ.measurableSpace_le
    · exact (measurable_stoppedValue hprog hσ).stronglyMeasurable
    · exact hσ_int
  rw [hselfTop] at hlim
  exact hlim



open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk.DeterministicTime

/-- The stopping-time past at the first arrival strictly after a nonnegative
real time.  It is deliberately called a completed-arrival past: it includes
that arrival's full gap and outgoing choice. -/
@[instance_reducible]
noncomputable def firstArrivalPastSigma (s : ℝ≥0) :
    MeasurableSpace (RateTwoClockSpace × (ℕ → Choice)) :=
  (isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)).measurableSpace

lemma firstArrivalPastSigma_mono : Monotone firstArrivalPastSigma := by
  intro s t hst
  exact (isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)).measurableSpace_mono
    (isStoppingTime_firstArrivalAfter (s := (t : ℝ)) (by positivity))
    (firstArrivalAfter_mono (by exact_mod_cast hst : (s : ℝ) ≤ (t : ℝ)))

/-- The real-indexed filtration generated by completed arrivals.  This is not
claimed to be the natural filtration of the real-time continuous path. -/
noncomputable def completedArrivalRealTimeFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace
      (RateTwoClockSpace × (ℕ → Choice))) where
  seq := firstArrivalPastSigma
  mono' := firstArrivalPastSigma_mono
  le' s := (isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)).measurableSpace_le

/-- The raw completed-jump martingale subordinated at the first arrival after
each deterministic time. -/
noncomputable def completedArrivalStoppedProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ℝ≥0 → (RateTwoClockSpace × (ℕ → Choice)) → ℂ :=
  fun s => stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ))

lemma adapted_completedArrivalStoppedProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    StronglyAdapted completedArrivalRealTimeFiltration
      (completedArrivalStoppedProcess i F ω start) := by
  intro s
  change StronglyMeasurable[firstArrivalPastSigma s]
    (stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ)))
  exact (measurable_stoppedValue
    (martingale_completedJumpRawProcess i F ω start).stronglyAdapted.isStronglyProgressive_of_discrete
    (isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity))).stronglyMeasurable

lemma integrable_completedArrivalStoppedProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    Integrable (completedArrivalStoppedProcess i F ω start s)
      (independentQuenchedLaw ω start) := by
  change Integrable (stoppedValue (completedJumpRawProcess i F ω start)
    (firstArrivalAfter (s : ℝ))) (independentQuenchedLaw ω start)
  have h := integrable_completedJumpRawProcess_firstArrivalAfter i F ω start s
  rw [← independentQuenchedLaw_eq_dynkin] at h
  exact h

/-- **Two deterministic times for the actual completed-jump martingale.**  The
conditioning sigma algebra is exactly the stopping-time sigma algebra at the
first arrival strictly after `s`, on the original independent quenched law. -/
theorem condExp_completedJumpRawProcess_firstArrivalAfter
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let hσ := isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)
    (independentQuenchedLaw ω start)[
      stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (t : ℝ)) |
        hσ.measurableSpace] =ᵐ[independentQuenchedLaw ω start]
      stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ)) := by
  dsimp only
  rw [independentQuenchedLaw_eq_dynkin]
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hτ := isStoppingTime_firstArrivalAfter (s := (t : ℝ)) (by positivity)
  have hσ := isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)
  have hmain := stoppedValue_ae_eq_condExp_of_le_unbounded
    (μ := P) (f := completedJumpRawProcess i F ω start)
    (martingale_completedJumpRawProcess i F ω start) hτ hσ
    (firstArrivalAfter_mono (by exact_mod_cast hst : (s : ℝ) ≤ (t : ℝ)))
    (firstArrivalAfter_ne_top_ae ω start t)
    (completedJumpConditionalBound_nonneg F ω)
    (setIntegral_norm_completedJumpIncrement_le i F ω start)
    (summable_tail_firstArrivalAfter ω start t)
    (summable_tail_firstArrivalAfter ω start s)
  exact hmain.symm



/-- **The stopped completed-jump process is a real-indexed martingale** for
its literal completed-arrival filtration, under the original quenched law. -/
theorem martingale_completedArrivalStoppedProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (completedArrivalStoppedProcess i F ω start)
      completedArrivalRealTimeFiltration (independentQuenchedLaw ω start) := by
  refine ⟨adapted_completedArrivalStoppedProcess i F ω start, ?_⟩
  intro s t hst
  change (independentQuenchedLaw ω start)[stoppedValue
      (completedJumpRawProcess i F ω start) (firstArrivalAfter (t : ℝ)) |
        firstArrivalPastSigma s] =ᵐ[independentQuenchedLaw ω start]
    stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ))
  exact condExp_completedJumpRawProcess_firstArrivalAfter i F ω start hst

/-- On good fibres the first arrival strictly after `s` evaluates the
completed-jump process at the canonical count plus one. -/
lemma stoppedValue_completedJumpRawProcess_ae_eq_canonicalCount
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ)) =ᵐ[
      independentQuenchedLaw ω start]
      (fun z => completedJumpRawProcess i F ω start
        (SquareIce.FixedTimePoisson.count SquareIce.FixedTimePoisson.canonicalGap s z.1 + 1) z) := by
  filter_upwards [ae_goodRateTwoGaps_quenched ω start] with z hg
  exact stoppedValue_completedJumpRawProcess_eq_canonicalCount z hg i F ω start s

/-- The stopped completed-jump value plus the unfinished correction is the
literal continuous corrected process, almost everywhere under the original law. -/
lemma stopped_continuous_process_ae_eq_completed_add_unfinished
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    (fun z => stoppedValue (completedJumpRawProcess i F ω start)
        (firstArrivalAfter (s : ℝ)) z + realizedUnfinishedCorrection i F ω start s z) =ᵐ[
      independentQuenchedLaw ω start]
      (fun z => continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (s : ℝ)) := by
  exact ((stoppedValue_completedJumpRawProcess_ae_eq_canonicalCount i F ω start s).add
    (Filter.EventuallyEq.rfl : realizedUnfinishedCorrection i F ω start s =ᵐ[
      independentQuenchedLaw ω start] realizedUnfinishedCorrection i F ω start s)).trans
    (realized_continuous_process_ae_eq_completed_add_unfinished i F ω start s)

/-- **Exact two-time residue formula for the continuous corrected process.**
No assertion is made that the displayed residue vanishes.  In particular this
formula does not confuse the first-arrival sigma algebra with the genuine
continuous-path past. -/
theorem condExp_realized_continuousCorrectedProcess_firstArrivalAfter_residue
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    let hσ := isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)
    P[fun z => continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ) |
      hσ.measurableSpace] =ᵐ[P]
      fun z => continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (s : ℝ) +
        (P[realizedUnfinishedCorrection i F ω start t | hσ.measurableSpace] z -
          realizedUnfinishedCorrection i F ω start s z) := by
  dsimp only
  let P := independentQuenchedLaw ω start
  let M := completedJumpRawProcess i F ω start
  let hσ := isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)
  have hMt : Integrable (stoppedValue M (firstArrivalAfter (t : ℝ))) P := by
    have h := integrable_completedJumpRawProcess_firstArrivalAfter i F ω start t
    rw [← independentQuenchedLaw_eq_dynkin] at h
    exact h
  have hRt : Integrable (realizedUnfinishedCorrection i F ω start t) P :=
    integrable_realizedUnfinishedCorrection i F ω start t
  have hdecompT := stopped_continuous_process_ae_eq_completed_add_unfinished i F ω start t
  have hdecompS := stopped_continuous_process_ae_eq_completed_add_unfinished i F ω start s
  have hMcond := condExp_completedJumpRawProcess_firstArrivalAfter i F ω start hst
  have hsum := condExp_add hMt hRt hσ.measurableSpace
  have hchange := condExp_congr_ae (m := hσ.measurableSpace) hdecompT.symm
  filter_upwards [hchange, hsum, hMcond, hdecompS] with z hchangez hsumz hMcondz hdecompSz
  dsimp only [P, M] at hsumz
  change (independentQuenchedLaw ω start)[fun z =>
      stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (t : ℝ)) z +
        realizedUnfinishedCorrection i F ω start t z | hσ.measurableSpace] z =
    (independentQuenchedLaw ω start)[stoppedValue (completedJumpRawProcess i F ω start)
      (firstArrivalAfter (t : ℝ)) | hσ.measurableSpace] z +
    (independentQuenchedLaw ω start)[realizedUnfinishedCorrection i F ω start t |
      hσ.measurableSpace] z at hsumz
  rw [hchangez, hsumz, hMcondz, ← hdecompSz]
  abel


end

end SquareIce.FullPlaneWalk.CompletedArrival
