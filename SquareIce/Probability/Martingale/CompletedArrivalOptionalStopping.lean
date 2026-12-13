import SquareIce.Probability.Occupation.DeterministicTimeUnfinishedJump
import SquareIce.Probability.Stopping.SubordinatedFixedTimeMartingale
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Optional stopping at the first arrival strictly after a fixed time

The first part proves an unbounded optional-stopping theorem from a summable
stopping-time tail and a uniform conditional `L¹` bound on the martingale
increments.  The second part constructs the first-arrival index in `WithTop ℕ`, so
that explosive fibres carry the value `⊤` rather than an invalid finite
fallback, and identifies it with `N_s + 1` on the good clock fibres.

No real-time natural filtration or continuous-time martingale assertion is
made.  The measure and the outgoing skeleton are the original quenched ones.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.CompletedArrival

noncomputable section

/-- The `k`-th innovation which is executed before the extended stopping time. -/
def stoppedIncrement {Ω E : Type*} [MeasurableSpace Ω] [AddCommGroup E]
    (f : ℕ → Ω → E) (τ : Ω → WithTop ℕ) (k : ℕ) : Ω → E :=
  {ω | (k : WithTop ℕ) < τ ω}.indicator (f (k + 1) - f k)

lemma stoppedIncrement_of_eq {Ω E : Type*} [MeasurableSpace Ω] [AddCommGroup E]
    {f : ℕ → Ω → E} {τ : Ω → WithTop ℕ} {n k : ℕ} {ω : Ω}
    (hn : τ ω = (n : WithTop ℕ)) :
    stoppedIncrement f τ k ω =
      if k < n then (f (k + 1) - f k) ω else 0 := by
  simp only [stoppedIncrement, hn, Set.indicator_apply, Set.mem_ofPred_eq]
  norm_cast

lemma stoppedValue_eq_initial_add_tsum_stoppedIncrement_of_eq
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {f : ℕ → Ω → E} {τ : Ω → WithTop ℕ} {n : ℕ} {ω : Ω}
    (hn : τ ω = (n : WithTop ℕ)) :
    stoppedValue f τ ω = f 0 ω + ∑' k, stoppedIncrement f τ k ω := by
  classical
  have hzero : ∀ k ∉ Finset.range n, stoppedIncrement f τ k ω = 0 := by
    intro k hk
    rw [stoppedIncrement_of_eq hn, if_neg]
    exact Nat.not_lt.mpr (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))
  rw [tsum_eq_sum hzero]
  have hsum : (∑ k ∈ Finset.range n, stoppedIncrement f τ k ω) =
      ∑ k ∈ Finset.range n, (f (k + 1) - f k) ω := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [stoppedIncrement_of_eq hn, if_pos (Finset.mem_range.mp hk)]
  rw [hsum]
  simp only [stoppedValue, hn]
  change f n ω = f 0 ω + ∑ k ∈ Finset.range n, (f (k + 1) - f k) ω
  simp only [Pi.sub_apply]
  rw [Finset.sum_range_sub (fun k : ℕ => f k ω), add_sub_cancel]

variable {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℕ → Ω → E} {ℱ : Filtration ℕ m0} {τ : Ω → WithTop ℕ}
  [SigmaFiniteFiltration μ ℱ]

lemma measurableSet_stopped_gt (hτ : IsStoppingTime ℱ τ) (k : ℕ) :
    MeasurableSet[ℱ k] {ω | (k : WithTop ℕ) < τ ω} := by
  have hset : {ω | (k : WithTop ℕ) < τ ω} = {ω | τ ω ≤ (k : WithTop ℕ)}ᶜ := by
    ext ω
    simp
  rw [hset]
  exact (hτ k).compl

omit [SigmaFiniteFiltration μ ℱ] in
lemma integrable_stoppedIncrement (hf : Martingale f ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (k : ℕ) :
    Integrable (stoppedIncrement f τ k) μ := by
  apply Integrable.indicator ((hf.integrable (k + 1)).sub (hf.integrable k))
  exact ℱ.le k _ (measurableSet_stopped_gt hτ k)

lemma integral_stoppedIncrement (hf : Martingale f ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (k : ℕ) :
    ∫ ω, stoppedIncrement f τ k ω ∂μ = 0 := by
  have hA := measurableSet_stopped_gt hτ k
  rw [stoppedIncrement, integral_indicator (ℱ.le k _ hA)]
  simp only [Pi.sub_apply]
  rw [integral_sub (hf.integrable (k + 1)).integrableOn (hf.integrable k).integrableOn]
  rw [hf.setIntegral_eq (Nat.le_succ k) hA, sub_self]

omit [NormedSpace ℝ E] [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] in
lemma integral_norm_stoppedIncrement_le {C : ℝ} (hτ : IsStoppingTime ℱ τ)
    (hcond : ∀ (k : ℕ) (A : Set Ω), MeasurableSet[ℱ k] A →
      (∫ ω in A, ‖f (k + 1) ω - f k ω‖ ∂μ) ≤ C * μ.real A)
    (k : ℕ) :
    (∫ ω, ‖stoppedIncrement f τ k ω‖ ∂μ) ≤
      C * μ.real {ω | (k : WithTop ℕ) < τ ω} := by
  have hA := measurableSet_stopped_gt hτ k
  have heq : (fun ω => ‖stoppedIncrement f τ k ω‖) =
      {ω | (k : WithTop ℕ) < τ ω}.indicator (fun ω => ‖(f (k + 1) - f k) ω‖) := by
    funext ω
    by_cases hω : ω ∈ {ω | (k : WithTop ℕ) < τ ω} <;>
      simp [stoppedIncrement, Set.indicator_of_mem, Set.indicator_of_notMem, hω]
  rw [heq, integral_indicator (ℱ.le k _ hA)]
  exact hcond k _ hA

omit [NormedSpace ℝ E] [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] in
/-- For summability we only need the estimate on the events $\{τ>k\}$. -/
theorem summable_integral_norm_stoppedIncrement
    (hτ : IsStoppingTime ℱ τ) {C : ℝ}
    (hcond : ∀ (k : ℕ) (A : Set Ω), MeasurableSet[ℱ k] A →
      (∫ ω in A, ‖f (k + 1) ω - f k ω‖ ∂μ) ≤ C * μ.real A)
    (htail : Summable fun k : ℕ => μ.real {ω | (k : WithTop ℕ) < τ ω}) :
    Summable fun k => ∫ ω, ‖stoppedIncrement f τ k ω‖ ∂μ :=
  Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (integral_norm_stoppedIncrement_le hτ hcond) (htail.mul_left C)

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma tsum_lintegral_enorm_ne_top_of_summable_integral_norm
    {G : ℕ → Ω → E} (hG_int : ∀ k, Integrable (G k) μ)
    (hG_sum : Summable fun k => ∫ ω, ‖G k ω‖ ∂μ) :
    (∑' k, ∫⁻ ω, ‖G k ω‖ₑ ∂μ) ≠ ∞ := by
  have hlin (k : ℕ) : (∫⁻ ω, ‖G k ω‖ₑ ∂μ) = ‖∫ ω, ‖G k ω‖ ∂μ‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hG_int k).norm, ENNReal.coe_nnreal_eq, coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg (G k ω))]
    simp only [coe_nnnorm]
  rw [funext hlin]
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hG_sum.abs)

omit [NormedSpace ℝ E] in
/-- A pointwise infinite sum is integrable when all summands are integrable
and their integrated norms are summable. -/
lemma integrable_tsum_of_summable_integral_norm'
    {G : ℕ → Ω → E} (hG_int : ∀ k, Integrable (G k) μ)
    (hG_sum : Summable fun k => ∫ ω, ‖G k ω‖ ∂μ) :
    Integrable (fun ω => ∑' k, G k ω) μ := by
  refine ⟨AEStronglyMeasurable.tsum (fun k => (hG_int k).1), ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    (∫⁻ ω, ‖∑' k, G k ω‖ₑ ∂μ) ≤ ∫⁻ ω, ∑' k, ‖G k ω‖ₑ ∂μ := by
      apply lintegral_mono
      intro ω
      exact enorm_tsum_le_tsum_enorm
    _ = ∑' k, ∫⁻ ω, ‖G k ω‖ₑ ∂μ := lintegral_tsum (fun k => (hG_int k).1.enorm)
    _ < ∞ := lt_top_iff_ne_top.mpr
      (tsum_lintegral_enorm_ne_top_of_summable_integral_norm hG_int hG_sum)

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma stoppedValue_ae_eq_initial_add_tsum (f : ℕ → Ω → E) (hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    stoppedValue f τ =ᵐ[μ] fun ω => f 0 ω + ∑' k, stoppedIncrement f τ k ω := by
  filter_upwards [hfin] with ω hω
  lift τ ω to ℕ using hω with n hn
  exact stoppedValue_eq_initial_add_tsum_stoppedIncrement_of_eq hn.symm

omit [SigmaFiniteFiltration μ ℱ] in
/-- Integrability at a stopping time with summable tail under a uniform
conditional bound on the first absolute moment of each increment. -/
theorem integrable_stoppedValue_of_summable_tail
    (hf : Martingale f ℱ μ) (hτ : IsStoppingTime ℱ τ)
    (hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {C : ℝ}
    (hcond : ∀ (k : ℕ) (A : Set Ω), MeasurableSet[ℱ k] A →
      (∫ ω in A, ‖f (k + 1) ω - f k ω‖ ∂μ) ≤ C * μ.real A)
    (htail : Summable fun k : ℕ => μ.real {ω | (k : WithTop ℕ) < τ ω}) :
    Integrable (stoppedValue f τ) μ := by
  have hstop := stoppedValue_ae_eq_initial_add_tsum f hfin
  have hnorm := summable_integral_norm_stoppedIncrement hτ hcond htail
  have hsum : Integrable (fun ω => ∑' k, stoppedIncrement f τ k ω) μ :=
    integrable_tsum_of_summable_integral_norm'
      (integrable_stoppedIncrement hf hτ) hnorm
  exact ((hf.integrable 0).add hsum).congr hstop.symm

/-- The stopped expectation equals the initial expectation under the same
absolute stopped-variation hypotheses. -/
theorem integral_stoppedValue_of_summable_tail
    (hf : Martingale f ℱ μ) (hτ : IsStoppingTime ℱ τ)
    (hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {C : ℝ}
    (hcond : ∀ (k : ℕ) (A : Set Ω), MeasurableSet[ℱ k] A →
      (∫ ω in A, ‖f (k + 1) ω - f k ω‖ ∂μ) ≤ C * μ.real A)
    (htail : Summable fun k : ℕ => μ.real {ω | (k : WithTop ℕ) < τ ω}) :
    ∫ ω, stoppedValue f τ ω ∂μ = ∫ ω, f 0 ω ∂μ := by
  have hstop := stoppedValue_ae_eq_initial_add_tsum f hfin
  have hnorm := summable_integral_norm_stoppedIncrement hτ hcond htail
  have hint : ∀ k, Integrable (stoppedIncrement f τ k) μ :=
    integrable_stoppedIncrement hf hτ
  have hsum : Integrable (fun ω => ∑' k, stoppedIncrement f τ k ω) μ :=
    integrable_tsum_of_summable_integral_norm' hint hnorm
  calc
    (∫ ω, stoppedValue f τ ω ∂μ) =
        ∫ ω, (f 0 ω + ∑' k, stoppedIncrement f τ k ω) ∂μ := integral_congr_ae hstop
    _ = (∫ ω, f 0 ω ∂μ) + ∫ ω, (∑' k, stoppedIncrement f τ k ω) ∂μ :=
      integral_add (hf.integrable 0) hsum
    _ = (∫ ω, f 0 ω ∂μ) + ∑' k, ∫ ω, stoppedIncrement f τ k ω ∂μ := by
      rw [integral_tsum_of_summable_integral_norm hint hnorm]
    _ = ∫ ω, f 0 ω ∂μ := by simp [integral_stoppedIncrement hf hτ]

end

end SquareIce.FullPlaneWalk.CompletedArrival

namespace SquareIce.FullPlaneWalk.CompletedArrival

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk.DeterministicTime

noncomputable section

/-- The first arrival index strictly beyond `s`, with `⊤` on a fibre having no
such arrival.  The extended value is essential: no finite default on the
no-witness fibre could be a stopping time for every finite horizon. -/
def firstArrivalAfter (s : ℝ) (z : RateTwoClockSpace × (ℕ → Choice)) : WithTop ℕ := by
  classical
  exact if h : ∃ n, s < SquareIce.PoissonRestart.arrival quenchedGap n z then
    (Nat.find h : WithTop ℕ)
  else ⊤

lemma firstArrivalAfter_le_iff (s : ℝ) (z : RateTwoClockSpace × (ℕ → Choice)) (n : ℕ) :
    firstArrivalAfter s z ≤ (n : WithTop ℕ) ↔
      ∃ k ≤ n, s < SquareIce.PoissonRestart.arrival quenchedGap k z := by
  unfold firstArrivalAfter
  split_ifs with h
  · constructor
    · intro hle
      have hfind : Nat.find h ≤ n := by exact_mod_cast hle
      exact ⟨Nat.find h, hfind, Nat.find_spec h⟩
    · rintro ⟨k, hkn, hk⟩
      exact_mod_cast (Nat.find_le hk).trans hkn
  · simp only [WithTop.top_le_iff, WithTop.natCast_ne_top, false_iff]
    push Not
    intro k _hk
    exact le_of_not_gt fun hs => h ⟨k, hs⟩

lemma measurable_eval_piLE (a i : ℕ) (hi : i ≤ a) :
    Measurable[Filtration.piLE a (X := fun _ : ℕ => ℝ)] (fun T : ℕ → ℝ => T i) := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  have hm : Measurable (fun h : (j : ↥(Finset.Iic a)) → ℝ =>
      h ⟨i, by simpa using hi⟩) := measurable_pi_apply _
  exact hm.comp (Measurable.of_comap_le le_rfl)

lemma measurable_arrival_piLE {a k : ℕ} (hk : k ≤ a + 1) :
    Measurable[Filtration.piLE a (X := fun _ : ℕ => ℝ)]
      (fun T : ℕ → ℝ => SquareIce.PoissonRestart.arrival (fun i T => T i) k T) := by
  unfold SquareIce.PoissonRestart.arrival
  apply Finset.measurable_sum
  intro i hi
  apply measurable_eval_piLE
  exact Nat.le_of_lt_succ ((Finset.mem_range.mp hi).trans_le hk)

lemma measurable_quenchedArrival {a k : ℕ} (hk : k ≤ a + 1) :
    Measurable[completedJumpFiltration (a + 1)]
      (fun z : RateTwoClockSpace × (ℕ → Choice) =>
        SquareIce.PoissonRestart.arrival quenchedGap k z) := by
  change Measurable[(Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
    (Filtration.piLE a (X := fun _ : ℕ => Choice))]
      (fun z : RateTwoClockSpace × (ℕ → Choice) =>
        SquareIce.PoissonRestart.arrival quenchedGap k z)
  exact (measurable_arrival_piLE hk).comp (Measurable.of_comap_le le_sup_left)

/-- The first arrival after a nonnegative deterministic time is an exact
stopping time for the completed clock/choice filtration. -/
theorem isStoppingTime_firstArrivalAfter {s : ℝ} (hs : 0 ≤ s) :
    IsStoppingTime completedJumpFiltration (firstArrivalAfter s) := by
  intro n
  cases n with
  | zero =>
      have hempty : {z | firstArrivalAfter s z ≤ ((0 : ℕ) : WithTop ℕ)} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [firstArrivalAfter_le_iff]
        simp only [Nat.le_zero, exists_eq_left]
        simp [SquareIce.PoissonRestart.arrival, hs]
      change MeasurableSet[completedJumpFiltration 0]
        {z | firstArrivalAfter s z ≤ ((0 : ℕ) : WithTop ℕ)}
      rw [hempty]
      exact @MeasurableSet.empty _ (completedJumpFiltration 0)
  | succ a =>
      have hset : {z | firstArrivalAfter s z ≤ ((a + 1 : ℕ) : WithTop ℕ)} =
          ⋃ k ∈ Finset.range (a + 2),
            {z | s < SquareIce.PoissonRestart.arrival quenchedGap k z} := by
        ext z
        change firstArrivalAfter s z ≤ ((a + 1 : ℕ) : WithTop ℕ) ↔ _
        rw [firstArrivalAfter_le_iff]
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range, Nat.lt_succ_iff]
        constructor
        · rintro ⟨k, hk, hks⟩
          exact ⟨k, by omega, hks⟩
        · rintro ⟨k, hk, hks⟩
          exact ⟨k, by omega, hks⟩
      change MeasurableSet[completedJumpFiltration (a + 1)]
        {z | firstArrivalAfter s z ≤ ((a + 1 : ℕ) : WithTop ℕ)}
      rw [hset]
      apply MeasurableSet.biUnion (Set.to_countable _)
      intro k hk
      exact (measurable_quenchedArrival (a := a)
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) measurableSet_Ioi

end

end SquareIce.FullPlaneWalk.CompletedArrival

namespace SquareIce.FullPlaneWalk.CompletedArrival

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk.DeterministicTime

noncomputable section

lemma monotone_quenchedArrival (z : RateTwoClockSpace × (ℕ → Choice))
    (hg : GoodRateTwoGaps z.1) :
    Monotone (fun n => SquareIce.PoissonRestart.arrival quenchedGap n z) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [SquareIce.PoissonRestart.arrival_succ]
  exact le_add_of_nonneg_right (hg.positive n).le

/-- On a good fixed straddle, the first-arrival stopping time is exactly
`k+1`; there is no `AE holding realization` premise. -/
theorem firstArrivalAfter_eq_of_quenchedStraddle
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    {s : ℝ} {k : ℕ} (hk : z ∈ quenchedStraddle s k) :
    firstArrivalAfter s z = ((k + 1 : ℕ) : WithTop ℕ) := by
  classical
  have hex : ∃ n, s < SquareIce.PoissonRestart.arrival quenchedGap n z :=
    ⟨k + 1, hk.2⟩
  rw [firstArrivalAfter, dif_pos hex]
  change ((Nat.find hex : ℕ) : WithTop ℕ) = ((k + 1 : ℕ) : WithTop ℕ)
  norm_cast
  apply (Nat.find_eq_iff hex).2
  constructor
  · exact hk.2
  · intro n hn
    have hnk : n ≤ k := by omega
    exact not_lt_of_ge ((monotone_quenchedArrival z hg hnk).trans hk.1)

lemma mem_quenchedStraddle_count (z : RateTwoClockSpace × (ℕ → Choice))
    (hg : GoodRateTwoGaps z.1) {s : ℝ} (hs : 0 ≤ s) :
    z ∈ quenchedStraddle s ((goodJumpClock z.1 hg).count s) := by
  let c := goodJumpClock z.1 hg
  let k := c.count s
  change SquareIce.PoissonRestart.arrival quenchedGap k z ≤ s ∧
    s < SquareIce.PoissonRestart.arrival quenchedGap (k + 1) z
  constructor
  · cases hk : k with
    | zero => simp [SquareIce.PoissonRestart.arrival, hs]
    | succ n =>
        have hc : c.count s = n + 1 := hk
        have hprev := ((c.count_eq_succ_iff s n).1 hc).1
        change SquareIce.PoissonRestart.arrival quenchedGap (n + 1) z ≤ s
        rw [poissonArrival_succ_eq_fullPlane]
        exact hprev
  · rw [poissonArrival_succ_eq_fullPlane]
    exact c.lt_jumpTime_count s

/-- The finite value of the stopping time is the actual canonical count plus
one on every good fibre. -/
theorem firstArrivalAfter_eq_canonicalCount_add_one
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1) (s : ℝ≥0) :
    firstArrivalAfter (s : ℝ) z =
      ((SquareIce.FixedTimePoisson.count SquareIce.FixedTimePoisson.canonicalGap s z.1 + 1 : ℕ) :
        WithTop ℕ) := by
  have hk := mem_quenchedStraddle_count z hg s.coe_nonneg
  rw [firstArrivalAfter_eq_of_quenchedStraddle z hg hk]
  norm_cast
  exact congrArg (· + 1) (ClockBridge.canonical_count_eq_goodJumpClock_count z.1 hg s).symm

lemma ae_goodRateTwoGaps_dynkin (ω : Environment) (start : Lattice) :
    ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, GoodRateTwoGaps z.1 := by
  rw [← independentQuenchedLaw_eq_dynkin]
  exact Measure.quasiMeasurePreserving_fst.ae ClockBridge.ae_goodRateTwoGaps

theorem firstArrivalAfter_ne_top_ae (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start,
      firstArrivalAfter (s : ℝ) z ≠ ⊤ := by
  filter_upwards [ae_goodRateTwoGaps_dynkin ω start] with z hg
  rw [firstArrivalAfter_eq_canonicalCount_add_one z hg s]
  exact WithTop.natCast_ne_top _

end

end SquareIce.FullPlaneWalk.CompletedArrival

namespace SquareIce.FullPlaneWalk.CompletedArrival

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk.DeterministicTime

noncomputable section

/-- A finite stopping index has summable real tail masses whenever its untop
representative is integrable.  This is the discrete layer-cake tail estimate. -/
lemma summable_tail_of_integrable_untopD {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → WithTop ℕ}
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hint : Integrable (fun ω => (((τ ω).untopD 0 : ℕ) : ℝ)) P) :
    Summable fun k : ℕ => P.real {ω | (k : WithTop ℕ) < τ ω} := by
  let _ : MeasureSpace Ω := ⟨P⟩
  have hnonneg : 0 ≤ fun ω => (((τ ω).untopD 0 : ℕ) : ℝ) := by
    intro ω
    exact Nat.cast_nonneg _
  have ht := ProbabilityTheory.tsum_prob_mem_Ioi_lt_top hint hnonneg
  apply (ENNReal.summable_toReal ht.ne).congr
  intro k
  have hsets : {ω | (((τ ω).untopD 0 : ℕ) : ℝ) ∈ Set.Ioi (k : ℝ)} =ᵐ[P]
      {ω | (k : WithTop ℕ) < τ ω} := by
    filter_upwards [hfin] with ω hω
    lift τ ω to ℕ using hω with n hn
    apply propext
    change (k : ℝ) < (((τ ω).untopD 0 : ℕ) : ℝ) ↔ (k : WithTop ℕ) < τ ω
    rw [← hn]
    dsimp only [WithTop.untopD]
    norm_cast
    change k < n ↔ (k : WithTop ℕ) < (n : WithTop ℕ)
    exact WithTop.coe_lt_coe.symm
  exact measureReal_congr hsets

lemma integrable_canonicalCount_dynkin (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Integrable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      (SquareIce.FixedTimePoisson.count SquareIce.FixedTimePoisson.canonicalGap s z.1 : ℝ))
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let N := fun z : RateTwoClockSpace × (ℕ → Choice) =>
    SquareIce.FixedTimePoisson.count SquareIce.FixedTimePoisson.canonicalGap s z.1
  have hbase : HasLaw (fun g : RateTwoClockSpace =>
      SquareIce.FixedTimePoisson.count SquareIce.FixedTimePoisson.canonicalGap s g)
      (poissonMeasure (2 * s)) dynkinRateTwoGapLaw := by
    simpa [SquareIce.FixedTimePoisson.canonicalGapMeasure, dynkinRateTwoGapLaw] using
      (SquareIce.FixedTimePoisson.hasLaw_canonicalCount s)
  have hfst : HasLaw (fun z : RateTwoClockSpace × (ℕ → Choice) => z.1)
      dynkinRateTwoGapLaw P := by
    exact MeasureTheory.measurePreserving_fst.hasLaw
  have hN : HasLaw N (poissonMeasure (2 * s)) P := by
    simpa only [N, Function.comp_def] using hbase.comp hfst
  have hg : AEStronglyMeasurable (fun n : ℕ => (n : ℝ)) (P.map N) := by
    rw [hN.map_eq]
    exact (measurable_of_countable _).aestronglyMeasurable
  change Integrable (fun z => (N z : ℝ)) P
  apply (integrable_map_measure hg hN.aemeasurable).1
  rw [hN.map_eq]
  exact integrable_natCast_poissonMeasure_two_mul s

lemma integrable_untopD_firstArrivalAfter (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Integrable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      (((firstArrivalAfter (s : ℝ) z).untopD 0 : ℕ) : ℝ))
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  have hN := (integrable_canonicalCount_dynkin ω start s).add (integrable_const 1)
  apply hN.congr
  filter_upwards [ae_goodRateTwoGaps_dynkin ω start] with z hg
  change (SquareIce.FixedTimePoisson.count SquareIce.FixedTimePoisson.canonicalGap s z.1 : ℝ) + 1 =
    (((firstArrivalAfter (s : ℝ) z).untopD 0 : ℕ) : ℝ)
  rw [firstArrivalAfter_eq_canonicalCount_add_one z hg s]
  change (SquareIce.FixedTimePoisson.count SquareIce.FixedTimePoisson.canonicalGap s z.1 : ℝ) + 1 =
    ((SquareIce.FixedTimePoisson.count SquareIce.FixedTimePoisson.canonicalGap s z.1 + 1 : ℕ) : ℝ)
  norm_cast

lemma summable_tail_firstArrivalAfter (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < firstArrivalAfter (s : ℝ) z} :=
  summable_tail_of_integrable_untopD
    (firstArrivalAfter_ne_top_ae ω start s)
    (integrable_untopD_firstArrivalAfter ω start s)

/-- On the `k`-th good straddle, optional stopping evaluates the actual
completed-jump process at exactly `k+1`. -/
theorem stoppedValue_completedJumpRawProcess_straddle
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} {k : ℕ} (hk : z ∈ quenchedStraddle s k) :
    stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter s) z =
      completedJumpRawProcess i F ω start (k + 1) z := by
  change completedJumpRawProcess i F ω start ((firstArrivalAfter s z).untopA) z =
    completedJumpRawProcess i F ω start (k + 1) z
  rw [firstArrivalAfter_eq_of_quenchedStraddle z hg hk]
  rfl

end

end SquareIce.FullPlaneWalk.CompletedArrival

namespace SquareIce.FullPlaneWalk.CompletedArrival

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk.DeterministicTime

noncomputable section

/-- The pathwise scalar part of the one-jump conditional-energy bound. -/
def completedJumpScalarBound (F : BoundedObservable) : ℝ :=
  1 + 2 * F.bound + (1 + 8 * F.bound) / 2

lemma norm_nextCorrectedIncrement_le' (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {a : ℕ}
    (h : (j : ↥(Finset.Iic a)) → Choice) (c : Choice) :
    ‖nextCorrectedIncrement i F ω start h c‖ ≤ completedJumpScalarBound F := by
  let η := translate (prefixState start h) ω
  have hdrift : ‖(drift i η + complexEnvironmentGenerator F.toFun η) / 2‖ ≤
      (1 + 8 * F.bound) / 2 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (norm_add_le _ _).trans
      (add_le_add (norm_drift i _) (norm_complexEnvironmentGenerator_le_of_bound
        F.toFun F.norm_le _))
  unfold nextCorrectedIncrement
  change ‖latticeCoordinate i (spatialJump c) + F.toFun (translate (prefixState start h + spatialJump c) ω) -
    F.toFun η - (drift i η + complexEnvironmentGenerator F.toFun η) / 2‖ ≤ _
  calc
    _ ≤ ‖latticeCoordinate i (spatialJump c)‖ +
          ‖F.toFun (translate (prefixState start h + spatialJump c) ω)‖ +
          ‖F.toFun η‖ + ‖(drift i η + complexEnvironmentGenerator F.toFun η) / 2‖ := by
      have h₁ := norm_sub_le
        (latticeCoordinate i (spatialJump c) +
          F.toFun (translate (prefixState start h + spatialJump c) ω) - F.toFun η)
        ((drift i η + complexEnvironmentGenerator F.toFun η) / 2)
      have h₂ := norm_sub_le
        (latticeCoordinate i (spatialJump c) +
          F.toFun (translate (prefixState start h + spatialJump c) ω)) (F.toFun η)
      have h₃ := norm_add_le (latticeCoordinate i (spatialJump c))
        (F.toFun (translate (prefixState start h + spatialJump c) ω))
      linarith
    _ ≤ 1 + F.bound + F.bound + (1 + 8 * F.bound) / 2 := by
      exact add_le_add
        (add_le_add
          (add_le_add (norm_latticeCoordinate_spatialJump i c) (F.norm_le _)) (F.norm_le _))
        hdrift
    _ = completedJumpScalarBound F := by rw [completedJumpScalarBound]; ring

/-- The first absolute holding moment is finite, and this common value is the
only unbounded factor in the uniform conditional increment estimate. -/
def completedJumpConditionalBound (F : BoundedObservable) : ℝ :=
  completedJumpScalarBound F +
    (∫ r, ‖rateTwoCenteredValue r‖ ∂expMeasure (2 : ℝ)) * (1 + 8 * F.bound)

lemma integral_norm_completedJumpNextInnovation_le (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {a : ℕ}
    (p : ((i : ↥(Finset.Iic a)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice)) :
    (∫ y, ‖completedJumpNextInnovation i F ω start (a := a) (p, y)‖
      ∂completedJumpNextKernel ω start a p) ≤ completedJumpConditionalBound F := by
  let J : Choice → ℂ := nextCorrectedIncrement i F ω start p.2
  let d : ℂ := continuousCorrectedDrift i F ω start (prefixChoices p.2) (a + 1)
  let K := completedJumpNextKernel ω start a p
  have hK : K = (expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2) := by
    dsimp [K, completedJumpNextKernel]
    rw [Kernel.prod_apply]
    rfl
  have hJ : Integrable (fun z : ℝ × Choice => J z.2)
      ((expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2)) :=
    (Integrable.of_finite : Integrable J (nextChoiceKernel ω start a p.2)).comp_snd
      (expMeasure (2 : ℝ))
  have hHd : Integrable (fun z : ℝ × Choice => rateTwoCenteredValue z.1 * d)
      ((expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2)) :=
    (integrable_rateTwoCenteredValue.mul_const d).comp_fst
      (nextChoiceKernel ω start a p.2)
  have hH : Integrable (fun y => ‖completedJumpNextInnovation i F ω start (a := a) (p, y)‖) K := by
    rw [hK]
    apply Integrable.norm
    exact hJ.add hHd
  have hV : Integrable (fun z : ℝ × Choice => ‖rateTwoCenteredValue z.1‖)
      ((expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2)) :=
    integrable_rateTwoCenteredValue.norm.comp_fst (nextChoiceKernel ω start a p.2)
  have hbound : Integrable (fun z : ℝ × Choice =>
      completedJumpScalarBound F + ‖rateTwoCenteredValue z.1‖ * (1 + 8 * F.bound)) K := by
    rw [hK]
    exact (integrable_const _).add (hV.mul_const _)
  calc
    (∫ y, ‖completedJumpNextInnovation i F ω start (a := a) (p, y)‖ ∂K) ≤
        ∫ y, (completedJumpScalarBound F +
          ‖rateTwoCenteredValue y.1‖ * (1 + 8 * F.bound)) ∂K := by
      apply integral_mono_ae hH hbound
      apply ae_of_all
      intro y
      calc
        _ ≤ ‖J y.2‖ + ‖rateTwoCenteredValue y.1 * d‖ := norm_add_le _ _
        _ ≤ completedJumpScalarBound F +
            ‖rateTwoCenteredValue y.1‖ * (1 + 8 * F.bound) := by
          apply add_le_add (norm_nextCorrectedIncrement_le' i F ω start p.2 y.2)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_continuousCorrectedDrift_le i F ω start _ _)
            (norm_nonneg _)
    _ = completedJumpScalarBound F +
          (∫ r, ‖rateTwoCenteredValue r‖ ∂expMeasure (2 : ℝ)) * (1 + 8 * F.bound) := by
      rw [hK, integral_add (integrable_const _) (hV.mul_const _), integral_const,
        integral_mul_const]
      have hfst := integral_fun_fst (μ := expMeasure (2 : ℝ))
        (ν := nextChoiceKernel ω start a p.2) (fun r => ‖rateTwoCenteredValue r‖)
      rw [hfst]
      simp only [probReal_univ, one_smul]
    _ = completedJumpConditionalBound F := rfl

lemma condExp_norm_rawContinuousDynkinInnovation_succ_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (a : ℕ) :
    (dynkinQuenchedClockSkeletonLaw ω start)[
      fun z => ‖rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1)‖ |
        (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE a (X := fun _ : ℕ => Choice))] ≤ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start]
      fun _ => completedJumpConditionalBound F := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let X := completedJumpPrefix a
  let Y := completedJumpNext a
  let H := completedJumpNextInnovation i F ω start (a := a)
  have hfun : (fun z => ‖rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1)‖) =
      (fun z => ‖H (X z, Y z)‖) := by
    funext z
    rw [show H (X z, Y z) = rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1) from
      completedJumpNextInnovation_apply i F ω start z]
  have hfi : Integrable (fun z => ‖H (X z, Y z)‖) P := by
    rw [← hfun]
    exact (integrable_rawContinuousDynkinInnovation i F ω start (a + 1)).norm
  have hX : Measurable X := by unfold X completedJumpPrefix; fun_prop
  have hY : Measurable Y := by unfold Y completedJumpNext; fun_prop
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := P) (X := X) (Y := Y) (f := fun q => ‖H q‖)
    hX hY.aemeasurable (stronglyMeasurable_completedJumpNextInnovation i F ω start).norm hfi
  have hdist : condDistrib Y X P =ᵐ[P.map X] completedJumpNextKernel ω start a :=
    condDistrib_completedJumpNext ω start a
  have hdist' : ∀ᵐ z ∂P, condDistrib Y X P (X z) =
      completedJumpNextKernel ω start a (X z) := ae_of_ae_map hX.aemeasurable hdist
  rw [hfun, completedJumpPast_eq_comap_prefix]
  change P[fun z => ‖H (X z, Y z)‖ | MeasurableSpace.comap X inferInstance] ≤ᵐ[P]
    fun _ => completedJumpConditionalBound F
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk]
  exact integral_norm_completedJumpNextInnovation_le i F ω start (X z)

end

end SquareIce.FullPlaneWalk.CompletedArrival

namespace SquareIce.FullPlaneWalk.CompletedArrival

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk.DeterministicTime

noncomputable section

lemma completedJumpConditionalBound_nonneg (F : BoundedObservable) (ω : Environment) :
    0 ≤ completedJumpConditionalBound F := by
  have hB : 0 ≤ F.bound := (norm_nonneg (F.toFun ω)).trans (F.norm_le _)
  have hS : 0 ≤ completedJumpScalarBound F := by
    unfold completedJumpScalarBound
    positivity
  unfold completedJumpConditionalBound
  exact add_nonneg hS (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity))

lemma norm_correctedSkeletonInnovation_zero_le' (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) :
    ‖correctedSkeletonInnovation i F ω start C 0‖ ≤ completedJumpScalarBound F := by
  have heq : correctedSkeletonMartingale i F ω start C 1 =
      correctedSkeletonInnovation i F ω start C 0 := by
    rw [show 1 = 0 + 1 by omega, correctedSkeletonMartingale_succ_eq_add_innovation,
      correctedSkeletonMartingale_zero, zero_add]
  rw [← heq]
  have h := norm_correctedSkeletonMartingale_le i F ω start C 1
  simpa only [Nat.cast_one, one_mul] using
    (show ‖correctedSkeletonMartingale i F ω start C 1‖ ≤ completedJumpScalarBound F by
      unfold completedJumpScalarBound
      convert h using 1
      ring)

lemma integral_norm_rateTwoCenteredHolding_zero :
    (∫ T : RateTwoClockSpace, ‖rateTwoCenteredHolding T 0‖ ∂dynkinRateTwoGapLaw) =
      ∫ r, ‖rateTwoCenteredValue r‖ ∂expMeasure (2 : ℝ) := by
  have hlaw := hasLaw_dynkinRateTwoGapLaw_apply 0
  have hm : AEStronglyMeasurable (fun r => ‖rateTwoCenteredValue r‖) (expMeasure (2 : ℝ)) :=
    (Complex.measurable_ofReal.comp (measurable_const.sub measurable_id)).norm.aestronglyMeasurable
  have h := hlaw.integral_comp (f := fun r => ‖rateTwoCenteredValue r‖) hm
  simpa only [Function.comp_def, rateTwoCenteredHolding, rateTwoCenteredValue] using h

lemma integral_norm_rawContinuousDynkinInnovation_zero_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    (∫ z : RateTwoClockSpace × (ℕ → Choice),
      ‖rawContinuousDynkinInnovation z.1 i F ω start z.2 0‖
      ∂dynkinQuenchedClockSkeletonLaw ω start) ≤ completedJumpConditionalBound F := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hJ : Integrable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      correctedSkeletonInnovation i F ω start z.2 0) P :=
    (integrable_correctedSkeletonInnovation i F ω start 0).comp_snd dynkinRateTwoGapLaw
  have hV : Integrable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      ‖rateTwoCenteredHolding z.1 0‖) P :=
    (integrable_rateTwoCenteredHolding 0).norm.comp_fst (skeletonLaw ω start)
  have hH : Integrable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      ‖rawContinuousDynkinInnovation z.1 i F ω start z.2 0‖) P :=
    (hJ.add ((integrable_rateTwoCenteredHolding 0).mul_prod
      (integrable_continuousCorrectedDrift i F ω start 0))).norm
  have hbound : Integrable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      completedJumpScalarBound F + ‖rateTwoCenteredHolding z.1 0‖ * (1 + 8 * F.bound)) P := by
    exact (integrable_const _).add (hV.mul_const _)
  calc
    (∫ z, ‖rawContinuousDynkinInnovation z.1 i F ω start z.2 0‖ ∂P) ≤
        ∫ z, (completedJumpScalarBound F + ‖rateTwoCenteredHolding z.1 0‖ *
          (1 + 8 * F.bound)) ∂P := by
      apply integral_mono_ae hH hbound
      apply ae_of_all
      intro z
      calc
        _ ≤ ‖correctedSkeletonInnovation i F ω start z.2 0‖ +
            ‖rateTwoCenteredHolding z.1 0 * continuousCorrectedDrift i F ω start z.2 0‖ :=
          norm_add_le _ _
        _ ≤ completedJumpScalarBound F +
            ‖rateTwoCenteredHolding z.1 0‖ * (1 + 8 * F.bound) := by
          apply add_le_add (norm_correctedSkeletonInnovation_zero_le' i F ω start z.2)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_continuousCorrectedDrift_le i F ω start _ _)
            (norm_nonneg _)
    _ = completedJumpScalarBound F +
          (∫ T : RateTwoClockSpace, ‖rateTwoCenteredHolding T 0‖ ∂dynkinRateTwoGapLaw) *
            (1 + 8 * F.bound) := by
      rw [integral_add (integrable_const _) (hV.mul_const _), integral_const,
        integral_mul_const]
      have hfst : (∫ z : RateTwoClockSpace × (ℕ → Choice),
          ‖rateTwoCenteredHolding z.1 0‖ ∂P) =
          (skeletonLaw ω start).real Set.univ •
            ∫ T : RateTwoClockSpace, ‖rateTwoCenteredHolding T 0‖ ∂dynkinRateTwoGapLaw := by
        dsimp [P, dynkinQuenchedClockSkeletonLaw]
        exact integral_fun_fst (fun T => ‖rateTwoCenteredHolding T 0‖)
      rw [hfst]
      simp only [probReal_univ, one_smul]
    _ = completedJumpConditionalBound F := by
      unfold completedJumpConditionalBound
      rw [integral_norm_rateTwoCenteredHolding_zero]

lemma completedJumpRawProcess_diff_eq (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (k : ℕ) :
    (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      completedJumpRawProcess i F ω start (k + 1) z - completedJumpRawProcess i F ω start k z) =
    (fun z => rawContinuousDynkinInnovation z.1 i F ω start z.2 k) := by
  funext z
  simp [completedJumpRawProcess, Finset.sum_range_succ]

lemma setIntegral_norm_completedJumpIncrement_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) (A : Set (RateTwoClockSpace × (ℕ → Choice)))
    (hA : MeasurableSet[completedJumpFiltration k] A) :
    (∫ z in A, ‖completedJumpRawProcess i F ω start (k + 1) z -
      completedJumpRawProcess i F ω start k z‖ ∂dynkinQuenchedClockSkeletonLaw ω start) ≤
      completedJumpConditionalBound F * (dynkinQuenchedClockSkeletonLaw ω start).real A := by
  rw [show (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      ‖completedJumpRawProcess i F ω start (k + 1) z - completedJumpRawProcess i F ω start k z‖) =
      (fun z => ‖rawContinuousDynkinInnovation z.1 i F ω start z.2 k‖) by
    funext z
    rw [show completedJumpRawProcess i F ω start (k + 1) z -
      completedJumpRawProcess i F ω start k z =
        rawContinuousDynkinInnovation z.1 i F ω start z.2 k from
      congrFun (completedJumpRawProcess_diff_eq i F ω start k) z]]
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let _ : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let _ : IsFiniteMeasure P := by dsimp [P]; infer_instance
  let _ : SigmaFiniteFiltration P completedJumpFiltration := inferInstance
  cases k with
  | zero =>
      have hAbot : MeasurableSet[⊥] A := hA
      rcases MeasurableSpace.measurableSet_bot_iff.mp hAbot with rfl | rfl
      · simp
      · simp only [Measure.restrict_univ, probReal_univ, mul_one]
        exact integral_norm_rawContinuousDynkinInnovation_zero_le i F ω start
  | succ a =>
      change MeasurableSet[(Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
        (Filtration.piLE a (X := fun _ : ℕ => Choice))] A at hA
      have hcm := condExp_norm_rawContinuousDynkinInnovation_succ_le i F ω start a
      let m : MeasurableSpace (RateTwoClockSpace × (ℕ → Choice)) :=
        (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE a (X := fun _ : ℕ => Choice))
      have hm : m ≤ (Prod.instMeasurableSpace :
        MeasurableSpace ((ℕ → ℝ) × (ℕ → Choice))) := completedJumpFiltration.le (a + 1)
      let _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
      let _ : SigmaFinite (P.trim hm) := inferInstance
      calc
        (∫ z in A, ‖rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1)‖ ∂P) =
            ∫ z in A, P[fun z => ‖rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1)‖ |
              (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
                (Filtration.piLE a (X := fun _ : ℕ => Choice))] z ∂P := by
          symm
          exact setIntegral_condExp hm
            (integrable_rawContinuousDynkinInnovation i F ω start (a + 1)).norm hA
        _ ≤ ∫ _z in A, completedJumpConditionalBound F ∂P := by
          exact setIntegral_mono_ae integrable_condExp.integrableOn
            (integrable_const _).integrableOn hcm
        _ = completedJumpConditionalBound F * P.real A := by
          rw [setIntegral_const]
          simp [mul_comm]

end

end SquareIce.FullPlaneWalk.CompletedArrival

namespace SquareIce.FullPlaneWalk.CompletedArrival

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk.DeterministicTime

noncomputable section

/-- **Completed-arrival optional stopping, integrability.**  The stopped value
uses the first arrival strictly after `s`, which is finite almost surely and
is an exact stopping time for the completed-prefix filtration. -/
theorem integrable_completedJumpRawProcess_firstArrivalAfter
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Integrable (stoppedValue (completedJumpRawProcess i F ω start)
      (firstArrivalAfter (s : ℝ))) (dynkinQuenchedClockSkeletonLaw ω start) := by
  exact integrable_stoppedValue_of_summable_tail
    (martingale_completedJumpRawProcess i F ω start)
    (isStoppingTime_firstArrivalAfter s.coe_nonneg)
    (firstArrivalAfter_ne_top_ae ω start s)
    (setIntegral_norm_completedJumpIncrement_le i F ω start)
    (summable_tail_firstArrivalAfter ω start s)

/-- **Completed-arrival optional stopping, expectation.**  Unlike the previous
fixed completed-time theorem, the endpoint here is the genuinely unbounded
random clock index `N_s + 1`.  The proof uses absolute stopped variation and
adds no real-time martingale claim. -/
theorem integral_completedJumpRawProcess_firstArrivalAfter
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    (∫ z, stoppedValue (completedJumpRawProcess i F ω start)
      (firstArrivalAfter (s : ℝ)) z ∂dynkinQuenchedClockSkeletonLaw ω start) = 0 := by
  have h := integral_stoppedValue_of_summable_tail
    (martingale_completedJumpRawProcess i F ω start)
    (isStoppingTime_firstArrivalAfter s.coe_nonneg)
    (firstArrivalAfter_ne_top_ae ω start s)
    (setIntegral_norm_completedJumpIncrement_le i F ω start)
    (summable_tail_firstArrivalAfter ω start s)
  rw [h]
  simp [completedJumpRawProcess]

end

end SquareIce.FullPlaneWalk.CompletedArrival
