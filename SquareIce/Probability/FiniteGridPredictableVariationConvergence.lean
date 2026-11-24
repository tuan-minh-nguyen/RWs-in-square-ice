import SquareIce.Probability.ContinuousNaturalTimeGridCovariation
import SquareIce.Probability.CompletedJumpStoppedBracket

set_option maxHeartbeats 1000000

/-!
# Stopped predictable variation on actual continuous-natural-time grids

For a real discrete martingale we use the cumulative conditional variance
`A_n = Σ_{k<n} E[(X_{k+1}-X_k)^2 | ℱ_k]`.  Stopping just before the first
shifted variation exceeds a real cap gives a uniform stopped second-moment
bound.  The usual `L¹` martingale convergence theorem then gives convergence
on the event that the cumulative variation has a finite limit.

The exported application is to a continuous real linear observation of the
actual normalized continuous corrected path sampled at `s + n δ`, with its
joint natural-path filtration and independent quenched law.  Every real-time
increment, including unfinished current corrections, remains in the
conditional variance.  This is a finite-grid convergence theorem only: it
constructs no continuous bracket, takes no mesh limit, and proves neither
normalization to deterministic covariance nor tightness/FCLT.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableConvergence

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.JointNormalizedCovariation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
  {N : Filtration ℕ m0} {X : ℕ → Ω → ℝ}

/-- Cumulative conditional quadratic variation of a real process on a
countable grid.  The `k`-th summand is measurable for the `k`-th past. -/
noncomputable def gridPredictableQuadraticVariation
    (P : Measure Ω) (N : Filtration ℕ m0) (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun n z => ∑ k ∈ range n, P[fun w => (X (k + 1) w - X k w) ^ 2 | N k] z

private lemma gridVariation_zero (z : Ω) :
    gridPredictableQuadraticVariation P N X 0 z = 0 := by
  simp [gridPredictableQuadraticVariation]

private lemma gridVariation_succ (n : ℕ) :
    gridPredictableQuadraticVariation P N X (n + 1) =
      gridPredictableQuadraticVariation P N X n +
        P[fun w => (X (n + 1) w - X n w) ^ 2 | N n] := by
  funext z
  simp [gridPredictableQuadraticVariation, sum_range_succ, Pi.add_apply]

private lemma adapted_gridVariation_succ :
    StronglyAdapted N (fun n => gridPredictableQuadraticVariation P N X (n + 1)) := by
  intro n
  have heq : gridPredictableQuadraticVariation P N X (n + 1) =
      ∑ k ∈ range (n + 1), P[fun w => (X (k + 1) w - X k w) ^ 2 | N k] := by
    funext z
    simp [gridPredictableQuadraticVariation]
  change StronglyMeasurable[N n] (gridPredictableQuadraticVariation P N X (n + 1))
  rw [heq]
  apply Finset.stronglyMeasurable_sum
  intro k hk
  have hkn : k ≤ n := by
    simp only [Finset.mem_range] at hk
    omega
  exact stronglyMeasurable_condExp.mono (N.mono hkn)

private lemma integrable_gridVariation [IsProbabilityMeasure P] (n : ℕ) :
    Integrable (gridPredictableQuadraticVariation P N X n) P := by
  unfold gridPredictableQuadraticVariation
  exact integrable_finsetSum _ (fun k _ => integrable_condExp)

private lemma gridVariation_nonneg_ae [IsProbabilityMeasure P] (n : ℕ) :
    0 ≤ᵐ[P] gridPredictableQuadraticVariation P N X n := by
  have h : ∀ᵐ z ∂P, ∀ k : ℕ, 0 ≤ P[fun w => (X (k + 1) w - X k w) ^ 2 | N k] z :=
    ae_all_iff.mpr fun k => condExp_nonneg (ae_of_all _ fun w => sq_nonneg _)
  filter_upwards [h] with z hz
  exact sum_nonneg fun k _ => hz k

/-- Expectation of the accumulated conditional variance telescopes the
second moments of a square-integrable martingale. -/
private lemma integral_gridVariation [IsProbabilityMeasure P]
    (hX : Martingale X N P) (hX2 : ∀ n, MemLp (X n) 2 P) (n : ℕ) :
    (∫ z, gridPredictableQuadraticVariation P N X n z ∂P) =
      (∫ z, (X n z) ^ 2 ∂P) - ∫ z, (X 0 z) ^ 2 ∂P := by
  have hcross (k : ℕ) : (∫ z, X (k + 1) z * X k z ∂P) = ∫ z, (X k z) ^ 2 ∂P := by
    have hprod : Integrable (fun z => X (k + 1) z * X k z) P :=
      (hX2 (k + 1)).integrable_mul (hX2 k)
    have hpull := condExp_bilin_of_stronglyMeasurable_right
      (μ := P) (m := N k) (ContinuousLinearMap.mul ℝ ℝ)
      (hX.stronglyAdapted k) hprod ((hX2 (k + 1)).integrable one_le_two)
    have hm := hX.condExp_ae_eq (Nat.le_succ k)
    have hcond : P[fun z => X (k + 1) z * X k z | N k] =ᵐ[P]
        fun z => (X k z) ^ 2 := by
      filter_upwards [hpull, hm] with z hz hzm
      change P[fun z => X (k + 1) z * X k z | N k] z =
        P[X (k + 1) | N k] z * X k z at hz
      rw [hz, hzm, pow_two]
    calc
      (∫ z, X (k + 1) z * X k z ∂P) =
          ∫ z, P[fun w => X (k + 1) w * X k w | N k] z ∂P :=
        (integral_condExp (N.le k)).symm
      _ = ∫ z, (X k z) ^ 2 ∂P := integral_congr_ae hcond
  have hstep (k : ℕ) :
      (∫ z, (X (k + 1) z - X k z) ^ 2 ∂P) =
        (∫ z, (X (k + 1) z) ^ 2 ∂P) - ∫ z, (X k z) ^ 2 ∂P := by
    have hnext : Integrable (fun z => (X (k + 1) z) ^ 2) P := (hX2 (k + 1)).integrable_sq
    have hnow : Integrable (fun z => (X k z) ^ 2) P := (hX2 k).integrable_sq
    have hprod : Integrable (fun z => X (k + 1) z * X k z) P :=
      (hX2 (k + 1)).integrable_mul (hX2 k)
    have hexpand : (fun z => (X (k + 1) z - X k z) ^ 2) = fun z =>
        (X (k + 1) z) ^ 2 + (X k z) ^ 2 - 2 * (X (k + 1) z * X k z) := by
      funext z
      ring
    rw [hexpand]
    calc
      (∫ z, (X (k + 1) z) ^ 2 + (X k z) ^ 2 -
          2 * (X (k + 1) z * X k z) ∂P) =
          (∫ z, (X (k + 1) z) ^ 2 + (X k z) ^ 2 ∂P) -
            ∫ z, 2 * (X (k + 1) z * X k z) ∂P :=
        integral_sub (hnext.add hnow) (hprod.const_mul 2)
      _ = (∫ z, (X (k + 1) z) ^ 2 ∂P) - ∫ z, (X k z) ^ 2 ∂P := by
        rw [integral_add hnext hnow, integral_const_mul, hcross]
        ring
  unfold gridPredictableQuadraticVariation
  rw [integral_finsetSum _ (fun k _ => integrable_condExp)]
  have heq : ∀ k ∈ range n,
      (∫ z, P[fun w => (X (k + 1) w - X k w) ^ 2 | N k] z ∂P) =
        (∫ z, (X (k + 1) z) ^ 2 ∂P) - ∫ z, (X k z) ^ 2 ∂P := by
    intro k _
    rw [integral_condExp (N.le k)]
    exact hstep k
  rw [sum_congr rfl heq]
  exact sum_range_sub (fun k => ∫ z, (X k z) ^ 2 ∂P) n

/-- First shifted-grid variation at least `c`; the shifted index makes this a
stopping time for the original, unshifted past. -/
noncomputable def gridVariationExceeds (c : ℝ) : Ω → WithTop ℕ :=
  leastGE (fun n => gridPredictableQuadraticVariation P N X (n + 1)) c

private lemma isStoppingTime_gridVariationExceeds (c : ℝ) :
    IsStoppingTime N (gridVariationExceeds (P := P) (N := N) (X := X) c) :=
  adapted_gridVariation_succ.isStoppingTime_leastGE c

private lemma stopped_gridVariation_diff (τ : Ω → WithTop ℕ) (k : ℕ) :
    (fun z => (stoppedProcess X τ (k + 1) z - stoppedProcess X τ k z) ^ 2) =
      {z | (k : WithTop ℕ) < τ z}.indicator
        (fun z => (X (k + 1) z - X k z) ^ 2) := by
  funext z
  by_cases hk : (k : WithTop ℕ) < τ z
  · have hk0 : (k : WithTop ℕ) ≤ τ z := hk.le
    have hk1 : ((k + 1 : ℕ) : WithTop ℕ) ≤ τ z := by
      by_cases ht : τ z = ⊤
      · rw [ht]
        exact le_top
      · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp ht
        rw [← ht] at hk ⊢
        exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hk))
    rw [Set.indicator_of_mem (show z ∈ {z | (k : WithTop ℕ) < τ z} from hk),
      stoppedProcess_eq_of_le (u := X) (τ := τ) (i := k) (ω := z) hk0,
      stoppedProcess_eq_of_le (u := X) (τ := τ) (i := k + 1) (ω := z) hk1]
  · have hk0 : τ z ≤ (k : WithTop ℕ) := not_lt.mp hk
    have hk1 : τ z ≤ ((k + 1 : ℕ) : WithTop ℕ) :=
      hk0.trans (WithTop.coe_le_coe.mpr (Nat.le_succ k))
    rw [Set.indicator_of_notMem (show z ∉ {z | (k : WithTop ℕ) < τ z} from hk),
      stoppedProcess_eq_of_ge (u := X) (τ := τ) (i := k) (ω := z) hk0,
      stoppedProcess_eq_of_ge (u := X) (τ := τ) (i := k + 1) (ω := z) hk1]
    simp

/-- Conditional variances charged only before an extended stopping time. -/
private noncomputable def stoppedGridVariation (τ : Ω → WithTop ℕ) : ℕ → Ω → ℝ :=
  fun n z => ∑ k ∈ range n, {z | (k : WithTop ℕ) < τ z}.indicator
    (P[fun w => (X (k + 1) w - X k w) ^ 2 | N k]) z

private lemma integral_gridVariation_stopped [IsProbabilityMeasure P]
    (hX2 : ∀ n, MemLp (X n) 2 P)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime N τ) (n : ℕ) :
    (∫ z, gridPredictableQuadraticVariation P N (stoppedProcess X τ) n z ∂P) =
      ∫ z, stoppedGridVariation (P := P) (N := N) (X := X) τ n z ∂P := by
  have hset (k : ℕ) : MeasurableSet {z | (k : WithTop ℕ) < τ z} := by
    have heq : {z | (k : WithTop ℕ) < τ z} = {z | τ z ≤ (k : WithTop ℕ)}ᶜ := by
      ext z
      simp [not_le]
    rw [heq]
    exact ((N.le k) _ (hτ.measurableSet_le k)).compl
  have hsetF (k : ℕ) : MeasurableSet[N k] {z | (k : WithTop ℕ) < τ z} := by
    have heq : {z | (k : WithTop ℕ) < τ z} = {z | τ z ≤ (k : WithTop ℕ)}ᶜ := by
      ext z
      simp [not_le]
    rw [heq]
    exact (hτ.measurableSet_le k).compl
  unfold gridPredictableQuadraticVariation stoppedGridVariation
  rw [integral_finsetSum _ (fun k _ => integrable_condExp),
    integral_finsetSum _ (fun k _ => integrable_condExp.indicator (hset k))]
  apply sum_congr rfl
  intro k _
  rw [integral_condExp (N.le k), stopped_gridVariation_diff,
    integral_indicator (hset k), integral_indicator (hset k)]
  simpa only [Pi.sub_apply] using (setIntegral_condExp (N.le k)
    (((hX2 (k + 1)).sub (hX2 k)).integrable_sq) (hsetF k)).symm


private lemma integrable_stoppedGridVariation [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime N τ) (n : ℕ) :
    Integrable (stoppedGridVariation (P := P) (N := N) (X := X) τ n) P := by
  have hset (k : ℕ) : MeasurableSet {z | (k : WithTop ℕ) < τ z} := by
    have heq : {z | (k : WithTop ℕ) < τ z} = {z | τ z ≤ (k : WithTop ℕ)}ᶜ := by
      ext z
      simp [not_le]
    rw [heq]
    exact ((N.le k) _ (hτ.measurableSet_le k)).compl
  unfold stoppedGridVariation
  exact integrable_finsetSum _ (fun k _ => integrable_condExp.indicator (hset k))

/-- Before the first crossing of `M+1`, the charged conditional variances are
bounded by `M+1`.  The proof uses only the previous shifted grid value, so no
bound on the crossing increment is needed. -/
private lemma stoppedGridVariation_le_cap [IsProbabilityMeasure P] (M n : ℕ) :
    ∀ᵐ z ∂P, stoppedGridVariation (P := P) (N := N) (X := X)
      (gridVariationExceeds (P := P) (N := N) (X := X) ((M : ℝ) + 1)) n z ≤
        (M : ℝ) + 1 := by
  let c : ℝ := (M : ℝ) + 1
  let A : ℕ → Ω → ℝ := gridPredictableQuadraticVariation P N X
  let τ : Ω → WithTop ℕ := gridVariationExceeds (P := P) (N := N) (X := X) c
  have hnn : ∀ᵐ z ∂P, ∀ k : ℕ,
      0 ≤ P[fun w => (X (k + 1) w - X k w) ^ 2 | N k] z :=
    ae_all_iff.mpr fun k => condExp_nonneg (ae_of_all _ fun w => sq_nonneg _)
  filter_upwards [hnn] with z hz
  change stoppedGridVariation (P := P) (N := N) (X := X) τ n z ≤ c
  have hc : 0 ≤ c := by dsimp [c]; positivity
  by_cases ht : τ z = ⊤
  · have hB : stoppedGridVariation (P := P) (N := N) (X := X) τ n z = A n z := by
      unfold stoppedGridVariation
      apply sum_congr rfl
      intro k _
      rw [Set.indicator_of_mem]
      simp [ht]
    rw [hB]
    by_cases hn : n = 0
    · subst n
      simp [A, gridVariation_zero, hc]
    · have hk : ((n - 1 : ℕ) : WithTop ℕ) < τ z := by
        rw [ht]
        exact WithTop.coe_lt_top _
      have hk' : ((n - 1 : ℕ) : WithTop ℕ) <
          hittingAfter (fun j => A (j + 1)) (Set.Ici c) ⊥ z := by
        simpa only [τ, gridVariationExceeds, leastGE] using hk
      have hnot := notMem_of_lt_hittingAfter hk' bot_le
      change A ((n - 1) + 1) z ∉ Set.Ici c at hnot
      rw [Set.mem_Ici, not_le] at hnot
      have hn1 : (n - 1) + 1 = n := by omega
      rw [hn1] at hnot
      exact hnot.le
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp ht
    have hBle : stoppedGridVariation (P := P) (N := N) (X := X) τ n z ≤ A t z := by
      classical
      have hsum : stoppedGridVariation (P := P) (N := N) (X := X) τ n z =
          ∑ k ∈ (range n).filter (fun k => k < t),
            P[fun w => (X (k + 1) w - X k w) ^ 2 | N k] z := by
        unfold stoppedGridVariation
        simp only [← ht, Set.indicator_apply, Set.mem_ofPred_eq]
        rw [Finset.sum_filter]
        apply sum_congr rfl
        intro k _
        by_cases hk : k < t
        · have hk' : (k : WithTop ℕ) < (t : WithTop ℕ) := WithTop.coe_lt_coe.mpr hk
          simp [hk, hk']
        · have hk' : ¬(k : WithTop ℕ) < (t : WithTop ℕ) := fun h => hk (WithTop.coe_lt_coe.mp h)
          simp [hk, hk']
      rw [hsum]
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        rw [Finset.mem_filter] at hk
        exact Finset.mem_range.mpr hk.2
      · intro k _ _
        exact hz k
    by_cases ht0 : t = 0
    · subst t
      have hA0 : A 0 z = 0 := gridVariation_zero z
      rw [hA0] at hBle
      exact hBle.trans hc
    · have hk : ((t - 1 : ℕ) : WithTop ℕ) < τ z := by
        rw [← ht]
        have hnat : t - 1 < t := by omega
        exact WithTop.coe_lt_coe.mpr hnat
      have hk' : ((t - 1 : ℕ) : WithTop ℕ) <
          hittingAfter (fun j => A (j + 1)) (Set.Ici c) ⊥ z := by
        simpa only [τ, gridVariationExceeds, leastGE] using hk
      have hnot := notMem_of_lt_hittingAfter hk' bot_le
      change A ((t - 1) + 1) z ∉ Set.Ici c at hnot
      rw [Set.mem_Ici, not_le] at hnot
      have ht1 : (t - 1) + 1 = t := by omega
      rw [ht1] at hnot
      exact hBle.trans hnot.le

/-- Uniform stopped second-moment control at the first shifted-variation
exceedance. -/
private lemma integral_sq_stopped_gridVariation_le [IsProbabilityMeasure P]
    (hX : Martingale X N P) (hX2 : ∀ n, MemLp (X n) 2 P) (M n : ℕ) :
    (∫ z, (stoppedProcess X
      (gridVariationExceeds (P := P) (N := N) (X := X) ((M : ℝ) + 1)) n z) ^ 2 ∂P) ≤
      (∫ z, (X 0 z) ^ 2 ∂P) + ((M : ℝ) + 1) := by
  let c : ℝ := (M : ℝ) + 1
  let τ : Ω → WithTop ℕ := gridVariationExceeds (P := P) (N := N) (X := X) c
  let g : ℕ → Ω → ℝ := stoppedProcess X τ
  have hτ : IsStoppingTime N τ := isStoppingTime_gridVariationExceeds c
  have hg : Martingale g N P := martingale_stoppedProcess_real hX hτ
  have hg2 : ∀ n, MemLp (g n) 2 P := memLp_stoppedProcess hτ hX2
  have htel := integral_gridVariation hg hg2 n
  have hg0 : g 0 = X 0 := by
    funext z
    exact stoppedProcess_eq_of_le (u := X) (τ := τ) (i := 0) (ω := z) bot_le
  rw [hg0] at htel
  have hstopped := integral_gridVariation_stopped hX2 hτ n
  have hBint : Integrable (stoppedGridVariation (P := P) (N := N) (X := X) τ n) P :=
    integrable_stoppedGridVariation hτ n
  have hcap : stoppedGridVariation (P := P) (N := N) (X := X) τ n ≤ᵐ[P]
      fun _ => c := stoppedGridVariation_le_cap M n
  have hmean : (∫ z, stoppedGridVariation (P := P) (N := N) (X := X) τ n z ∂P) ≤ c := by
    calc
      _ ≤ ∫ _ : Ω, c ∂P := integral_mono_ae hBint (integrable_const c) hcap
      _ = c := by simp
  change (∫ z, (g n z) ^ 2 ∂P) ≤ (∫ z, (X 0 z) ^ 2 ∂P) + c
  change (∫ z, gridPredictableQuadraticVariation P N g n z ∂P) =
    (∫ z, (g n z) ^ 2 ∂P) - ∫ z, (X 0 z) ^ 2 ∂P at htel
  change (∫ z, gridPredictableQuadraticVariation P N g n z ∂P) =
    ∫ z, stoppedGridVariation (P := P) (N := N) (X := X) τ n z ∂P at hstopped
  linarith


/-- On a trajectory whose conditional variation stays below the natural-number
cap `M`, the original martingale converges to a finite real limit. -/
private lemma ae_tendsto_of_gridVariation_le [IsProbabilityMeasure P]
    (hX : Martingale X N P) (hX2 : ∀ n, MemLp (X n) 2 P) (M : ℕ) :
    ∀ᵐ z ∂P, (∀ n, gridPredictableQuadraticVariation P N X n z ≤ (M : ℝ)) →
      ∃ l : ℝ, Tendsto (fun n => X n z) atTop (𝓝 l) := by
  let c : ℝ := (M : ℝ) + 1
  let τ : Ω → WithTop ℕ := gridVariationExceeds (P := P) (N := N) (X := X) c
  let g : ℕ → Ω → ℝ := stoppedProcess X τ
  have hτ : IsStoppingTime N τ := isStoppingTime_gridVariationExceeds c
  have hg : Martingale g N P := martingale_stoppedProcess_real hX hτ
  have hg2 : ∀ n, MemLp (g n) 2 P := memLp_stoppedProcess hτ hX2
  let S : ℝ := (∫ z, (X 0 z) ^ 2 ∂P) + c
  have hS : 0 ≤ S := by
    have h0 : 0 ≤ ∫ z, (X 0 z) ^ 2 ∂P := integral_nonneg fun z => sq_nonneg _
    dsimp [S, c]
    positivity
  have henergy (n : ℕ) : (∫ z, ‖g n z‖ ^ 2 ∂P) ≤ S := by
    have h := integral_sq_stopped_gridVariation_le hX hX2 M n
    simpa only [Real.norm_eq_abs, sq_abs, g, τ, c, S] using h
  have hsq (n : ℕ) : Integrable (fun z => ‖g n z‖ ^ 2) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using (hg2 n).integrable_sq
  have hUI : UniformIntegrable g 1 P :=
    uniformIntegrable_one_of_integral_norm_sq_le g
      (fun n => (hg.stronglyAdapted n).mono (N.le n)) hsq hS henergy
  obtain ⟨R, hR⟩ := hUI.2.2
  have hgconv : ∀ᵐ z ∂P, ∃ l : ℝ, Tendsto (fun n => g n z) atTop (𝓝 l) :=
    hg.submartingale.exists_ae_tendsto_of_bdd hR
  filter_upwards [hgconv] with z hz hbnd
  have hτtop : τ z = ⊤ := by
    rw [show τ z = leastGE (fun n => gridPredictableQuadraticVariation P N X (n + 1)) c z from rfl]
    rw [leastGE, hittingAfter_eq_top_iff]
    intro j _
    rw [Set.mem_Ici, not_le]
    have hj := hbnd (j + 1)
    dsimp only [c]
    linarith
  obtain ⟨l, hl⟩ := hz
  refine ⟨l, ?_⟩
  have heq : (fun n => g n z) = (fun n => X n z) := by
    funext n
    exact stoppedProcess_eq_of_le (u := X) (τ := τ) (i := n) (ω := z)
      (hτtop ▸ le_top)
  rwa [heq] at hl

/-- The finite-upper-envelope event, quantified over integer caps, is an
almost-sure convergence event for every square-integrable real martingale. -/
private lemma ae_tendsto_on_finite_gridVariationEnvelope [IsProbabilityMeasure P]
    (hX : Martingale X N P) (hX2 : ∀ n, MemLp (X n) 2 P) :
    ∀ᵐ z ∂P, (∃ M : ℕ, ∀ n, gridPredictableQuadraticVariation P N X n z ≤ (M : ℝ)) →
      ∃ l : ℝ, Tendsto (fun n => X n z) atTop (𝓝 l) := by
  have h : ∀ᵐ z ∂P, ∀ M : ℕ,
      (∀ n, gridPredictableQuadraticVariation P N X n z ≤ (M : ℝ)) →
        ∃ l : ℝ, Tendsto (fun n => X n z) atTop (𝓝 l) :=
    ae_all_iff.mpr fun M => ae_tendsto_of_gridVariation_le hX hX2 M
  filter_upwards [h] with z hz
  rintro ⟨M, hM⟩
  exact hz M hM

/-- A real continuous linear observation of the normalized actual continuous
corrected coordinate on the deterministic grid `s + n δ`. -/
noncomputable def normalizedContinuousWindowGridRealPath
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) : ℕ → QuenchedSpace → ℝ :=
  fun n z => L (normalizedContinuousWindowGridPath a i F ω start s δ n z)

/-- Its cumulative conditional quadratic variation for the literal sampled
joint natural filtration and independent quenched law. -/
noncomputable def normalizedContinuousWindowGridRealPredictableVariation
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) : ℕ → QuenchedSpace → ℝ :=
  gridPredictableQuadraticVariation (independentQuenchedLaw ω start)
    (correctedGridFiltration F ω start s δ)
    (normalizedContinuousWindowGridRealPath a L i F ω start s δ)

/-- The real observed normalized window increment is a martingale on the actual
sampled natural filtration. -/
theorem martingale_normalizedContinuousWindowGridRealPath
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    Martingale (normalizedContinuousWindowGridRealPath a L i F ω start s δ)
      (correctedGridFiltration F ω start s δ) (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let N := correctedGridFiltration F ω start s δ
  let V := correctedVectorWindowGrid F ω start s δ
  let E : EuclideanSpace ℂ Axis →L[ℝ] ℝ :=
    L.comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℂ) i)
  have hV : Martingale V N P := martingale_correctedVectorWindowGrid F ω start s δ
  have hcoord : Martingale (fun n z => E (V n z)) N P := by
    constructor
    · intro n
      exact E.continuous.comp_stronglyMeasurable (hV.stronglyAdapted n)
    · intro m n hmn
      have hc := E.comp_condExp_comm (μ := P) (m := N m) (hV.integrable n)
      change P[fun z => E (V n z) | N m] =ᵐ[P] fun z => E (V m z)
      filter_upwards [hc, hV.condExp_ae_eq hmn] with z hz hzm
      change E (P[V n | N m] z) = P[fun z => E (V n z) | N m] z at hz
      rw [← hz, hzm]
  have heq : normalizedContinuousWindowGridRealPath a L i F ω start s δ =
      a⁻¹ • (fun n z => E (V n z)) := by
    funext n z
    simp only [normalizedContinuousWindowGridRealPath,
      normalizedContinuousWindowGridPath, Pi.smul_apply, E, V,
      ContinuousLinearMap.comp_apply, PiLp.proj_apply, map_smul, smul_eq_mul]
  rw [heq]
  exact hcoord.smul a⁻¹

/-- Every real observed normalized grid coordinate has the required finite
second moment at every finite grid index. -/
theorem memLp_normalizedContinuousWindowGridRealPath_two
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) (n : ℕ) :
    MemLp (normalizedContinuousWindowGridRealPath a L i F ω start s δ n) 2
      (independentQuenchedLaw ω start) := by
  have h := memLp_normalizedContinuousWindowGridPath_two a i F ω start s δ n
  change MemLp (fun z => L (normalizedContinuousWindowGridPath a i F ω start s δ n z)) 2
    (independentQuenchedLaw ω start)
  apply MemLp.of_le (h.const_smul ‖L‖)
    (L.continuous.comp_aestronglyMeasurable h.1)
  filter_upwards with z
  change ‖L (normalizedContinuousWindowGridPath a i F ω start s δ n z)‖ ≤
    ‖(‖L‖ • normalizedContinuousWindowGridPath a i F ω start s δ n z)‖
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg L)]
  exact L.le_opNorm _

/-- The one-step difference is precisely the real observation of the literal
continuous-path increment between two successive real grid times. -/
theorem normalizedContinuousWindowGridRealPath_sub
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) (n : ℕ) (z : QuenchedSpace) :
    normalizedContinuousWindowGridRealPath a L i F ω start s δ (n + 1) z -
        normalizedContinuousWindowGridRealPath a L i F ω start s δ n z =
      L ((a : ℂ)⁻¹ * realizedCorrectedVectorIncrement F ω start
        (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z i) := by
  simp only [normalizedContinuousWindowGridRealPath,
    normalizedContinuousWindowGridPath, ← map_sub, RCLike.real_smul_eq_coe_mul,
    RCLike.ofReal_inv]
  congr 1
  change ((a : ℂ)⁻¹ * correctedVectorWindowGrid F ω start s δ (n + 1) z i) -
      (a : ℂ)⁻¹ * correctedVectorWindowGrid F ω start s δ n z i =
    (a : ℂ)⁻¹ * realizedCorrectedVectorIncrement F ω start
      (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z i
  rw [← mul_sub]
  congr 1
  change (realizedCorrectedVectorIncrement F ω start s
      (correctedGridTime s δ (n + 1)) z i -
    realizedCorrectedVectorIncrement F ω start s (correctedGridTime s δ n) z i) = _
  change (realizedCorrectedVectorProcess F ω start (correctedGridTime s δ (n + 1)) z i -
      realizedCorrectedVectorProcess F ω start s z i) -
    (realizedCorrectedVectorProcess F ω start (correctedGridTime s δ n) z i -
      realizedCorrectedVectorProcess F ω start s z i) =
    realizedCorrectedVectorProcess F ω start (correctedGridTime s δ (n + 1)) z i -
      realizedCorrectedVectorProcess F ω start (correctedGridTime s δ n) z i
  abel

/-- **Stopped actual-grid second-moment bound.**  No jump or crossing-increment
bound is assumed beyond finite-time square integrability. -/
theorem integral_sq_stopped_normalizedContinuousWindowGridRealPath_le
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) (M n : ℕ) :
    (∫ z, (stoppedProcess (normalizedContinuousWindowGridRealPath a L i F ω start s δ)
      (gridVariationExceeds (P := independentQuenchedLaw ω start)
        (N := correctedGridFiltration F ω start s δ)
        (X := normalizedContinuousWindowGridRealPath a L i F ω start s δ)
        ((M : ℝ) + 1)) n z) ^ 2 ∂independentQuenchedLaw ω start) ≤
      (∫ z, (normalizedContinuousWindowGridRealPath a L i F ω start s δ 0 z) ^ 2
        ∂independentQuenchedLaw ω start) + ((M : ℝ) + 1) :=
  integral_sq_stopped_gridVariation_le
    (martingale_normalizedContinuousWindowGridRealPath a L i F ω start s δ)
    (memLp_normalizedContinuousWindowGridRealPath_two a L i F ω start s δ) M n

/-- **Almost-everywhere convergence on the finite grid-variation envelope.**
This statement concerns only the real observation of the actual sampled path;
it does not identify any continuous-time angle bracket or its limit. -/
theorem ae_tendsto_normalizedContinuousWindowGridRealPath_on_finiteVariationEnvelope
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    ∀ᵐ z ∂independentQuenchedLaw ω start,
      (∃ M : ℕ, ∀ n, normalizedContinuousWindowGridRealPredictableVariation
        a L i F ω start s δ n z ≤ (M : ℝ)) →
      ∃ l : ℝ, Tendsto (fun n => normalizedContinuousWindowGridRealPath
        a L i F ω start s δ n z) atTop (𝓝 l) :=
  ae_tendsto_on_finite_gridVariationEnvelope
    (martingale_normalizedContinuousWindowGridRealPath a L i F ω start s δ)
    (memLp_normalizedContinuousWindowGridRealPath_two a L i F ω start s δ)

end

end SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableConvergence
