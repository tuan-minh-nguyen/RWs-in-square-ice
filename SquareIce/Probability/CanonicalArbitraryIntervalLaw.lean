/-
Arbitrary-order finite disjoint interval laws for the canonical arrival point measure.

The Boolean-atom and finite-product mechanisms in
`ElboimSly/Foundations/PPP/Law.lean` (scottnarmstrong/elboim-sly, commit
3191c5f9c55c0662ee0bc92b8c79ff27f22f7d46, Apache-2.0) were inspected as background.
The alternating-endpoint construction below is independent and is elaborated against
Lean 4.33.1/Mathlib.  No arbitrary-Borel PPP statement is made here.
-/
import SquareIce.Probability.CanonicalDisjointIntervalLaw
import SquareIce.Probability.SuccessiveRenewalDecomposition

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace SquareIce.FullPlaneWalk.ArrivalPointProcess

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FixedTimePoisson.IncrementDeconditioning

/-- Independence for a finite family of disjoint half-open intervals listed from left
to right (gaps are allowed).  The actual canonical independent-increment theorem is
used directly; there is no independent-increment hypothesis on this theorem. -/
theorem iIndepFun_pointMeasure_Ioc_ordered {n : ℕ} (a b : Fin n → ℝ≥0)
    (hab : ∀ i, a i ≤ b i) (horder : ∀ i j, i < j → b i ≤ a j) :
    iIndepFun (fun i g => pointMeasure g (Set.Ioc (a i) (b i))) rateTwoGapLaw := by
  cases n with
  | zero => exact iIndepFun.of_subsingleton
  | succ n =>
      let aa : ℕ → ℝ≥0 := fun k => a ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩
      let bb : ℕ → ℝ≥0 := fun k => b ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩
      let τ : ℕ → ℝ≥0 := fun k =>
        if k < 2 * (n + 1) ∧ k % 2 = 0 then aa (k / 2) else bb (k / 2)
      have ha_succ (i : Fin n) : a i.castSucc ≤ a i.succ :=
        (hab i.castSucc).trans (horder i.castSucc i.succ i.castSucc_lt_succ)
      have hb_succ (i : Fin n) : b i.castSucc ≤ b i.succ :=
        (horder i.castSucc i.succ i.castSucc_lt_succ).trans (hab i.succ)
      have haa_step (k : ℕ) (hk : k < n) : aa k ≤ aa (k + 1) := by
        have h := ha_succ ⟨k, hk⟩
        simpa [aa, Nat.min_eq_left (Nat.le_of_lt hk),
          Nat.min_eq_left (Nat.succ_le_of_lt hk)] using h
      have hbb_step (k : ℕ) (hk : k < n) : bb k ≤ bb (k + 1) := by
        have h := hb_succ ⟨k, hk⟩
        simpa [bb, Nat.min_eq_left (Nat.le_of_lt hk),
          Nat.min_eq_left (Nat.succ_le_of_lt hk)] using h
      have hseq_step (k : ℕ) (hk : k < n) : bb k ≤ aa (k + 1) := by
        have h := horder (⟨k, hk⟩ : Fin n).castSucc
          (⟨k, hk⟩ : Fin n).succ
          (⟨k, hk⟩ : Fin n).castSucc_lt_succ
        simpa [aa, bb, Nat.min_eq_left (Nat.le_of_lt hk),
          Nat.min_eq_left (Nat.succ_le_of_lt hk)] using h
      have hτ : Monotone τ := by
        apply monotone_nat_of_le_succ
        intro k
        by_cases hk0 : k < 2 * (n + 1)
        · by_cases hk1 : k + 1 < 2 * (n + 1)
          · by_cases hke : k % 2 = 0
            · have hko : (k + 1) % 2 ≠ 0 := by omega
              have hd : (k + 1) / 2 = k / 2 := by omega
              have hkn : k / 2 < n + 1 := by omega
              have hab' : aa (k / 2) ≤ bb (k / 2) := by
                have h := hab (⟨k / 2, hkn⟩ : Fin (n + 1))
                have hkm : min (k / 2) n = k / 2 :=
                  Nat.min_eq_left (Nat.le_of_lt_succ hkn)
                simpa [aa, bb, hkm] using h
              simpa [τ, hk0, hk1, hke, hko, hd] using hab'
            · have hke1 : (k + 1) % 2 = 0 := by omega
              have hd : (k + 1) / 2 = k / 2 + 1 := by omega
              have hkn : k / 2 < n := by omega
              have h := hseq_step (k / 2) hkn
              simpa [τ, hk0, hk1, hke, hke1, hd] using h
          · have hlast : k = 2 * n + 1 := by omega
            have hke : k % 2 ≠ 0 := by omega
            have hke1 : (k + 1) % 2 = 0 := by omega
            have hd : k / 2 = n := by omega
            have hd1 : (k + 1) / 2 = n + 1 := by omega
            simp [τ, hk0, hk1, hke, hke1, hd, hd1, aa, bb]
        · have hk1 : ¬ k + 1 < 2 * (n + 1) := by omega
          have hdiv : n ≤ k / 2 := by omega
          have hdiv1 : n ≤ (k + 1) / 2 := by omega
          simp [τ, hk0, hk1, aa, bb, Nat.min_eq_right hdiv, Nat.min_eq_right hdiv1]
      let e : Fin (n + 1) → ℕ := fun i => 2 * i.1
      have he : Function.Injective e := by
        intro i j hij
        apply Fin.ext
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) hij
      have hnat := hasIndepIncrements_actual_rateTwo_canonicalCount.nat hτ
      have hpre := hnat.precomp he
      have hcast := hpre.comp (fun _ (k : ℕ) => (k : ℝ≥0∞))
        (fun _ => measurable_of_countable _)
      apply hcast.congr
      intro i
      filter_upwards [ae_goodRateTwoGaps] with g hg
      have hi0 : 2 * i.1 < 2 * (n + 1) := by omega
      have hi1 : 2 * i.1 + 1 < 2 * (n + 1) := by omega
      have hie : (2 * i.1) % 2 = 0 := by omega
      have hd0 : (2 * i.1) / 2 = i.1 := by omega
      have hd1 : (2 * i.1 + 1) / 2 = i.1 := by omega
      have hin : min i.1 n = i.1 := Nat.min_eq_left (Nat.le_of_lt_succ i.2)
      have hτ0 : τ (e i) = a i := by
        simp [τ, e, aa, hi0, hie, hd0, hin]
      have hτ1 : τ (e i + 1) = b i := by
        simp [τ, e, bb, hi1, hd1, hin]
      rw [hτ0, hτ1]
      exact (pointMeasure_Ioc g hg (hab i)).symm

/-- Sorting pairwise-disjoint nonempty intervals by their left endpoints puts them in
left-to-right order, including when there are gaps. -/
theorem ordered_endpoints_of_pairwise_disjoint {n : ℕ} {a b : Fin n → ℝ≥0}
    (hab : ∀ i, a i < b i)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    ∃ σ : Equiv.Perm (Fin n), Monotone (a ∘ σ) ∧
      ∀ i j, i < j → (b ∘ σ) i ≤ (a ∘ σ) j := by
  let σ := Tuple.sort a
  refine ⟨σ, Tuple.monotone_sort a, ?_⟩
  intro i j hij
  have hne : σ i ≠ σ j := σ.injective.ne hij.ne
  have hdis := hd hne
  rw [Function.onFun, Set.Ioc_disjoint_Ioc] at hdis
  have hle : (a ∘ σ) i ≤ (a ∘ σ) j := Tuple.monotone_sort a hij.le
  change a (σ i) ≤ a (σ j) at hle
  change b (σ i) ≤ a (σ j)
  rw [max_eq_right hle] at hdis
  by_cases hb : b (σ i) ≤ b (σ j)
  · rw [min_eq_left hb] at hdis
    exact hdis
  · have hb' : b (σ j) ≤ b (σ i) := le_of_not_ge hb
    rw [min_eq_right hb'] at hdis
    exact (not_le_of_gt (hab (σ j)) hdis).elim

/-- **Arbitrary-order finite family, mutual independence.**  Every finite family of
pairwise-disjoint nonempty `Ioc`s has mutually independent canonical point-measure
counts.  This discharges the canonical independent-increment theorem internally. -/
theorem iIndepFun_pointMeasure_Ioc_pairwise_disjoint {n : ℕ} (a b : Fin n → ℝ≥0)
    (hab : ∀ i, a i < b i)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    iIndepFun (fun i g => pointMeasure g (Set.Ioc (a i) (b i))) rateTwoGapLaw := by
  obtain ⟨σ, hsorted, hordered⟩ := ordered_endpoints_of_pairwise_disjoint hab hd
  have hi := iIndepFun_pointMeasure_Ioc_ordered (a ∘ σ) (b ∘ σ)
    (fun i => (hab (σ i)).le) hordered
  exact iIndepFun.of_precomp σ.surjective hi

/-- **Arbitrary-order finite product law.**  The joint count law of any finite
pairwise-disjoint nonempty family of half-open intervals is the product of the exact
extended-Poisson marginal laws, independently of the order of the family. -/
theorem map_pointMeasure_Ioc_pairwise_disjoint {n : ℕ} (a b : Fin n → ℝ≥0)
    (hab : ∀ i, a i < b i)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    rateTwoGapLaw.map (fun g i => pointMeasure g (Set.Ioc (a i) (b i))) =
      Measure.pi (fun i =>
        ((poissonMeasure ((2 : ℝ≥0) * (b i - a i))).map
          (fun k : ℕ => (k : ℝ≥0∞)))) := by
  rw [(iIndepFun_pointMeasure_Ioc_pairwise_disjoint a b hab hd).map_fun_eq_pi_map
    (fun i => (measurable_pointMeasure_apply measurableSet_Ioc).aemeasurable)]
  congr 1
  funext i
  exact (hasLaw_pointMeasure_Ioc (hab i).le).map_eq

/-- `HasLaw` packaging of the arbitrary-order finite disjoint-interval product law. -/
theorem hasLaw_pointMeasure_Ioc_pairwise_disjoint {n : ℕ} (a b : Fin n → ℝ≥0)
    (hab : ∀ i, a i < b i)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    HasLaw (fun g i => pointMeasure g (Set.Ioc (a i) (b i)))
      (Measure.pi (fun i =>
        ((poissonMeasure ((2 : ℝ≥0) * (b i - a i))).map
          (fun k : ℕ => (k : ℝ≥0∞))))) rateTwoGapLaw := by
  refine ⟨?_, map_pointMeasure_Ioc_pairwise_disjoint a b hab hd⟩
  exact (measurable_pi_lambda _ fun _ =>
    measurable_pointMeasure_apply measurableSet_Ioc).aemeasurable

/-- Sorting stays valid when empty intervals have all been placed at a common upper
bound.  Nonempty disjoint intervals separate exactly as before; an interval ending
at the right-hand side of the comparison can be empty without causing overlap. -/
theorem ordered_endpoints_of_pairwise_disjoint_with_top_empty {n : ℕ}
    {a b : Fin n → ℝ≥0} (M : ℝ≥0)
    (hab : ∀ i, a i ≤ b i) (hbM : ∀ i, b i ≤ M)
    (hempty : ∀ i, a i = b i → a i = M)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    ∃ σ : Equiv.Perm (Fin n), Monotone (a ∘ σ) ∧
      ∀ i j, i < j → (b ∘ σ) i ≤ (a ∘ σ) j := by
  let σ := Tuple.sort a
  refine ⟨σ, Tuple.monotone_sort a, ?_⟩
  intro i j hij
  change b (σ i) ≤ a (σ j)
  by_cases hj : a (σ j) < b (σ j)
  · have hne : σ i ≠ σ j := σ.injective.ne hij.ne
    have hdis := hd hne
    rw [Function.onFun, Set.Ioc_disjoint_Ioc] at hdis
    have hle : (a ∘ σ) i ≤ (a ∘ σ) j := Tuple.monotone_sort a hij.le
    change a (σ i) ≤ a (σ j) at hle
    rw [max_eq_right hle] at hdis
    by_cases hb : b (σ i) ≤ b (σ j)
    · rw [min_eq_left hb] at hdis
      exact hdis
    · have hb' : b (σ j) ≤ b (σ i) := le_of_not_ge hb
      rw [min_eq_right hb'] at hdis
      exact ((not_le_of_gt hj) hdis).elim
  · have hja : b (σ j) ≤ a (σ j) := le_of_not_gt hj
    have heq : a (σ j) = b (σ j) := le_antisymm (hab _) hja
    rw [hempty _ heq]
    exact hbM _

/-- The one-interval extended-Poisson law with unrestricted endpoints.  If the
interval is reversed it is empty and the truncated rate subtraction is zero. -/
theorem hasLaw_pointMeasure_Ioc_any (s t : ℝ≥0) :
    HasLaw (fun g => pointMeasure g (Set.Ioc s t))
      ((poissonMeasure ((2 : ℝ≥0) * (t - s))).map (fun n : ℕ => (n : ℝ≥0∞)))
      rateTwoGapLaw := by
  by_cases hst : s ≤ t
  · exact hasLaw_pointMeasure_Ioc hst
  · have hts : t ≤ s := le_of_not_ge hst
    have hzero : t - s = 0 := tsub_eq_zero_iff_le.mpr hts
    simpa [Set.Ioc_eq_empty_of_le hts, hzero] using
      (hasLaw_pointMeasure_Ioc (s := t) (t := t) le_rfl)

/-- **Finite disjoint interval independence, unrestricted endpoints.**  Empty and
reversed intervals are included.  They are transported to a common empty interval
above all nonempty intervals before applying the ordered-increment construction. -/
theorem iIndepFun_pointMeasure_Ioc {n : ℕ} (a b : Fin n → ℝ≥0)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    iIndepFun (fun i g => pointMeasure g (Set.Ioc (a i) (b i))) rateTwoGapLaw := by
  classical
  let M : ℝ≥0 := ∑ i, b i
  let A : Fin n → ℝ≥0 := fun i => if a i < b i then a i else M
  let B : Fin n → ℝ≥0 := fun i => if a i < b i then b i else M
  have hbM (i : Fin n) : b i ≤ M := by
    exact Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_univ i)
  have hAB (i : Fin n) : A i ≤ B i := by
    by_cases hi : a i < b i
    · simp [A, B, hi, hi.le]
    · simp [A, B, hi]
  have hBM (i : Fin n) : B i ≤ M := by
    by_cases hi : a i < b i <;> simp [B, hi, hbM i]
  have hAempty (i : Fin n) (h : A i = B i) : A i = M := by
    by_cases hi : a i < b i
    · simp [A, B, hi] at h
      exact ((ne_of_lt hi) h).elim
    · simp [A, hi]
  have hdAB : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (A i) (B i))) := by
    intro i j hij
    by_cases hi : a i < b i <;> by_cases hj : a j < b j
    · simpa [A, B, hi, hj] using hd hij
    · simp [A, B, hi, hj]
    · simp [A, B, hi, hj]
    · simp [A, B, hi, hj]
  obtain ⟨σ, hsorted, hordered⟩ := ordered_endpoints_of_pairwise_disjoint_with_top_empty
    M hAB hBM hAempty hdAB
  have hi := iIndepFun_pointMeasure_Ioc_ordered (A ∘ σ) (B ∘ σ)
    (fun i => hAB (σ i)) hordered
  have hi' : iIndepFun (fun i g => pointMeasure g (Set.Ioc (A i) (B i)))
      rateTwoGapLaw := iIndepFun.of_precomp σ.surjective hi
  apply hi'.congr
  intro i
  have hset : Set.Ioc (A i) (B i) = Set.Ioc (a i) (b i) := by
    by_cases h : a i < b i
    · simp [A, B, h]
    · have hba : b i ≤ a i := le_of_not_gt h
      simp [A, B, h]
  exact Filter.Eventually.of_forall fun g => by rw [hset]

/-- **Finite disjoint interval product law, unrestricted endpoints.**  This is the
arbitrary-order, possibly-gapped finite `Ioc` fragment of the PPP cylinder laws,
proved from the actual canonical process rather than from a PPP interface. -/
theorem map_pointMeasure_Ioc {n : ℕ} (a b : Fin n → ℝ≥0)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    rateTwoGapLaw.map (fun g i => pointMeasure g (Set.Ioc (a i) (b i))) =
      Measure.pi (fun i =>
        ((poissonMeasure ((2 : ℝ≥0) * (b i - a i))).map
          (fun k : ℕ => (k : ℝ≥0∞)))) := by
  rw [(iIndepFun_pointMeasure_Ioc a b hd).map_fun_eq_pi_map
    (fun i => (measurable_pointMeasure_apply measurableSet_Ioc).aemeasurable)]
  congr 1
  funext i
  exact (hasLaw_pointMeasure_Ioc_any (a i) (b i)).map_eq

/-- `HasLaw` form of the unrestricted finite disjoint interval product law. -/
theorem hasLaw_pointMeasure_Ioc_finset {n : ℕ} (a b : Fin n → ℝ≥0)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    HasLaw (fun g i => pointMeasure g (Set.Ioc (a i) (b i)))
      (Measure.pi (fun i =>
        ((poissonMeasure ((2 : ℝ≥0) * (b i - a i))).map
          (fun k : ℕ => (k : ℝ≥0∞))))) rateTwoGapLaw := by
  refine ⟨?_, map_pointMeasure_Ioc a b hd⟩
  exact (measurable_pi_lambda _ fun _ =>
    measurable_pointMeasure_apply measurableSet_Ioc).aemeasurable

end SquareIce.FullPlaneWalk.ArrivalPointProcess
