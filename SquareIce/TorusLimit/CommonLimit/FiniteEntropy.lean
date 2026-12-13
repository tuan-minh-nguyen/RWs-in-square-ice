import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Elementary finite Shannon entropy

Natural-logarithm entropy of finite real mass vectors, with explicit
zero-mass handling.  The main results are the maximum-atom lower bound,
support-cardinality upper bound, data processing, and joint-observation
subadditivity.  No entropy library or positive-probability assumption is
used.
-/

open scoped BigOperators
open Function Set

namespace SquareIce.TorusLimit.FiniteEntropy

noncomputable section

/-- Natural-logarithm Shannon entropy of a finite real mass vector. -/
def entropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a, Real.negMulLog (p a)

/-- The mass vector obtained by grouping a vector along the fibres of `f`. -/
def marginalMass {α β : Type*} [Fintype α] [DecidableEq β]
    (p : α → ℝ) (f : α → β) (b : β) : ℝ :=
  ∑ a with f a = b, p a

/-- The elementary logarithm inequality, in the form used for cross entropy. -/
lemma negMulLog_le_cross_aux {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Real.negMulLog x ≤ -x * Real.log y + y - x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [Real.negMulLog_zero, zero_mul, neg_zero, zero_add, sub_zero]
    exact hy.le
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hx.le
    have hdiv : x * (y / x - 1) = y - x := by
      field_simp
    rw [hdiv] at hmul
    unfold Real.negMulLog
    nlinarith

/-- Gibbs' inequality for a finite probability vector against any subprobability
vector which does not charge null atoms.  The subprobability formulation is
what proves subadditivity without a separate normalization step. -/
lemma entropy_le_neg_sum_mul_log_of_sum_le_one
    {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hpsum : ∑ a, p a = 1) (hqsum : ∑ a, q a ≤ 1)
    (hsupport : ∀ a, p a ≠ 0 → q a ≠ 0) :
    entropy p ≤ -∑ a, p a * Real.log (q a) := by
  classical
  have hpoint (a : α) :
      Real.negMulLog (p a) ≤ -p a * Real.log (q a) + q a - p a := by
    by_cases hp : p a = 0
    · rw [hp]
      simp only [Real.negMulLog_zero, zero_mul, neg_zero, zero_add, sub_zero]
      exact hq0 a
    · exact negMulLog_le_cross_aux (hp0 a)
        (lt_of_le_of_ne (hq0 a) (hsupport a hp).symm)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hpoint a)
  have hdecomp :
      (∑ a, (-p a * Real.log (q a) + q a - p a)) =
        (-∑ a, p a * Real.log (q a)) + (∑ a, q a) - ∑ a, p a := by
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  rw [hdecomp, hpsum] at hs
  unfold entropy
  linarith

/-- If every atom has mass at most `δ`, entropy is at least `-log δ`. -/
lemma neg_log_le_entropy_of_le {α : Type*} [Fintype α]
    {p : α → ℝ} {δ : ℝ} (hp0 : ∀ a, 0 ≤ p a)
    (hpsum : ∑ a, p a = 1) (hpδ : ∀ a, p a ≤ δ) :
    -Real.log δ ≤ entropy p := by
  have hpoint (a : α) : -p a * Real.log δ ≤ Real.negMulLog (p a) := by
    by_cases hp : p a = 0
    · simp [hp, Real.negMulLog]
    · have hp_pos : 0 < p a := lt_of_le_of_ne (hp0 a) (Ne.symm hp)
      have hlog := Real.log_le_log hp_pos (hpδ a)
      unfold Real.negMulLog
      nlinarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hpoint a)
  have hrw : (∑ a, -p a * Real.log δ) = -Real.log δ := by
    simp only [neg_mul, Finset.sum_neg_distrib]
    rw [← Finset.sum_mul, hpsum, one_mul]
  rw [hrw] at hs
  exact hs

/-- A probability vector supported in `s` has entropy at most `log |s|`. -/
lemma entropy_le_log_card_of_support_subset {α : Type*} [Fintype α]
    {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hpsum : ∑ a, p a = 1)
    (s : Finset α) (hsupport : ∀ a, p a ≠ 0 → a ∈ s) :
    entropy p ≤ Real.log s.card := by
  classical
  have hs : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst s
    have hz : ∀ a, p a = 0 := by
      intro a
      by_contra ha
      simpa using hsupport a ha
    simp_rw [hz] at hpsum
    norm_num at hpsum
  have hcard : 0 < s.card := Finset.card_pos.mpr hs
  let q : α → ℝ := fun a => if a ∈ s then (s.card : ℝ)⁻¹ else 0
  have hq0 : ∀ a, 0 ≤ q a := by
    intro a
    dsimp [q]
    split <;> positivity
  have hqsum : ∑ a, q a = 1 := by
    dsimp [q]
    rw [← Finset.sum_subset (Finset.subset_univ s) (by
      intro a _ ha
      simp [ha])]
    simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const,
      nsmul_eq_mul]
    rw [mul_inv_cancel₀]
    exact_mod_cast (Nat.ne_of_gt hcard)
  have hq_support : ∀ a, p a ≠ 0 → q a ≠ 0 := by
    intro a hp
    simp only [q, if_pos (hsupport a hp)]
    positivity
  have h := entropy_le_neg_sum_mul_log_of_sum_le_one hp0 hq0 hpsum hqsum.le hq_support
  have hlog (a : α) : p a * Real.log (q a) = p a * (-Real.log s.card) := by
    by_cases hp : p a = 0
    · simp [hp]
    · simp only [q, if_pos (hsupport a hp), Real.log_inv]
  simp_rw [hlog] at h
  have hrw : (∑ a, p a * -Real.log s.card) = -Real.log s.card := by
    rw [← Finset.sum_mul, hpsum, one_mul]
  rw [hrw, neg_neg] at h
  exact h

/-- Entropy is nonnegative on a probability vector. -/
lemma entropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) : 0 ≤ entropy p := by
  unfold entropy
  exact Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg (hp0 a) (hp1 a)

/-- Re-indexing a finite vector along `f` and then summing against a function
of the index gives the same result in either order. -/
lemma sum_mul_marginalMass {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : α → ℝ) (f : α → β) (g : β → ℝ) :
    (∑ a, p a * g (f a)) = ∑ b, marginalMass p f b * g b := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ f (fun a => p a * g (f a))]
  unfold marginalMass
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Finset.mem_filter] at ha
  rw [ha.2]

/-- Data processing: entropy cannot increase under a deterministic map. -/
lemma entropy_marginalMass_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (f : α → β) :
    entropy (marginalMass p f) ≤ entropy p := by
  classical
  have hfiber : ∀ b a, f a = b → p a ≤ marginalMass p f b := by
    intro b a ha
    unfold marginalMass
    classical
    apply Finset.single_le_sum (fun a' _ => hp0 a')
    simp [ha]
  have hmarg0 : ∀ b, 0 ≤ marginalMass p f b := by
    intro b
    exact Finset.sum_nonneg fun a _ => hp0 a
  have hpoint (a : α) :
      -p a * Real.log (marginalMass p f (f a)) ≤ Real.negMulLog (p a) := by
    by_cases hp : p a = 0
    · simp [hp, Real.negMulLog]
    · have hp_pos : 0 < p a := lt_of_le_of_ne (hp0 a) (Ne.symm hp)
      have hlog := Real.log_le_log hp_pos (hfiber (f a) a rfl)
      unfold Real.negMulLog
      nlinarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hpoint a)
  have hfib := sum_mul_marginalMass p f (fun b => Real.log (marginalMass p f b))
  calc
    entropy (marginalMass p f) = -∑ b, marginalMass p f b *
        Real.log (marginalMass p f b) := by
          simp only [entropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
    _ = -∑ a, p a * Real.log (marginalMass p f (f a)) := by rw [hfib]
    _ = ∑ a, -p a * Real.log (marginalMass p f (f a)) := by
          simp only [neg_mul, Finset.sum_neg_distrib]
    _ ≤ entropy p := hs

/-- If every fibre of `f` has at most `M` points, observing `f` loses at most
`log M` units of entropy. -/
theorem entropy_le_entropy_marginal_add_log {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) (f : α → β) {M : ℕ}
    (hf : ∀ b, (Finset.univ.filter (fun a => f a = b)).card ≤ M) :
    entropy p ≤ entropy (marginalMass p f) + Real.log (M : ℝ) := by
  have hM : 0 < (M : ℝ) := by
    obtain ⟨a, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ a, p a ≠ 0 by simp [hsum])
    have h : 0 < M := by
      apply lt_of_lt_of_le _ (hf (f a))
      exact Finset.card_pos.mpr ⟨a, by simp⟩
    exact_mod_cast h
  let m := marginalMass p f
  let q := fun a => m (f a) / M
  have hm (b) : 0 ≤ m b := Finset.sum_nonneg fun a _ => hp a
  have hpos (a) (ha : p a ≠ 0) : 0 < m (f a) := by
    apply lt_of_lt_of_le (lt_of_le_of_ne (hp a) ha.symm)
    exact Finset.single_le_sum (fun x _ => hp x)
      (by simp : a ∈ Finset.univ.filter (fun x => f x = f a))
  have hq : ∑ a, q a ≤ 1 := by
    calc
      ∑ a, q a = ∑ b, ((Finset.univ.filter (fun a => f a = b)).card : ℝ) * (m b / M) := by
        simpa only [q, marginalMass, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] using
          sum_mul_marginalMass (fun _ => 1) f (fun b => m b / M)
      _ ≤ ∑ b, m b := by
        apply Finset.sum_le_sum
        intro b _
        refine (mul_le_mul_of_nonneg_right ?_ (div_nonneg (hm b) hM.le)).trans_eq
          (mul_div_cancel₀ _ hM.ne')
        exact_mod_cast hf b
      _ = 1 := (Finset.sum_fiberwise Finset.univ f p).trans hsum
  have h := entropy_le_neg_sum_mul_log_of_sum_le_one (q := q) hp
    (fun a => div_nonneg (hm (f a)) hM.le) hsum hq (fun a ha => (div_pos (hpos a ha) hM).ne')
  have hterm (a) : p a * Real.log (q a) = p a * Real.log (m (f a)) - p a * Real.log M := by
    by_cases ha : p a = 0
    · simp [ha]
    · rw [show q a = m (f a) / M from rfl, Real.log_div (hpos a ha).ne' hM.ne', mul_sub]
  simp_rw [hterm] at h
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul,
    sum_mul_marginalMass p f (fun b => Real.log (m b))] at h
  simp only [m, entropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib] at h ⊢
  linarith

end
end SquareIce.TorusLimit.FiniteEntropy

namespace SquareIce.TorusLimit.FiniteEntropy

noncomputable section

/-- Subadditivity for any finite family of observations whose joint map is
injective.  The proof applies Gibbs' inequality to the product of the marginal
masses; joint injectivity makes that product a subprobability vector. -/
lemma entropy_le_sum_entropy_marginalMass
    {α ι : Type*} [Fintype α] [Fintype ι]
    {β : ι → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hpsum : ∑ a, p a = 1)
    (f : ∀ i, α → β i) (hjoint : Function.Injective (fun a i => f i a)) :
    entropy p ≤ ∑ i, entropy (marginalMass p (f i)) := by
  classical
  let q : ∀ i, β i → ℝ := fun i => marginalMass p (f i)
  let Q : α → ℝ := fun a => ∏ i, q i (f i a)
  have hq0 (i : ι) (b : β i) : 0 ≤ q i b :=
    Finset.sum_nonneg fun a _ => hp0 a
  have hqsum (i : ι) : ∑ b, q i b = 1 := by
    dsimp [q, marginalMass]
    exact (Finset.sum_fiberwise Finset.univ (f i) p).trans hpsum
  have hfiber (i : ι) (a : α) : p a ≤ q i (f i a) := by
    dsimp [q, marginalMass]
    exact Finset.single_le_sum (fun a' _ => hp0 a')
      (by simp : a ∈ Finset.univ.filter (fun a' => f i a' = f i a))
  have hpq (a : α) (hp : p a ≠ 0) (i : ι) : q i (f i a) ≠ 0 := by
    have hp_pos : 0 < p a := lt_of_le_of_ne (hp0 a) (Ne.symm hp)
    exact ne_of_gt (lt_of_lt_of_le hp_pos (hfiber i a))
  have hQ0 : ∀ a, 0 ≤ Q a := by
    intro a
    exact Finset.prod_nonneg fun i _ => hq0 i (f i a)
  have hQsum : ∑ a, Q a ≤ 1 := by
    let j : α → (∀ i, β i) := fun a i => f i a
    have hji : Function.Injective j := hjoint
    calc
      ∑ a, Q a = ∑ x ∈ Finset.univ.image j, ∏ i, q i (x i) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact hji hab
      _ ≤ ∑ x : (∀ i, β i), ∏ i, q i (x i) := by
        exact Finset.sum_le_univ_sum_of_nonneg
          (fun x => Finset.prod_nonneg fun i _ => hq0 i (x i))
      _ = ∏ i, ∑ b, q i b := by rw [Fintype.prod_sum]
      _ = 1 := by simp [hqsum]
  have hQ_support : ∀ a, p a ≠ 0 → Q a ≠ 0 := by
    intro a hp
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hpq a hp i
  have h := entropy_le_neg_sum_mul_log_of_sum_le_one hp0 hQ0 hpsum hQsum hQ_support
  have hterm (a : α) :
      p a * Real.log (Q a) = ∑ i, p a * Real.log (q i (f i a)) := by
    by_cases hp : p a = 0
    · simp [hp]
    · dsimp [Q]
      rw [Real.log_prod (fun i _ => hpq a hp i), Finset.mul_sum]
  calc
    entropy p ≤ -∑ a, p a * Real.log (Q a) := h
    _ = -∑ a, ∑ i, p a * Real.log (q i (f i a)) := by
          congr 1
          exact Finset.sum_congr rfl fun a _ => hterm a
    _ = -∑ i, ∑ a, p a * Real.log (q i (f i a)) := by rw [Finset.sum_comm]
    _ = -∑ i, ∑ b, q i b * Real.log (q i b) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          exact sum_mul_marginalMass p (f i) (fun b => Real.log (q i b))
    _ = ∑ i, entropy (marginalMass p (f i)) := by
          dsimp [q]
          simp only [Finset.sum_neg_distrib, entropy, Real.negMulLog, neg_mul]

end
end SquareIce.TorusLimit.FiniteEntropy

namespace SquareIce.TorusLimit.FiniteEntropy

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section

/-- The real atom masses of a probability law on a finite measurable space. -/
def measureMass {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : ProbabilityMeasure α) (a : α) : ℝ :=
  (μ : Measure α).real {a}

/-- Shannon entropy of a probability law on a finite measurable space. -/
def probabilityEntropy {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : ProbabilityMeasure α) : ℝ :=
  entropy (measureMass μ)

lemma measureMass_nonneg {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : ProbabilityMeasure α) (a : α) :
    0 ≤ measureMass μ a := measureReal_nonneg

lemma measureMass_le_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : ProbabilityMeasure α) (a : α) :
    measureMass μ a ≤ 1 := by
  rw [measureMass, ProbabilityMeasure.measureReal_eq_coe_coeFn]
  exact_mod_cast μ.apply_le_one {a}

lemma sum_measureMass {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : ProbabilityMeasure α) :
    ∑ a, measureMass μ a = 1 := by
  have h := sum_measureReal_singleton (μ := (μ : Measure α)) Finset.univ
  simpa [measureMass, measureReal_def] using h

lemma probabilityEntropy_nonneg {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : ProbabilityMeasure α) :
    0 ≤ probabilityEntropy μ :=
  entropy_nonneg (measureMass_nonneg μ) (measureMass_le_one μ)

lemma neg_log_le_probabilityEntropy_of_le {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : ProbabilityMeasure α) {δ : ℝ}
    (hδ : ∀ a, measureMass μ a ≤ δ) :
    -Real.log δ ≤ probabilityEntropy μ :=
  neg_log_le_entropy_of_le (measureMass_nonneg μ) (sum_measureMass μ) hδ

lemma probabilityEntropy_le_log_card_of_support_subset {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : ProbabilityMeasure α) (s : Finset α)
    (hs : ∀ a, measureMass μ a ≠ 0 → a ∈ s) :
    probabilityEntropy μ ≤ Real.log s.card :=
  entropy_le_log_card_of_support_subset (measureMass_nonneg μ)
    (sum_measureMass μ) s hs

lemma probabilityEntropy_le_log_card {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α]
    (μ : ProbabilityMeasure α) :
    probabilityEntropy μ ≤ Real.log (Fintype.card α) := by
  have h := probabilityEntropy_le_log_card_of_support_subset μ Finset.univ
    (fun a _ => Finset.mem_univ a)
  simpa using h

/-- Pushforward to a finite discrete codomain. -/
noncomputable def marginal {α β : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β]
    (μ : ProbabilityMeasure α) (f : α → β) : ProbabilityMeasure β :=
  μ.map (Measurable.of_discrete (f := f)).aemeasurable

lemma measureMass_marginal {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : ProbabilityMeasure α) (f : α → β) :
    measureMass (marginal μ f) = marginalMass (measureMass μ) f := by
  classical
  funext b
  rw [measureMass, marginal, ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply Measurable.of_discrete (measurableSet_singleton b)]
  unfold marginalMass measureMass
  symm
  calc
    (∑ a with f a = b, (μ : Measure α).real {a}) =
        (μ : Measure α).real (↑(Finset.univ.filter (fun a => f a = b)) : Set α) := by
      exact sum_measureReal_singleton _
    _ = (μ : Measure α).real (f ⁻¹' {b}) := by
      congr 1
      ext a
      simp

lemma probabilityEntropy_marginal_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : ProbabilityMeasure α) (f : α → β) :
    probabilityEntropy (marginal μ f) ≤ probabilityEntropy μ := by
  rw [probabilityEntropy, measureMass_marginal]
  exact entropy_marginalMass_le (measureMass_nonneg μ) f

lemma probabilityEntropy_le_sum_probabilityEntropy_marginal
    {α ι : Type*} [Fintype α] [Fintype ι]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {β : ι → Type*} [∀ i, Fintype (β i)]
    [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    (μ : ProbabilityMeasure α) (f : ∀ i, α → β i)
    (hjoint : Function.Injective (fun a i => f i a)) :
    probabilityEntropy μ ≤ ∑ i, probabilityEntropy (marginal μ (f i)) := by
  classical
  unfold probabilityEntropy
  simp only [measureMass_marginal]
  exact entropy_le_sum_entropy_marginalMass (measureMass_nonneg μ)
    (sum_measureMass μ) f hjoint

/-- Point masses depend continuously on a probability law on a finite discrete
space, using weak convergence rather than an ad hoc metric on the simplex. -/
lemma continuous_measureMass {α : Type*} [Fintype α]
    [TopologicalSpace α] [DiscreteTopology α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (a : α) : Continuous (fun μ : ProbabilityMeasure α => measureMass μ a) := by
  let f : BoundedContinuousFunction α ℝ :=
    BoundedContinuousFunction.indicator {a} (isClopen_discrete {a})
  have hf := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  have heq : (fun μ : ProbabilityMeasure α => measureMass μ a) =
      (fun μ : ProbabilityMeasure α => ∫ x, f x ∂(μ : Measure α)) := by
    funext μ
    change (μ : Measure α).real {a} = ∫ x, f x ∂(μ : Measure α)
    rw [show f = BoundedContinuousFunction.indicator {a}
      (isClopen_discrete {a}) from rfl]
    simp only [BoundedContinuousFunction.indicator_apply]
    rw [integral_indicator_one (measurableSet_singleton a)]
  rw [heq]
  exact hf

/-- Shannon entropy is continuous on the finite weak probability simplex. -/
lemma continuous_probabilityEntropy {α : Type*} [Fintype α]
    [TopologicalSpace α] [DiscreteTopology α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] :
    Continuous (fun μ : ProbabilityMeasure α => probabilityEntropy μ) := by
  unfold probabilityEntropy entropy
  apply continuous_finsetSum
  intro a _
  exact Real.continuous_negMulLog.comp (continuous_measureMass a)

lemma tendsto_probabilityEntropy {α ι : Type*} [Fintype α]
    [TopologicalSpace α] [DiscreteTopology α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {F : Filter ι} {μs : ι → ProbabilityMeasure α} {μ : ProbabilityMeasure α}
    (hlim : Tendsto μs F (𝓝 μ)) :
    Tendsto (fun i => probabilityEntropy (μs i)) F (𝓝 (probabilityEntropy μ)) :=
  continuous_probabilityEntropy.continuousAt.tendsto.comp hlim

end
end SquareIce.TorusLimit.FiniteEntropy
