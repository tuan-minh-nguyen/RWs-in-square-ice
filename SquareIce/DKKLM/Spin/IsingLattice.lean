import Mathlib.Algebra.Field.ZMod
import SquareIce.DKKLM.Spin.SpinLaw

/-!
# Lattice condition for the Ising factors in DKKLM

We expand the partition function in (264) over the states of the auxiliary
edges. The number of compatible Ising colourings is a cardinality of a
linear subspace over `ZMod 2`. The dimension formula for two subspaces and
the four functions theorem prove the lattice condition in (272).
-/

open scoped BigOperators

namespace SquareIce.TorusLimit.DKKLMAuxiliary

variable {V E : Type*}

/-- An Ising colouring is constant across each odd edge for which the even
dual edge is closed. We represent the two colours by `ZMod 2`. -/
private def constantSpinSubmodule (u v : E → V) (b : E → Bool) :
    Submodule (ZMod 2) (V → ZMod 2) where
  carrier := {σ | ∀ e, b e = false → σ (u e) = σ (v e)}
  zero_mem' := by simp
  add_mem' := by
    intro σ τ hσ hτ e he
    change σ (u e) + τ (u e) = σ (v e) + τ (v e)
    rw [hσ e he, hτ e he]
  smul_mem' := by
    intro a σ hσ e he
    change a * σ (u e) = a * σ (v e)
    rw [hσ e he]

/-- The number of Ising colourings allowed by the state `b` of the even
dual edges. -/
noncomputable def constantSpinCount (u v : E → V) (b : E → Bool) : ℕ :=
  Nat.card (constantSpinSubmodule u v b)

private theorem constantSpinSubmodule_inf (u v : E → V) (b d : E → Bool) :
    constantSpinSubmodule u v (b ⊓ d) =
      constantSpinSubmodule u v b ⊓ constantSpinSubmodule u v d := by
  ext σ
  change (∀ e, (b ⊓ d) e = false → σ (u e) = σ (v e)) ↔
    (∀ e, b e = false → σ (u e) = σ (v e)) ∧ (∀ e, d e = false → σ (u e) = σ (v e))
  constructor
  · intro h
    exact ⟨fun e he => h e (by simp [Pi.inf_apply, he]),
      fun e he => h e (by simp [Pi.inf_apply, he])⟩
  · rintro ⟨hb, hd⟩ e he
    cases h : b e
    · exact hb e h
    · exact hd e (by simpa [Pi.inf_apply, h] using he)

private theorem constantSpinSubmodule_sup_le (u v : E → V) (b d : E → Bool) :
    constantSpinSubmodule u v b ⊔ constantSpinSubmodule u v d ≤ constantSpinSubmodule u v (b ⊔ d) := by
  apply sup_le
  · intro σ hσ e he
    apply hσ e
    cases hb : b e <;> simp_all [Pi.sup_apply]
  · intro σ hσ e he
    apply hσ e
    cases hd : d e <;> simp_all [Pi.sup_apply]

private theorem constantSpinCount_eq_pow [Fintype V] (u v : E → V) (b : E → Bool) :
    constantSpinCount u v b = 2 ^ Module.finrank (ZMod 2) (constantSpinSubmodule u v b) := by
  classical
  let : Fintype (constantSpinSubmodule u v b) := Fintype.ofFinite _
  rw [constantSpinCount, ← Fintype.card_eq_nat_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

theorem constantSpinCount_lattice [Fintype V] (u v : E → V) (b d : E → Bool) :
    constantSpinCount u v b * constantSpinCount u v d ≤
      constantSpinCount u v (b ⊓ d) * constantSpinCount u v (b ⊔ d) := by
  classical
  simp only [constantSpinCount_eq_pow, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (constantSpinSubmodule u v b) (constantSpinSubmodule u v d)
  have hle := Submodule.finrank_mono (constantSpinSubmodule_sup_le u v b d)
  have hinf := congrArg (fun s : Submodule (ZMod 2) (V → ZMod 2) => Module.finrank (ZMod 2) s)
    (constantSpinSubmodule_inf u v b d)
  omega

/-- The Bernoulli factor for an even dual edge with opening parameter `p`. -/
def isingEdgeFactor (p : ℝ) (opened : Bool) : ℝ := if opened then p else 1 - p

private theorem isingEdgeFactor_nonneg {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (b : Bool) :
    0 ≤ isingEdgeFactor p b := by
  cases b <;> simp [isingEdgeFactor, h₀, h₁]

private theorem isingEdgeFactor_lattice (p q : ℝ) (b d : Bool) :
    isingEdgeFactor p b * isingEdgeFactor q d ≤
      isingEdgeFactor (min p q) (b ⊓ d) * isingEdgeFactor (max p q) (b ⊔ d) := by
  rcases le_total p q with h | h
  · rw [min_eq_left h, max_eq_right h]
    cases b <;> cases d <;> simp [isingEdgeFactor]
    nlinarith
  · rw [min_eq_right h, max_eq_left h]
    cases b <;> cases d <;> simp [isingEdgeFactor]
    all_goals nlinarith

/-- The weight on the open even dual edges after summing the Ising colours. -/
noncomputable def dualIsingWeight [Fintype E] (u v : E → V) (a : E → ℝ) (b : E → Bool) : ℝ :=
  constantSpinCount u v b * ∏ e, isingEdgeFactor (a e) (b e)

theorem dualIsingWeight_nonneg [Fintype E] (u v : E → V) {a : E → ℝ}
    (h₀ : 0 ≤ a) (h₁ : a ≤ 1) (b : E → Bool) : 0 ≤ dualIsingWeight u v a b :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun e _ => isingEdgeFactor_nonneg (h₀ e) (h₁ e) _)

/-- A lattice inequality allowing both the coupling and the edge state
to vary. Taking the couplings equal gives the random-cluster lattice
condition on the even dual edges. -/
theorem dualIsingWeight_lattice [Fintype E] [Fintype V] (u v : E → V) {a a' : E → ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (ha'₀ : 0 ≤ a') (ha'₁ : a' ≤ 1) (b d : E → Bool) :
    dualIsingWeight u v a b * dualIsingWeight u v a' d ≤
      dualIsingWeight u v (a ⊓ a') (b ⊓ d) * dualIsingWeight u v (a ⊔ a') (b ⊔ d) := by
  unfold dualIsingWeight
  rw [mul_mul_mul_comm, mul_mul_mul_comm (constantSpinCount u v (b ⊓ d) : ℝ)]
  apply mul_le_mul
  · exact_mod_cast constantSpinCount_lattice u v b d
  · rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun e _ => mul_nonneg (isingEdgeFactor_nonneg (ha₀ e) (ha₁ e) _)
      (isingEdgeFactor_nonneg (ha'₀ e) (ha'₁ e) _)) (fun e _ => isingEdgeFactor_lattice _ _ _ _)
  · exact mul_nonneg (Finset.prod_nonneg fun e _ => isingEdgeFactor_nonneg (ha₀ e) (ha₁ e) _)
      (Finset.prod_nonneg fun e _ => isingEdgeFactor_nonneg (ha'₀ e) (ha'₁ e) _)
  · positivity

variable [DecidableEq V]

/-- The Ising partition function of (264) on the graph with endpoints `u` and `v`. -/
noncomputable def isingPartition [Fintype E] [Fintype V] (u v : E → V) (a : E → ℝ) : ℝ := by
  classical
  exact ∑ σ : V → ZMod 2, ∏ e, if σ (u e) = σ (v e) then 1 else a e

private theorem constantSpinCount_eq_sum [Fintype V] (u v : E → V) (b : E → Bool) :
    (constantSpinCount u v b : ℝ) = ∑ σ : V → ZMod 2,
      @ite ℝ (∀ e, b e = false → σ (u e) = σ (v e)) (Classical.propDecidable _) 1 0 := by
  classical
  let : Fintype (constantSpinSubmodule u v b) := Subtype.fintype _
  rw [constantSpinCount, ← Fintype.card_eq_nat_card]
  change (Fintype.card {σ : V → ZMod 2 // ∀ e, b e = false → σ (u e) = σ (v e)} : ℝ) = _
  simp [Fintype.card_subtype]

theorem isingPartition_eq_sum_dualIsingWeight [Fintype E] [DecidableEq E] [Fintype V]
    (u v : E → V) (a : E → ℝ) : isingPartition u v a = ∑ b : E → Bool, dualIsingWeight u v a b := by
  classical
  simp only [isingPartition, dualIsingWeight, constantSpinCount_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  let f (e : E) (b : Bool) : ℝ := if b then a e else if σ (u e) = σ (v e) then 1 - a e else 0
  have hsum (e : E) : (∑ b : Bool, f e b) = if σ (u e) = σ (v e) then 1 else a e := by
    rw [Fintype.sum_bool]
    by_cases h : σ (u e) = σ (v e) <;> simp [f, h]
  simp_rw [← hsum]
  rw [Fintype.prod_sum f]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : ∀ e, b e = false → σ (u e) = σ (v e)
  · simp only [if_pos hb, one_mul]
    apply Finset.prod_congr rfl
    intro e _
    cases he : b e
    · simp [f, isingEdgeFactor, hb e he]
    · simp [f, isingEdgeFactor]
  · simp only [if_neg hb, zero_mul]
    obtain ⟨e, he, hne⟩ : ∃ e, b e = false ∧ σ (u e) ≠ σ (v e) := by
      by_contra! h
      exact hb h
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [f, he, hne])

/-- The lattice condition of DKKLM (272), including coupling values zero and one. -/
theorem isingPartition_lattice [Fintype E] [Fintype V] (u v : E → V) {a a' : E → ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (ha'₀ : 0 ≤ a') (ha'₁ : a' ≤ 1) :
    isingPartition u v a * isingPartition u v a' ≤
      isingPartition u v (a ⊓ a') * isingPartition u v (a ⊔ a') := by
  classical
  simp only [isingPartition_eq_sum_dualIsingWeight]
  exact four_functions_theorem_univ _ _ _ _
    (dualIsingWeight_nonneg u v ha₀ ha₁) (dualIsingWeight_nonneg u v ha'₀ ha'₁)
    (dualIsingWeight_nonneg u v (le_inf ha₀ ha'₀) (inf_le_left.trans ha₁))
    (dualIsingWeight_nonneg u v (ha₀.trans le_sup_left) (sup_le ha₁ ha'₁))
    (dualIsingWeight_lattice u v ha₀ ha₁ ha'₀ ha'₁)

theorem isingPartition_pos [Fintype E] [Fintype V] (u v : E → V) {a : E → ℝ} (ha : 0 ≤ a) :
    0 < isingPartition u v a := by
  classical
  unfold isingPartition
  apply Finset.sum_pos'
  · intro σ _
    exact Finset.prod_nonneg (fun e _ => by split <;> first | exact zero_le_one | exact ha e)
  · exact ⟨0, Finset.mem_univ _, by simp⟩

theorem isingPartition_le_of_le [Fintype E] [Fintype V] (u v : E → V) {a a' : E → ℝ}
    (ha : 0 ≤ a) (haa' : a ≤ a') : isingPartition u v a ≤ isingPartition u v a' := by
  classical
  unfold isingPartition
  apply Finset.sum_le_sum
  intro σ _
  apply Finset.prod_le_prod
  · intro e _
    split <;> first | exact zero_le_one | exact ha e
  · intro e _
    by_cases he : σ (u e) = σ (v e)
    · simp [he]
    · simpa [he] using haa' e

/-- Positive association for increasing functions of the dual open edges. -/
theorem dualIsingWeight_fkg [Fintype E] [DecidableEq E] [Fintype V] (u v : E → V) {a : E → ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) {f g : (E → Bool) → ℝ}
    (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g) (hf : Monotone f) (hg : Monotone g) :
    (∑ b, dualIsingWeight u v a b * f b) * (∑ b, dualIsingWeight u v a b * g b) ≤
      isingPartition u v a * ∑ b, dualIsingWeight u v a b * (f b * g b) := by
  classical
  rw [isingPartition_eq_sum_dualIsingWeight]
  refine fkg f g (dualIsingWeight u v a) (dualIsingWeight_nonneg u v ha₀ ha₁) hf₀ hg₀ hf hg ?_
  intro b d
  simpa only [inf_idem, sup_idem] using dualIsingWeight_lattice u v ha₀ ha₁ ha₀ ha₁ b d

/-- Stochastic comparison of even dual edges under increasing opening
parameters, written with both normalizing sums multiplied through. -/
theorem dualIsingWeight_monotone_expectation [Fintype E] [DecidableEq E] [Fintype V]
    (u v : E → V) {a a' : E → ℝ}
    (ha₀ : 0 ≤ a) (ha'₁ : a' ≤ 1) (haa' : a ≤ a') {f : (E → Bool) → ℝ}
    (hf₀ : 0 ≤ f) (hf : Monotone f) :
    (∑ b, dualIsingWeight u v a b * f b) * isingPartition u v a' ≤
      isingPartition u v a * ∑ b, dualIsingWeight u v a' b * f b := by
  classical
  have ha₁ := haa'.trans ha'₁
  have ha'₀ := ha₀.trans haa'
  have hA := dualIsingWeight_nonneg u v ha₀ ha₁
  have hB := dualIsingWeight_nonneg u v ha'₀ ha'₁
  simp only [isingPartition_eq_sum_dualIsingWeight]
  apply four_functions_theorem_univ _ _ _ _ (mul_nonneg hA hf₀) hB hA (mul_nonneg hB hf₀)
  intro b d
  have h := dualIsingWeight_lattice u v ha₀ ha₁ ha'₀ ha'₁ b d
  rw [inf_eq_left.mpr haa', sup_eq_right.mpr haa'] at h
  simpa only [Pi.mul_apply, mul_right_comm _ (f b), ← mul_assoc] using
    mul_le_mul h (hf le_sup_left) (hf₀ b) (mul_nonneg (hA _) (hB _))

theorem dualIsingExpectation_le_of_le [Fintype E] [DecidableEq E] [Fintype V] (u v : E → V) {a a' : E → ℝ}
    (ha₀ : 0 ≤ a) (ha'₁ : a' ≤ 1) (haa' : a ≤ a') {f : (E → Bool) → ℝ}
    (hf₀ : 0 ≤ f) (hf : Monotone f) :
    (∑ b, dualIsingWeight u v a b * f b) / isingPartition u v a ≤
      (∑ b, dualIsingWeight u v a' b * f b) / isingPartition u v a' := by
  apply (div_le_div_iff₀ (isingPartition_pos u v ha₀) (isingPartition_pos u v (ha₀.trans haa'))).mpr
  rw [mul_comm _ (isingPartition u v a)]
  exact dualIsingWeight_monotone_expectation u v ha₀ ha'₁ haa' hf₀ hf

end SquareIce.TorusLimit.DKKLMAuxiliary
