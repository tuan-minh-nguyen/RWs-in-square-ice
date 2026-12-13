/-
Clock-selected renewal for the actual finite-torus square-ice walk.

The file proves the pathwise periodic-coordinate restart identity and the
one-step stopped Markov law. It does not assert the remaining full-tail
restart law or positive-increment stationarity.
-/
import SquareIce.Probability.Walk.TorusTauberian

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace SquareIce.TorusWalk

noncomputable section

open Environment Environment.Torus

/-- The suffix of a choice sequence, with no change of its integer-jump coordinates. -/
def tailChoices (a : ℕ) (C : ℕ → Choice) (j : ℕ) : Choice := C (a + j)

/-- Restarting after `a` choices preserves the torus vertex and subtracts exactly
the old lifted displacement. Thus the fresh walk starts at the current torus
vertex, but its integer displacement starts at zero. -/
theorem walkState_tail (n : ℕ) [NeZero n] (start : Vertex n) (C : ℕ → Choice)
    (a k : ℕ) :
    walkState n (walkState n start C a).1 (tailChoices a C) k =
      ((walkState n start C (a + k)).1,
        (walkState n start C (a + k)).2 - (walkState n start C a).2) := by
  induction k with
  | zero => simp [walkState]
  | succ k ih =>
      rw [show a + (k + 1) = (a + k) + 1 by omega]
      simp only [walkState_succ]
      change advance n (C (a + k))
          (walkState n (walkState n start C a).1 (tailChoices a C) k) = _
      rw [ih]
      apply Prod.ext
      · rfl
      · change (walkState n start C (a + k)).2 - (walkState n start C a).2 +
            integerJump (C (a + k)) =
          (walkState n start C (a + k)).2 + integerJump (C (a + k)) -
            (walkState n start C a).2
        abel

/-- Exact lifted-displacement bridge for a restarted suffix. -/
theorem displacement_tail (n : ℕ) [NeZero n] (start : Vertex n) (C : ℕ → Choice)
    (a k : ℕ) :
    displacement n (walkState n start C a).1 (tailChoices a C) k =
      displacement n start C (a + k) - displacement n start C a :=
  congrArg Prod.snd (walkState_tail n start C a k)

/-- A finite walk state depends only on choices strictly before its time. -/
lemma walkState_congr_upto (n : ℕ) [NeZero n] (start : Vertex n)
    (C D : ℕ → Choice) (k : ℕ) (h : ∀ j < k, C j = D j) :
    walkState n start C k = walkState n start D k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [walkState_succ]
      rw [h k (Nat.lt_succ_self k)]
      congr 1
      exact ih (fun j hj => h j (Nat.lt_succ_of_lt hj))

/-- The suffix of a finite history of length `a+k+1`. Its indices are
`a, ..., a+k`, so it is a history through `k` for the restarted chain. -/
def tailPrefix {a k : ℕ} (h : (i : Iic (a + k)) → Choice) : (i : Iic k) → Choice :=
  fun i => h ⟨a + i.1, mem_Iic.2 (Nat.add_le_add_left (mem_Iic.1 i.2) a)⟩

@[simp] lemma prefixChoices_tailPrefix {a k : ℕ} (h : (i : Iic (a + k)) → Choice)
    {j : ℕ} (hj : j ≤ k) :
    prefixChoices (tailPrefix h) j = tailChoices a (prefixChoices h) j := by
  simp [prefixChoices, tailPrefix, tailChoices, hj, Nat.add_le_add_left hj a]

/-- The state attached to a suffix history is the current-torus-vertex restart
of the original state attached to the full history. -/
theorem prefixState_tail (n : ℕ) [NeZero n] (start : Vertex n) {a k : ℕ}
    (h : (i : Iic (a + k)) → Choice) :
    (prefixState n (walkState n start (prefixChoices h) a).1 (tailPrefix h)).1 =
      (prefixState n start h).1 := by
  change (walkState n (walkState n start (prefixChoices h) a).1
      (prefixChoices (tailPrefix h)) (k + 1)).1 =
    (walkState n start (prefixChoices h) (a + k + 1)).1
  rw [walkState_congr_upto n _ (prefixChoices (tailPrefix h)) (tailChoices a (prefixChoices h))
    (k + 1) (fun j hj => prefixChoices_tailPrefix h (Nat.lt_succ_iff.mp hj))]
  have htail := congrArg Prod.fst
    (walkState_tail n start (prefixChoices h) a (k + 1))
  simpa only [Nat.add_assoc] using htail

/-- Stopped one-step Markov identity. Conditioned on the full history through
`a+k`, the next original choice has exactly the kernel of the suffix chain
restarted from the state after `a` choices. -/
theorem nextChoiceKernel_tail (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) {a k : ℕ} (h : (i : Iic (a + k)) → Choice) :
    nextChoiceKernel n ω (walkState n start (prefixChoices h) a).1 k (tailPrefix h) =
      nextChoiceKernel n ω start (a + k) h := by
  ext A
  simp only [nextChoiceKernel_apply]
  rw [prefixState_tail]

/-- The same restart kernel, packaged on full original histories. -/
noncomputable def restartedNextChoiceKernel (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (a k : ℕ) : Kernel ((i : Iic (a + k)) → Choice) Choice :=
  Kernel.ofFunOfCountable (fun h =>
    nextChoiceKernel n ω (walkState n start (prefixChoices h) a).1 k (tailPrefix h))

instance restartedNextChoiceKernel_isMarkov (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (a k : ℕ) : IsMarkovKernel (restartedNextChoiceKernel n ω start a k) where
  isProbabilityMeasure h := by
    change IsProbabilityMeasure
      (nextChoiceKernel n ω (walkState n start (prefixChoices h) a).1 k (tailPrefix h))
    infer_instance

@[simp] theorem restartedNextChoiceKernel_apply (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) {a k : ℕ}
    (h : (i : Iic (a + k)) → Choice) (A : Set Choice) :
    restartedNextChoiceKernel n ω start a k h A =
      nextChoiceKernel n ω (walkState n start (prefixChoices h) a).1 k (tailPrefix h) A := rfl

theorem restartedNextChoiceKernel_eq (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (a k : ℕ) :
    restartedNextChoiceKernel n ω start a k = nextChoiceKernel n ω start (a + k) := by
  ext h A
  change (nextChoiceKernel n ω (walkState n start (prefixChoices h) a).1 k (tailPrefix h)) A = _
  rw [nextChoiceKernel_tail]

/-- Exact one-step law after any fixed skeleton time `a`: retaining the whole
history through `a+k`, the next choice is generated by the restarted suffix
kernel. In particular `a` may be instantiated by a realized Poisson count. -/
theorem map_skeletonLaw_nextChoice_restarted (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a k : ℕ) :
    ((skeletonLaw n ω start).map (frestrictLe (a + k))) ⊗ₘ
        restartedNextChoiceKernel n ω start a k =
      (skeletonLaw n ω start).map
        (fun C => (frestrictLe (a + k) C, C (a + k + 1))) := by
  rw [restartedNextChoiceKernel_eq]
  exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure

/-- The clock count after a successor interval is the previous cumulative count
plus the new independent Poisson count. -/
lemma countThrough_succ {m : ℕ} (N : Fin (m + 1) → ℕ) (k : Fin m) :
    countThrough N k.succ = countThrough N k.castSucc + N k.succ := by
  classical
  unfold countThrough
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  let A := Finset.univ.filter (fun j : Fin (m + 1) => j ≤ k.castSucc)
  let B := Finset.univ.filter (fun j : Fin (m + 1) => j ≤ k.succ)
  have hB : B = insert k.succ A := by
    ext j
    simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      by_cases hjk : j = k.succ
      · exact Or.inl hjk
      · exact Or.inr (by
          have hne : j.val ≠ k.val + 1 := by
            intro h
            apply hjk
            apply Fin.ext
            simpa using h
          have hj' : j.val ≤ k.val := by
            have := hj
            simp only [Fin.le_iff_val_le_val, Fin.val_succ] at this
            omega
          simpa only [Fin.le_iff_val_le_val, Fin.val_castSucc] using hj')
    · intro hj
      rcases hj with rfl | hj
      · exact le_rfl
      · exact hj.trans (by
          simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
          omega)
  have hnot : k.succ ∉ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
    omega
  change (∑ j ∈ B, N j) = (∑ j ∈ A, N j) + N k.succ
  rw [hB, Finset.sum_insert hnot]
  exact Nat.add_comm _ _

/-- Every positive finite-cylinder increment is exactly the displacement of a
fresh walk from the current torus vertex, driven by the suffix choices and the
new interval's Poisson count. -/
theorem finitePathIncrement_eq_restartedDisplacement (n : ℕ) [NeZero n]
    (start : Vertex n) {m : ℕ} (q : (Fin (m + 1) → ℕ) × (ℕ → Choice)) (k : Fin m) :
    incrementOfPath (finitePathDisplacement n start q) k.succ =
      displacement n (walkState n start q.2 (countThrough q.1 k.castSucc)).1
        (tailChoices (countThrough q.1 k.castSucc) q.2) (q.1 k.succ) := by
  simp only [incrementOfPath_succ, finitePathDisplacement]
  rw [displacement_tail, ← countThrough_succ]

/-- The actual quenched positive-increment moment, restated using only the
restart observable. No identification of its law with the initial law is made. -/
theorem quenchedCylinderIncrementMoment_succ_eq_restarted (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) (k : Fin m) :
    quenchedCylinderIncrementMoment n ω start d hd k.succ =
      ∫ q, sqNorm (displacement n
        (walkState n start q.2 (countThrough q.1 k.castSucc)).1
        (tailChoices (countThrough q.1 k.castSucc) q.2) (q.1 k.succ))
        ∂finiteJointLaw n ω start d hd := by
  unfold quenchedCylinderIncrementMoment
  apply integral_congr_ae
  filter_upwards with q
  rw [finitePathIncrement_eq_restartedDisplacement]

/-- The annealed form of the same exact reduction. The remaining stationarity
input is precisely the fresh-suffix law averaged over the current environment;
it is not assumed here. -/
theorem annealedCylinderIncrementMoment_succ_eq_restarted (n : ℕ) [NeZero n]
    (start : Vertex n) {m : ℕ} (d : Fin (m + 1) → ℝ)
    (hd : ∀ j, 0 ≤ d j) (k : Fin m) :
    annealedCylinderIncrementMoment n start d hd k.succ =
      ∑ ω : IceEnvironment n, (uniformData n).mass ω *
        ∫ q, sqNorm (displacement n
          (walkState n start q.2 (countThrough q.1 k.castSucc)).1
          (tailChoices (countThrough q.1 k.castSucc) q.2) (q.1 k.succ))
          ∂finiteJointLaw n ω start d hd := by
  unfold annealedCylinderIncrementMoment
  apply Finset.sum_congr rfl
  intro ω _
  rw [quenchedCylinderIncrementMoment_succ_eq_restarted]

end

end SquareIce.TorusWalk
