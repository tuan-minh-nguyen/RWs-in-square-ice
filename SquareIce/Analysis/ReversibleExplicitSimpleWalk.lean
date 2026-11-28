import SquareIce.Analysis.ReversibleHeightIdentity

/-!
# Explicit finite simple-walk paths and translated observable averages

A time-`n` path is a function `Fin n → Fin 4`, weighted by `(1/4)^n`.
Thus no independent-increment or product-measure axiom is needed: the finite
uniform path law, its operator average, and its distance bound use one object.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter
open Classical

namespace SquareIce.Analysis.ReversibleSimpleWalk

open SquareIce SquareIce.InfiniteVolume
open SquareIce.Analysis.ReversibleHeightIdentity

noncomputable section

/-- The four actual nearest-neighbor increments on the square lattice. -/
def walkStep : Fin 4 → Lattice :=
  ![step 0, -step 0, step 1, -step 1]

/-- Position after the explicit finite path of unit steps. -/
def walkPosition {n : ℕ} (p : Fin n → Fin 4) : Lattice :=
  ∑ i, walkStep (p i)

lemma walkPosition_cons {n : ℕ} (u : Fin 4) (p : Fin n → Fin 4) :
    walkPosition (Fin.cons u p) = walkStep u + walkPosition p := by
  simp [walkPosition, Fin.sum_univ_succ]

lemma sum_walkPosition_cons {M : Type*} [AddCommMonoid M]
    (v : Lattice → M) (n : ℕ) :
    (∑ p : Fin (n + 1) → Fin 4, v (walkPosition p)) =
      ∑ u : Fin 4, ∑ p : Fin n → Fin 4, v (walkStep u + walkPosition p) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Fin 4)
  have h := Fintype.sum_equiv e
    (fun q : Fin 4 × (Fin n → Fin 4) => v (walkStep q.1 + walkPosition q.2))
    (fun p : Fin (n + 1) → Fin 4 => v (walkPosition p))
    (fun q => by
      change v (walkStep q.1 + walkPosition q.2) =
        v (walkPosition (Fin.cons q.1 q.2))
      rw [walkPosition_cons])
  calc
    (∑ p : Fin (n + 1) → Fin 4, v (walkPosition p)) =
        ∑ q : Fin 4 × (Fin n → Fin 4), v (walkStep q.1 + walkPosition q.2) := h.symm
    _ = _ := Fintype.sum_prod_type _

lemma sum_walkPosition_one {M : Type*} [AddCommMonoid M] (v : Lattice → M) :
    (∑ p : Fin 1 → Fin 4, v (walkPosition p)) = ∑ u : Fin 4, v (walkStep u) := by
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4))
  intro p
  simp [walkPosition, Equiv.funUnique, Equiv.piUnique]

lemma sum_walkStep {M : Type*} [AddCommMonoid M] (v : Lattice → M) :
    (∑ u : Fin 4, v (walkStep u)) =
      v (step 0) + v (-step 0) + (v (step 1) + v (-step 1)) := by
  simp [walkStep, Fin.sum_univ_four, add_assoc]

/-- Real expectation of a lattice observable under the explicit uniform path
law at time `n`, including its normalizing weight. -/
def walkExpected (v : Lattice → ℝ) (n : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ n * ∑ p : Fin n → Fin 4, v (walkPosition p)

lemma walkExpected_zero (v : Lattice → ℝ) : walkExpected v 0 = v 0 := by
  simp [walkExpected, walkPosition]

lemma walkExpected_succ (v : Lattice → ℝ) (n : ℕ) :
    walkExpected v (n + 1) = (1 / 4 : ℝ) *
      ∑ u : Fin 4, walkExpected (fun z => v (walkStep u + z)) n := by
  rw [walkExpected, sum_walkPosition_cons v n]
  simp only [walkExpected, pow_succ, Finset.mul_sum]
  ring_nf

/-- Uniform path average of the canonical translated observable. -/
def walkTranslateAverage (D : StationaryModel) (n : ℕ) (f : D.H) : D.H :=
  (((1 / 4 : ℝ) ^ n : ℝ) : ℂ) •
    ∑ p : Fin n → Fin 4, D.translateL (walkPosition p) f

lemma walkTranslateAverage_zero (D : StationaryModel) (f : D.H) :
    walkTranslateAverage D 0 f = f := by
  simp [walkTranslateAverage, walkPosition]

lemma walkTranslateAverage_succ (D : StationaryModel) (n : ℕ) (f : D.H) :
    walkTranslateAverage D (n + 1) f = (1 / 4 : ℂ) •
      ∑ u : Fin 4, walkTranslateAverage D n (D.translateL (walkStep u) f) := by
  rw [walkTranslateAverage, sum_walkPosition_cons (fun z => D.translateL z f) n]
  simp only [walkTranslateAverage, pow_succ, Complex.ofReal_mul,
    Finset.smul_sum, smul_smul, D.translateL_apply_translateL]
  have hadd (u : Fin 4) (p : Fin n → Fin 4) :
      walkPosition p + walkStep u = walkStep u + walkPosition p := add_comm _ _
  simp_rw [hadd]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  push_cast
  ring_nf

lemma walkTranslateAverage_one (D : StationaryModel) (f : D.H) :
    walkTranslateAverage D 1 f = simpleWalkOperator D f := by
  rw [walkTranslateAverage, sum_walkPosition_one (fun z => D.translateL z f),
    simpleWalkOperator_apply]
  rw [sum_walkStep (fun z => D.translateL z f)]
  simp only [pow_one, Fin.sum_univ_two]

/-- Powers of the actual one-step operator are exactly the translated uniform
path averages; no matrix approximation is involved. -/
theorem simpleWalkOperator_pow_apply (D : StationaryModel) (n : ℕ) (f : D.H) :
    (simpleWalkOperator D ^ n) f = walkTranslateAverage D n f := by
  induction n generalizing f with
  | zero => rw [pow_zero, one_apply_eq_self, walkTranslateAverage_zero]
  | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, walkTranslateAverage_succ,
        sum_walkStep (fun z => walkTranslateAverage D n (D.translateL z f))]
      simp only [simpleWalkOperator_apply, map_smul, map_sum,
        walkTranslateAverage, D.translateL_apply_translateL,
        Fin.sum_univ_two, Complex.ofReal_pow]
      have hadd0 (p : Fin n → Fin 4) :
          walkPosition p + step 0 = step 0 + walkPosition p := add_comm _ _
      have haddm0 (p : Fin n → Fin 4) :
          walkPosition p + -step 0 = -step 0 + walkPosition p := add_comm _ _
      have hadd1 (p : Fin n → Fin 4) :
          walkPosition p + step 1 = step 1 + walkPosition p := add_comm _ _
      have haddm1 (p : Fin n → Fin 4) :
          walkPosition p + -step 1 = -step 1 + walkPosition p := add_comm _ _
      simp_rw [hadd0, haddm0, hadd1, haddm1]
      simp only [Finset.smul_sum, smul_add, smul_smul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      push_cast
      ring_nf

/-- The real one-step expectation in the same `step + position` order as the
translation composition law. -/
lemma walkExpected_succ_expand (v : Lattice → ℝ) (n : ℕ) :
    walkExpected v (n + 1) = (1 / 4 : ℝ) * ∑ j : Axis,
      (walkExpected (fun z => v (step j + z)) n +
       walkExpected (fun z => v (-step j + z)) n) := by
  rw [walkExpected_succ, Fin.sum_univ_two,
    sum_walkStep (fun x : Lattice => walkExpected (fun z => v (x + z)) n)]

end

end SquareIce.Analysis.ReversibleSimpleWalk
