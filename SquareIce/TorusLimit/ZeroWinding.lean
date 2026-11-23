import SquareIce.TorusLimit.TorusLimit

/-!
# The zero-winding square-ice torus sector

DCHLRR's Theorem 1.1 concerns height functions on the torus, equivalently
zero-winding six-vertex configurations.  We isolate that sector by vanishing
signed arrow sums on every row and column and construct explicit even-torus
examples.  Translation and reversal preserve the sector.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

noncomputable section

/-- Zero winding in both coordinate directions.  The first condition says
that every column has equally many forward/backward horizontal arrows; the
second is the analogous condition on every row for vertical arrows. -/
def ZeroWinding {n : ℕ} [NeZero n] (ω : IceEnvironment n) : Prop :=
  (∀ a : ZMod n, ∑ b : ZMod n, arrowIntValue (ω.1.arrow (a, b) 0) = 0) ∧
  (∀ b : ZMod n, ∑ a : ZMod n, arrowIntValue (ω.1.arrow (a, b) 1) = 0)

/-- The actual zero-winding torus state space used for periodic height
functions. -/
def ZeroWindingEnvironment (n : ℕ) [NeZero n] :=
  {ω : IceEnvironment n // ZeroWinding ω}

lemma zeroWinding_translate {n : ℕ} [NeZero n] (z : Vertex n) (ω : IceEnvironment n)
    (hω : ZeroWinding ω) : ZeroWinding (z +ᵥ ω) := by
  rcases z with ⟨a, b⟩
  constructor
  · intro x
    have hx := hω.1 (x + a)
    calc
      ∑ y : ZMod n, arrowIntValue (((a, b) +ᵥ ω).1.arrow (x, y) 0) =
          ∑ y : ZMod n, arrowIntValue (ω.1.arrow (x + a, y + b) 0) := rfl
      _ = ∑ y : ZMod n, arrowIntValue (ω.1.arrow (x + a, y) 0) := by
        simpa only [AddAction.toPerm_apply, vadd_eq_add, add_comm] using
          (Equiv.sum_comp (AddAction.toPerm b)
            (fun y : ZMod n => arrowIntValue (ω.1.arrow (x + a, y) 0)))
      _ = 0 := hx
  · intro y
    have hy := hω.2 (y + b)
    calc
      ∑ x : ZMod n, arrowIntValue (((a, b) +ᵥ ω).1.arrow (x, y) 1) =
          ∑ x : ZMod n, arrowIntValue (ω.1.arrow (x + a, y + b) 1) := rfl
      _ = ∑ x : ZMod n, arrowIntValue (ω.1.arrow (x, y + b) 1) := by
        simpa only [AddAction.toPerm_apply, vadd_eq_add, add_comm] using
          (Equiv.sum_comp (AddAction.toPerm a)
            (fun x : ZMod n => arrowIntValue (ω.1.arrow (x, y + b) 1)))
      _ = 0 := hy

lemma zeroWinding_reverse {n : ℕ} [NeZero n] (ω : IceEnvironment n)
    (hω : ZeroWinding ω) : ZeroWinding (reverse ω) := by
  constructor
  · intro a
    have h := hω.1 a
    calc
      ∑ b : ZMod n, arrowIntValue ((reverse ω).1.arrow (a, b) 0) =
          -(∑ b : ZMod n, arrowIntValue (ω.1.arrow (a, b) 0)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro b hb
        simp
      _ = 0 := by rw [h, neg_zero]
  · intro b
    have h := hω.2 b
    calc
      ∑ a : ZMod n, arrowIntValue ((reverse ω).1.arrow (a, b) 1) =
          -(∑ a : ZMod n, arrowIntValue (ω.1.arrow (a, b) 1)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro a ha
        simp
      _ = 0 := by rw [h, neg_zero]

/-- The sign used in an alternating row or column. -/
def alternatingSign (k : ℕ) : ℤ := if k % 2 = 0 then -1 else 1

lemma sum_alternatingSign (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), alternatingSign k = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp [alternatingSign, Nat.add_mod]

lemma sum_neg_alternatingSign (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), -alternatingSign k = 0 := by
  rw [Finset.sum_neg_distrib, sum_alternatingSign, neg_zero]

/-- An explicit checkerboard six-vertex configuration.  Horizontal arrows
alternate down each column, and vertical arrows alternate along each row. -/
def checkerConfiguration (n : ℕ) : Configuration n :=
  ⟨fun x i => if i = 0 then
      (if x.2.val % 2 = 0 then .backward else .forward)
    else
      (if x.1.val % 2 = 0 then .forward else .backward)⟩

lemma ice_checkerConfiguration (n : ℕ) : IceConfiguration (checkerConfiguration n) := by
  intro x
  simp [IceAt, checkerConfiguration, step, Arrow.value]

/-- The checkerboard as a member of the six-vertex state space. -/
def checkerEnvironment (n : ℕ) : IceEnvironment n :=
  ⟨checkerConfiguration n, ice_checkerConfiguration n⟩

lemma finEquiv_symm_val (n : ℕ) [NeZero n] (x : ZMod n) :
    (((ZMod.finEquiv n).symm x : Fin n) : ℕ) = x.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

lemma checker_zeroWinding (m : ℕ) [NeZero (2 * m)] :
    ZeroWinding (checkerEnvironment (2 * m)) := by
  constructor
  · intro a
    calc
      ∑ b : ZMod (2 * m),
          arrowIntValue ((checkerEnvironment (2 * m)).1.arrow (a, b) 0) =
          ∑ k : Fin (2 * m), alternatingSign k := by
        apply Fintype.sum_equiv (ZMod.finEquiv (2 * m)).symm
        intro b
        simp only [checkerEnvironment, checkerConfiguration, Fin.isValue,
          ↓reduceIte, arrowIntValue, alternatingSign]
        have hv := congrArg (fun k : ℕ => k % 2) (finEquiv_symm_val (2 * m) b)
        by_cases hb : b.val % 2 = 0 <;> simp [hb, hv]
      _ = ∑ k ∈ Finset.range (2 * m), alternatingSign k := by
        simpa only using (Fin.sum_univ_eq_sum_range alternatingSign (2 * m))
      _ = 0 := sum_alternatingSign m
  · intro b
    calc
      ∑ a : ZMod (2 * m),
          arrowIntValue ((checkerEnvironment (2 * m)).1.arrow (a, b) 1) =
          ∑ k : Fin (2 * m), -alternatingSign k := by
        apply Fintype.sum_equiv (ZMod.finEquiv (2 * m)).symm
        intro a
        simp only [checkerEnvironment, checkerConfiguration, Fin.isValue,
          one_ne_zero, ↓reduceIte, arrowIntValue, alternatingSign]
        have hv := congrArg (fun k : ℕ => k % 2) (finEquiv_symm_val (2 * m) a)
        by_cases ha : a.val % 2 = 0 <;> simp [ha, hv]
      _ = ∑ k ∈ Finset.range (2 * m), -alternatingSign k := by
        simpa only using (Fin.sum_univ_eq_sum_range (fun k => -alternatingSign k) (2 * m))
      _ = 0 := sum_neg_alternatingSign m

/-- Every positive even torus has an explicit zero-winding configuration. -/
theorem zeroWindingEnvironment_nonempty (k : ℕ) [NeZero (2 * (k + 1))] :
    Nonempty (ZeroWindingEnvironment (2 * (k + 1))) := by
  exact ⟨⟨checkerEnvironment (2 * (k + 1)), checker_zeroWinding (k + 1)⟩⟩

end
end SquareIce.TorusLimit

namespace SquareIce.TorusLimit

noncomputable section

lemma finEquiv_apply_cast (n : ℕ) [NeZero n] (k : Fin n) :
    ZMod.finEquiv n k = (k.val : ZMod n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      change k = Fin.ofNat (n + 1) k.val
      rw [Fin.ofNat_eq_cast]
      exact (Fin.cast_val_eq_self k).symm

/-- A whole shifted column sum is exactly the height gained by the normalized
height of the periodic lift after one vertical period. -/
theorem periodicLift_vertical_period {n : ℕ} [NeZero n] (ω : IceEnvironment n) :
    normalizedHeight (periodicLift ω) (0, (n : ℤ)) =
      ∑ b : ZMod n, arrowIntValue (ω.1.arrow (0, b) 0) := by
  have hsum :
      (∑ k : Fin n, arrowIntValue (ω.1.arrow (0, ((k.val + 1 : ℕ) : ZMod n)) 0)) =
        ∑ b : ZMod n, arrowIntValue (ω.1.arrow (0, b + 1) 0) := by
    apply Fintype.sum_equiv (ZMod.finEquiv n)
    intro k
    have heq : (((k.val + 1 : ℕ) : ZMod n)) = ZMod.finEquiv n k + 1 := by
      rw [finEquiv_apply_cast]
      push_cast
      rfl
    exact congrArg (fun b : ZMod n => arrowIntValue (ω.1.arrow (0, b) 0)) heq
  calc
    normalizedHeight (periodicLift ω) (0, (n : ℤ)) =
        ∑ k ∈ Finset.range n, arrowIntValue (ω.1.arrow (0, ((k + 1 : ℕ) : ZMod n)) 0) := by
      change intSum (fun j => verticalForm (periodicLift ω) (0, j)) (n : ℤ) +
        intSum (fun i => horizontalForm (periodicLift ω) (i, (n : ℤ))) (0 : ℤ) = _
      rw [intSum_zero, add_zero]
      change intSum (fun j => verticalForm (periodicLift ω) (0, j)) (Int.ofNat n) = _
      rw [intSum_ofNat]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [verticalForm, periodicLift, Prod.mk_add_mk, zero_add, vertexMod]
      exact congrArg (fun v : Vertex n => arrowIntValue (ω.1.arrow v 0))
        (by simp [vertexMod])
    _ = ∑ k : Fin n, arrowIntValue (ω.1.arrow (0, ((k.val + 1 : ℕ) : ZMod n)) 0) :=
      (Fin.sum_univ_eq_sum_range
        (fun k => arrowIntValue (ω.1.arrow (0, ((k + 1 : ℕ) : ZMod n)) 0)) n).symm
    _ = ∑ b : ZMod n, arrowIntValue (ω.1.arrow (0, b + 1) 0) := hsum
    _ = ∑ b : ZMod n, arrowIntValue (ω.1.arrow (0, b) 0) := by
      simpa only [AddAction.toPerm_apply, vadd_eq_add, add_comm] using
        (Equiv.sum_comp (AddAction.toPerm (1 : ZMod n))
          (fun b : ZMod n => arrowIntValue (ω.1.arrow (0, b) 0)))

/-- A whole shifted row sum is exactly minus the height gained after one
horizontal period. -/
theorem periodicLift_horizontal_period {n : ℕ} [NeZero n] (ω : IceEnvironment n) :
    normalizedHeight (periodicLift ω) ((n : ℤ), 0) =
      -(∑ a : ZMod n, arrowIntValue (ω.1.arrow (a, 0) 1)) := by
  have hsum :
      (∑ k : Fin n, arrowIntValue (ω.1.arrow (((k.val + 1 : ℕ) : ZMod n), 0) 1)) =
        ∑ a : ZMod n, arrowIntValue (ω.1.arrow (a + 1, 0) 1) := by
    apply Fintype.sum_equiv (ZMod.finEquiv n)
    intro k
    have heq : (((k.val + 1 : ℕ) : ZMod n)) = ZMod.finEquiv n k + 1 := by
      rw [finEquiv_apply_cast]
      push_cast
      rfl
    exact congrArg (fun a : ZMod n => arrowIntValue (ω.1.arrow (a, 0) 1)) heq
  calc
    normalizedHeight (periodicLift ω) ((n : ℤ), 0) =
        ∑ k ∈ Finset.range n, -arrowIntValue (ω.1.arrow (((k + 1 : ℕ) : ZMod n), 0) 1) := by
      change intSum (fun j => verticalForm (periodicLift ω) (0, j)) (0 : ℤ) +
        intSum (fun i => horizontalForm (periodicLift ω) (i, 0)) (n : ℤ) = _
      rw [intSum_zero, zero_add]
      change intSum (fun i => horizontalForm (periodicLift ω) (i, 0)) (Int.ofNat n) = _
      rw [intSum_ofNat]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [horizontalForm, periodicLift, Prod.mk_add_mk, add_zero, vertexMod]
      exact congrArg (fun v : Vertex n => -arrowIntValue (ω.1.arrow v 1))
        (by simp [vertexMod])
    _ = ∑ k : Fin n, -arrowIntValue (ω.1.arrow (((k.val + 1 : ℕ) : ZMod n), 0) 1) :=
      (Fin.sum_univ_eq_sum_range
        (fun k => -arrowIntValue (ω.1.arrow (((k + 1 : ℕ) : ZMod n), 0) 1)) n).symm
    _ = -(∑ k : Fin n, arrowIntValue (ω.1.arrow (((k.val + 1 : ℕ) : ZMod n), 0) 1)) :=
      Finset.sum_neg_distrib _
    _ = -(∑ a : ZMod n, arrowIntValue (ω.1.arrow (a + 1, 0) 1)) := congrArg Neg.neg hsum
    _ = -(∑ a : ZMod n, arrowIntValue (ω.1.arrow (a, 0) 1)) := by
      congr 1
      simpa only [AddAction.toPerm_apply, vadd_eq_add, add_comm] using
        (Equiv.sum_comp (AddAction.toPerm (1 : ZMod n))
          (fun a : ZMod n => arrowIntValue (ω.1.arrow (a, 0) 1)))

/-- Zero winding forces both period heights of the canonical normalized
full-plane height to vanish. -/
theorem zeroWinding_periodicHeight {n : ℕ} [NeZero n] (ω : IceEnvironment n)
    (hω : ZeroWinding ω) :
    normalizedHeight (periodicLift ω) (0, (n : ℤ)) = 0 ∧
      normalizedHeight (periodicLift ω) ((n : ℤ), 0) = 0 := by
  rw [periodicLift_vertical_period, periodicLift_horizontal_period]
  exact ⟨hω.1 0, by rw [hω.2 0, neg_zero]⟩

end
end SquareIce.TorusLimit

namespace SquareIce.TorusLimit

noncomputable section

/-- Summing the ice rule shows that adjacent columns have the same signed
horizontal-arrow sum. -/
lemma columnSum_pred {n : ℕ} [NeZero n] (ω : IceEnvironment n) (a : ZMod n) :
    (∑ b : ZMod n, arrowIntValue (ω.1.arrow (a - 1, b) 0)) =
      ∑ b : ZMod n, arrowIntValue (ω.1.arrow (a, b) 0) := by
  have hice (b : ZMod n) :
      arrowIntValue (ω.1.arrow (a, b) 0) - arrowIntValue (ω.1.arrow (a - 1, b) 0) +
        (arrowIntValue (ω.1.arrow (a, b) 1) -
          arrowIntValue (ω.1.arrow (a, b - 1) 1)) = 0 := by
    have h := ω.2 (a, b)
    simp [IceAt, Fin.sum_univ_two, step] at h
    simp only [← coe_arrowIntValue] at h
    have hi :
        arrowIntValue (ω.1.arrow (a, b) 0) + arrowIntValue (ω.1.arrow (a, b) 1) -
          (arrowIntValue (ω.1.arrow (a - 1, b) 0) +
            arrowIntValue (ω.1.arrow (a, b - 1) 1)) = 0 := by
      exact_mod_cast h
    linarith
  have hsum := Finset.sum_eq_zero (fun b (_ : b ∈ Finset.univ) => hice b)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have hreindex :
      (∑ b : ZMod n, arrowIntValue (ω.1.arrow (a, b - 1) 1)) =
        ∑ b : ZMod n, arrowIntValue (ω.1.arrow (a, b) 1) := by
    simpa only [AddAction.toPerm_apply, vadd_eq_add, sub_eq_add_neg, add_comm] using
      (Equiv.sum_comp (AddAction.toPerm (-1 : ZMod n))
        (fun b : ZMod n => arrowIntValue (ω.1.arrow (a, b) 1)))
  rw [hreindex] at hsum
  linarith

/-- The analogous conservation identity for vertical-arrow sums on rows. -/
lemma rowSum_pred {n : ℕ} [NeZero n] (ω : IceEnvironment n) (b : ZMod n) :
    (∑ a : ZMod n, arrowIntValue (ω.1.arrow (a, b - 1) 1)) =
      ∑ a : ZMod n, arrowIntValue (ω.1.arrow (a, b) 1) := by
  have hice (a : ZMod n) :
      arrowIntValue (ω.1.arrow (a, b) 0) - arrowIntValue (ω.1.arrow (a - 1, b) 0) +
        (arrowIntValue (ω.1.arrow (a, b) 1) -
          arrowIntValue (ω.1.arrow (a, b - 1) 1)) = 0 := by
    have h := ω.2 (a, b)
    simp [IceAt, Fin.sum_univ_two, step] at h
    simp only [← coe_arrowIntValue] at h
    have hi :
        arrowIntValue (ω.1.arrow (a, b) 0) + arrowIntValue (ω.1.arrow (a, b) 1) -
          (arrowIntValue (ω.1.arrow (a - 1, b) 0) +
            arrowIntValue (ω.1.arrow (a, b - 1) 1)) = 0 := by
      exact_mod_cast h
    linarith
  have hsum := Finset.sum_eq_zero (fun a (_ : a ∈ Finset.univ) => hice a)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have hreindex :
      (∑ a : ZMod n, arrowIntValue (ω.1.arrow (a - 1, b) 0)) =
        ∑ a : ZMod n, arrowIntValue (ω.1.arrow (a, b) 0) := by
    simpa only [AddAction.toPerm_apply, vadd_eq_add, sub_eq_add_neg, add_comm] using
      (Equiv.sum_comp (AddAction.toPerm (-1 : ZMod n))
        (fun a : ZMod n => arrowIntValue (ω.1.arrow (a, b) 0)))
  rw [hreindex] at hsum
  linarith

/-- Vanishing of the two base-period sums implies vanishing on every row and
column, by ice conservation and induction on representatives. -/
theorem zeroWinding_of_base {n : ℕ} [NeZero n] (ω : IceEnvironment n)
    (hc : (∑ b : ZMod n, arrowIntValue (ω.1.arrow (0, b) 0)) = 0)
    (hr : (∑ a : ZMod n, arrowIntValue (ω.1.arrow (a, 0) 1)) = 0) :
    ZeroWinding ω := by
  constructor
  · intro a
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective a
    induction k with
    | zero => simpa using hc
    | succ k ih =>
        have hs := columnSum_pred ω ((k + 1 : ℕ) : ZMod n)
        have hp : (((k + 1 : ℕ) : ZMod n) - 1) = (k : ZMod n) := by
          push_cast
          ring
        rw [hp, ih] at hs
        exact hs.symm
  · intro b
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective b
    induction k with
    | zero => simpa using hr
    | succ k ih =>
        have hs := rowSum_pred ω ((k + 1 : ℕ) : ZMod n)
        have hp : (((k + 1 : ℕ) : ZMod n) - 1) = (k : ZMod n) := by
          push_cast
          ring
        rw [hp, ih] at hs
        exact hs.symm

/-- Exact equivalence between zero period heights and both-directions zero
winding of a finite six-vertex torus configuration. -/
theorem zeroWinding_iff_periodicHeight {n : ℕ} [NeZero n] (ω : IceEnvironment n) :
    ZeroWinding ω ↔
      normalizedHeight (periodicLift ω) (0, (n : ℤ)) = 0 ∧
        normalizedHeight (periodicLift ω) ((n : ℤ), 0) = 0 := by
  constructor
  · exact zeroWinding_periodicHeight ω
  · intro h
    rw [periodicLift_vertical_period] at h
    apply zeroWinding_of_base ω h.1
    have hh := h.2
    rw [periodicLift_horizontal_period] at hh
    exact neg_eq_zero.mp hh

end
end SquareIce.TorusLimit
