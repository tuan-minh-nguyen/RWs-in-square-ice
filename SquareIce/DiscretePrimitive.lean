import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option warningAsError true

/-!
# Discrete primitives on integer lines and the square lattice

These are the existing primitive formulas and uniqueness proofs from
`SquareIce.Height`. We keep their declaration bodies and namespaces unchanged.
-/

namespace SquareIce

/-- The signed sum of `a 0`, ..., `a (n-1)` for positive `n`, and its negative
 analogue for negative `n`. -/
def intSum (a : ℤ → ℤ) : ℤ → ℤ
  | .ofNat n => ∑ k ∈ Finset.range n, a k
  | .negSucc n => -∑ k ∈ Finset.range (n + 1), a (-(k + 1 : ℤ))

@[simp] theorem intSum_zero (a : ℤ → ℤ) : intSum a 0 = 0 := by
  rfl

@[simp] theorem intSum_ofNat (a : ℤ → ℤ) (n : ℕ) :
    intSum a (Int.ofNat n) = ∑ k ∈ Finset.range n, a k := rfl

@[simp] theorem intSum_negSucc (a : ℤ → ℤ) (n : ℕ) :
    intSum a (Int.negSucc n) = -∑ k ∈ Finset.range (n + 1), a (-(k + 1 : ℤ)) := rfl

/-- Discrete fundamental theorem of calculus, successor form. -/
theorem intSum_succ (a : ℤ → ℤ) (n : ℤ) :
    intSum a (n + 1) = intSum a n + a n := by
  cases n with
  | ofNat n =>
      change (∑ k ∈ Finset.range (n + 1), a (k : ℤ)) =
        (∑ k ∈ Finset.range n, a (k : ℤ)) + a n
      exact Finset.sum_range_succ (fun k : ℕ => a (k : ℤ)) n
  | negSucc n =>
      cases n with
      | zero =>
          have hn : Int.negSucc 0 + 1 = 0 := by omega
          rw [hn, intSum_zero, intSum_negSucc]
          simp
      | succ n =>
          have hn : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
          rw [hn]
          simp only [intSum_negSucc, Finset.sum_range_succ]
          have ha : a (-(((n + 1 : ℕ) : ℤ) + 1)) = a (Int.negSucc (n + 1)) := by
            congr 1
          rw [ha]
          ring

/-- Discrete fundamental theorem of calculus, predecessor form. -/
theorem intSum_pred (a : ℤ → ℤ) (n : ℤ) :
    intSum a (n - 1) = intSum a n - a (n - 1) := by
  have h := intSum_succ a (n - 1)
  rw [sub_add_cancel] at h
  rw [h]
  ring

@[simp] theorem intSum_sub (f g : ℤ → ℤ) (n : ℤ) :
    intSum (fun k => f k - g k) n = intSum f n - intSum g n := by
  cases n with
  | ofNat n => simp [intSum, Finset.sum_sub_distrib]
  | negSucc n =>
      simp [intSum, Finset.sum_sub_distrib]
      ring

/-- The signed sum of consecutive differences telescopes at both ends of `ℤ`. -/
theorem intSum_succ_sub (a : ℤ → ℤ) (n : ℤ) :
    intSum (fun k => a (k + 1) - a k) n = a n - a 0 := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
      rw [intSum_succ, ih]
      ring
  | pred n ih =>
      rw [intSum_pred, ih]
      rw [sub_add_cancel]
      ring

/-- A normalized one-dimensional discrete primitive is unique. -/
theorem eq_intSum {f a : ℤ → ℤ} (hf0 : f 0 = 0)
    (hf : ∀ n, f (n + 1) - f n = a n) (n : ℤ) : f n = intSum a n := by
  induction n using Int.induction_on with
  | zero => simpa using hf0
  | succ n ih =>
      have h := hf n
      rw [intSum_succ, ← ih]
      linarith
  | pred n ih =>
      have h := hf (-(n : ℤ) - 1)
      rw [sub_add_cancel] at h
      rw [intSum_pred, ← ih]
      linarith

/-- The commutative square (curl-free) condition for a discrete one-form. -/
def Closed (u v : ℤ × ℤ → ℤ) : Prop :=
  ∀ x, u (x + (0, 1)) - u x = v (x + (1, 0)) - v x

/-- The primitive obtained by integrating vertically from the origin and then
 horizontally. -/
def potential (u v : ℤ × ℤ → ℤ) (x : ℤ × ℤ) : ℤ :=
  intSum (fun j => v (0, j)) x.2 + intSum (fun i => u (i, x.2)) x.1

@[simp] theorem potential_zero (u v : ℤ × ℤ → ℤ) : potential u v 0 = 0 := by
  simp [potential]

theorem potential_e1 (u v : ℤ × ℤ → ℤ) (x : ℤ × ℤ) :
    potential u v (x + (1, 0)) - potential u v x = u x := by
  rcases x with ⟨m, n⟩
  simp only [potential, Prod.mk_add_mk, add_zero]
  rw [intSum_succ]
  ring

theorem potential_e2 (u v : ℤ × ℤ → ℤ) (h : Closed u v) (x : ℤ × ℤ) :
    potential u v (x + (0, 1)) - potential u v x = v x := by
  rcases x with ⟨m, n⟩
  have curl (i : ℤ) :
      u (i, n + 1) - u (i, n) = v (i + 1, n) - v (i, n) := by
    simpa only [Prod.mk_add_mk, zero_add, add_zero] using h (i, n)
  simp only [potential, Prod.mk_add_mk, add_zero]
  rw [intSum_succ]
  have hi :
      intSum (fun i => u (i, n + 1)) m - intSum (fun i => u (i, n)) m =
        intSum (fun i => v (i + 1, n) - v (i, n)) m := by
    rw [← intSum_sub]
    apply congrArg (fun a : ℤ → ℤ => intSum a m)
    funext i
    exact curl i
  have ht := intSum_succ_sub (fun i => v (i, n)) m
  change intSum (fun i => v (i + 1, n) - v (i, n)) m = v (m, n) - v (0, n) at ht
  rw [ht] at hi
  rw [show intSum (fun i => u (i, n + 1)) m =
      intSum (fun i => u (i, n)) m +
        (v (m, n) - v (0, n)) by linarith [hi]]
  ring

/-- The normalized primitive of a discrete one-form is unique. -/
theorem potential_unique {u v : ℤ × ℤ → ℤ} {f : ℤ × ℤ → ℤ}
    (hf0 : f 0 = 0)
    (hf1 : ∀ x, f (x + (1, 0)) - f x = u x)
    (hf2 : ∀ x, f (x + (0, 1)) - f x = v x) :
    f = potential u v := by
  funext x
  rcases x with ⟨m, n⟩
  have vertical : f (0, n) = intSum (fun j => v (0, j)) n := by
    apply eq_intSum (f := fun j => f (0, j)) (a := fun j => v (0, j))
    · exact hf0
    · intro j
      simpa only [Prod.mk_add_mk, add_zero, zero_add] using hf2 (0, j)
  have horizontal : f (m, n) - f (0, n) = intSum (fun i => u (i, n)) m := by
    apply eq_intSum (f := fun i => f (i, n) - f (0, n))
      (a := fun i => u (i, n))
    · simp
    · intro i
      have hi : f (i + 1, n) - f (i, n) = u (i, n) := by
        simpa only [Prod.mk_add_mk, add_zero, zero_add] using hf1 (i, n)
      linarith
  change f (m, n) = intSum (fun j => v (0, j)) n + intSum (fun i => u (i, n)) m
  linarith

end SquareIce
