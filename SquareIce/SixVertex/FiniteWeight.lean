import SquareIce.SixVertex.Bridge
import Mathlib.Tactic

set_option warningAsError true

/-!
# Finite six-vertex weights and partition sums

We express the torus weight as a product of local weights. In
`SquareIce.SixVertex.WeightedBridge` we identify the partition function
on the square torus. The Boolean conventions follow the Apache-2.0
PottsDiscontinuity sources at commit
435fb57856860eda7a65c8fec9e5fb29eff2b46b.
-/

namespace SquareIce.Environment.Torus.SixVertexWeightedBridge

open Finset
open scoped BigOperators
open SquareIce.Environment.Torus.SixVertexBridge

noncomputable section

/-- Number of vertices of a specified type in an arrow configuration. -/
def numType {N M : ℕ} (ω : ArrowConfig N M) (t : VertexType) : ℕ :=
  (univ.filter fun v => vertexType? (ω.left v) (ω.right v) (ω.below v) (ω.above v) = some t).card

/-- Unnormalised torus weight `(1.4)`, zero away from the ice rule. -/
def w6V {N M : ℕ} (a b c : ℝ) (ω : ArrowConfig N M) : ℝ :=
  if ω.IceRule then
    a ^ (numType ω .t1 + numType ω .t2) *
      b ^ (numType ω .t3 + numType ω .t4) *
        c ^ (numType ω .t5 + numType ω .t6)
  else 0

/-- Weight with straight-vertex parameters normalised to one. -/
def w6V1 {N M : ℕ} (c : ℝ) (ω : ArrowConfig N M) : ℝ := w6V 1 1 c ω

/-- The three-parameter finite-torus partition function. -/
def Z6V (a b c : ℝ) (N M : ℕ) : ℝ := ∑ ω : ArrowConfig N M, w6V a b c ω

/-- The straight-normalised finite-torus partition function. -/
def Z6V1 (c : ℝ) (N M : ℕ) : ℝ := Z6V 1 1 c N M

private theorem numType_eq_sum {N M : ℕ} (ω : ArrowConfig N M) (t : VertexType) :
    numType ω t = ∑ v : Fin N × Fin M,
      (if vertexType? (ω.left v) (ω.right v) (ω.below v) (ω.above v) = some t then 1 else 0) := by
  unfold numType
  rw [Finset.card_filter]

private theorem localWeight_eq_pow (a b c : ℝ) (l r d u : Bool)
    (h : vertexType? l r d u ≠ none) :
    localWeight a b c l r d u =
      a ^ ((if vertexType? l r d u = some .t1 then 1 else 0) +
            (if vertexType? l r d u = some .t2 then 1 else 0)) *
      b ^ ((if vertexType? l r d u = some .t3 then 1 else 0) +
            (if vertexType? l r d u = some .t4 then 1 else 0)) *
      c ^ ((if vertexType? l r d u = some .t5 then 1 else 0) +
            (if vertexType? l r d u = some .t6 then 1 else 0)) := by
  revert h
  cases l <;> cases r <;> cases d <;> cases u <;>
    simp [localWeight, vertexType?, vertexWeight]

/-- Exact product formula for the general six-vertex weight. -/
theorem w6V_eq_prod {N M : ℕ} (a b c : ℝ) (ω : ArrowConfig N M) :
    w6V a b c ω =
      ∏ v : Fin N × Fin M, localWeight a b c (ω.left v) (ω.right v) (ω.below v) (ω.above v) := by
  unfold w6V
  split_ifs with hice
  · have hne : ∀ v : Fin N × Fin M,
        vertexType? (ω.left v) (ω.right v) (ω.below v) (ω.above v) ≠ none :=
      fun v => (inDegree_eq_two_iff_isSome _ _ _ _).1 (hice v)
    rw [Finset.prod_congr rfl (fun v _ => localWeight_eq_pow a b c _ _ _ _ (hne v))]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← numType_eq_sum, ← numType_eq_sum,
      ← numType_eq_sum, ← numType_eq_sum, ← numType_eq_sum, ← numType_eq_sum]
  · unfold ArrowConfig.IceRule at hice
    push Not at hice
    obtain ⟨v, hv⟩ := hice
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    have : vertexType? (ω.left v) (ω.right v) (ω.below v) (ω.above v) = none := by
      by_contra hne
      exact hv ((inDegree_eq_two_iff_isSome _ _ _ _).2 hne)
    simp [localWeight, this]

/-- Product formula for the straight-normalised weight. -/
theorem w6V1_eq_prod {N M : ℕ} (c : ℝ) (ω : ArrowConfig N M) :
    w6V1 c ω =
      ∏ v : Fin N × Fin M, localWeight 1 1 c (ω.left v) (ω.right v) (ω.below v) (ω.above v) :=
  w6V_eq_prod 1 1 c ω

/-- The straight-normalised weight is the product over changes of the vertical arrow. -/
theorem w6V1_eq_verticalChangeProduct {N M : ℕ} (c : ℝ) (ω : ArrowConfig N M) :
    w6V1 c ω = if ω.IceRule then
      ∏ v : Fin N × Fin M, (if ω.below v = ω.above v then 1 else c) else 0 := by
  rw [w6V1_eq_prod]
  simp_rw [localWeight_one_one]
  rw [Finset.prod_ite_zero]
  simp only [mem_univ, forall_const]
  rfl

/-- On an ice configuration the `if` in `w6V` is redundant. -/
theorem w6V_of_ice {N M : ℕ} (a b c : ℝ) (ω : ArrowConfig N M) (hω : ω.IceRule) :
    w6V a b c ω =
      a ^ (numType ω .t1 + numType ω .t2) *
        b ^ (numType ω .t3 + numType ω .t4) *
          c ^ (numType ω .t5 + numType ω .t6) := by
  simp [w6V, hω]

/-- At equal unit parameters, the weight is precisely the ice-rule indicator. -/
theorem w6V_one_eq_indicator {N M : ℕ} (ω : ArrowConfig N M) :
    w6V 1 1 1 ω = if ω.IceRule then 1 else 0 := by
  simp [w6V]

/-- The partition sum can be restricted without loss to the ice subtype. -/
theorem Z6V_eq_sum_ice (a b c : ℝ) (N M : ℕ) :
    Z6V a b c N M =
      ∑ ω : {ω : ArrowConfig N M // ω.IceRule},
        a ^ (numType ω.1 .t1 + numType ω.1 .t2) *
          b ^ (numType ω.1 .t3 + numType ω.1 .t4) *
            c ^ (numType ω.1 .t5 + numType ω.1 .t6) := by
  classical
  unfold Z6V
  simp_rw [w6V]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (univ.filter fun ω : ArrowConfig N M => ω.IceRule)
    (by simp) _

/-- The equal-unit partition function counts precisely the ice configurations. -/
theorem Z6V_one_eq_card_ice (N M : ℕ) :
    Z6V 1 1 1 N M = Fintype.card {ω : ArrowConfig N M // ω.IceRule} := by
  rw [Z6V_eq_sum_ice]
  simp

/-- Unnormalised weight on the mirrored upstream ice subtype. -/
def iceWeight {N M : ℕ} (a b c : ℝ) (ω : {ω : ArrowConfig N M // ω.IceRule}) : ℝ :=
  a ^ (numType ω.1 .t1 + numType ω.1 .t2) *
    b ^ (numType ω.1 .t3 + numType ω.1 .t4) *
      c ^ (numType ω.1 .t5 + numType ω.1 .t6)

end
end SquareIce.Environment.Torus.SixVertexWeightedBridge
