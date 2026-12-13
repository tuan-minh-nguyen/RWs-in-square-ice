/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Real.Basic

/-!
# Local six-vertex weights

A Boolean arrow points in the positive axis direction when it is true.
The four arguments are the left, right, lower and upper arrows. We use
the vertex weights of the square-ice manuscript and the Boolean incidence
convention of PottsDiscontinuity's `SixVertex/Defs.lean` and
`SixVertex/LocalWeight.lean` at commit 435fb57856860eda7a65c8fec9e5fb29eff2b46b
(Apache-2.0).
-/

namespace SquareIce.Environment.Torus.SixVertexBridge

/-- Literal mirror of upstream `SixVertex.inDegree`. -/
def inDegree (l r d u : Bool) : ℕ :=
  (if l then 1 else 0) + (if r then 0 else 1) +
    (if d then 1 else 0) + (if u then 0 else 1)

end SquareIce.Environment.Torus.SixVertexBridge

namespace SquareIce.Environment.Torus.SixVertexWeightedBridge

open SquareIce.Environment.Torus.SixVertexBridge

/-- The six local vertex types, with the same orientation convention as the public source. -/
inductive VertexType where
  | t1 | t2 | t3 | t4 | t5 | t6
  deriving DecidableEq

/-- The local type determined by left, right, lower and upper Boolean arrows. -/
def vertexType? : Bool → Bool → Bool → Bool → Option VertexType
  | true, true, true, true => some .t1
  | false, false, false, false => some .t2
  | true, true, false, false => some .t3
  | false, false, true, true => some .t4
  | true, false, false, true => some .t5
  | false, true, true, false => some .t6
  | _, _, _, _ => none

/-- The three-parameter weight assigned to a local vertex type. -/
def vertexWeight (a b c : ℝ) : VertexType → ℝ
  | .t1 => a | .t2 => a
  | .t3 => b | .t4 => b
  | .t5 => c | .t6 => c

/-- Local weight, zero precisely when the four arrows violate the ice rule. -/
def localWeight (a b c : ℝ) (l r d u : Bool) : ℝ :=
  match vertexType? l r d u with
  | none => 0
  | some t => vertexWeight a b c t

theorem inDegree_eq_two_iff_isSome (l r d u : Bool) :
    inDegree l r d u = 2 ↔ vertexType? l r d u ≠ none := by
  revert l r d u
  decide

/-- With `a=b=1`, a valid vertex has weight `c` exactly when its vertical arrows differ. -/
theorem localWeight_one_one (c : ℝ) (l r d u : Bool) :
    localWeight 1 1 c l r d u =
      if inDegree l r d u = 2 then (if d = u then 1 else c) else 0 := by
  cases l <;> cases r <;> cases d <;> cases u <;>
    simp [localWeight, vertexType?, vertexWeight, inDegree]

/-- An ice vertex has positive weight when the three vertex weights are positive. -/
theorem localWeight_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {l r d u : Bool} (h : inDegree l r d u = 2) :
    0 < localWeight a b c l r d u := by
  have ht := (inDegree_eq_two_iff_isSome l r d u).1 h
  cases e : vertexType? l r d u with
  | none => exact (ht e).elim
  | some t =>
    cases t <;> simp only [localWeight, e, vertexWeight] <;> assumption

end SquareIce.Environment.Torus.SixVertexWeightedBridge
