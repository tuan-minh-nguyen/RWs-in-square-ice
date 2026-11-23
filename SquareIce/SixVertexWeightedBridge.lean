/-
Weighted square-torus six-vertex bridge.

The local vertex-weight mechanism is independently implemented from
PottsDiscontinuity's SixVertex/Defs.lean and SixVertex/LocalWeight.lean at
commit 435fb57856860eda7a65c8fec9e5fb29eff2b46b (Apache-2.0).  The root-law
transport and normalized cylinder results are new.  No upstream module is
imported.
-/
import SquareIce.SixVertexBridge
import SquareIce.TorusLimit.TorusLimit

namespace SquareIce.Environment.Torus.SixVertexWeightedBridge

open Finset
open scoped BigOperators ENNReal
open SquareIce.Environment.Torus.SixVertexBridge

noncomputable section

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

theorem inDegree_eq_two_iff_isSome (l r d u : Bool) :
    inDegree l r d u = 2 ↔ vertexType? l r d u ≠ none := by
  revert l r d u
  decide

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

/-- With `a=b=1`, a valid vertex has weight `c` exactly when its vertical arrows differ. -/
theorem localWeight_one_one (c : ℝ) (l r d u : Bool) :
    localWeight 1 1 c l r d u =
      if inDegree l r d u = 2 then (if d = u then 1 else c) else 0 := by
  cases l <;> cases r <;> cases d <;> cases u <;>
    simp [localWeight, vertexType?, vertexWeight, inDegree]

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

/-- Pull the general weight back to the actual root six-vertex state space. -/
def rootIceWeight (a b c : ℝ) (n : ℕ) (ω : IceEnvironment (n + 1)) : ℝ :=
  iceWeight a b c (iceEnvironmentEquiv n ω)

/-- The root finite-volume partition function transported through the exact state equivalence. -/
def rootPartition (a b c : ℝ) (n : ℕ) : ℝ := ∑ ω : IceEnvironment (n + 1), rootIceWeight a b c n ω

/-- Normalized real probability weights for nondegenerate parameter choices. -/
def rootNormalizedWeight (a b c : ℝ) (n : ℕ) (ω : IceEnvironment (n + 1)) : ℝ :=
  rootIceWeight a b c n ω / rootPartition a b c n

/-- Expectation of an arbitrary root observable in the weighted torus law. -/
def weightedExpectation (a b c : ℝ) (n : ℕ) (f : IceEnvironment (n + 1) → ℝ) : ℝ :=
  ∑ ω, rootNormalizedWeight a b c n ω * f ω

/-- Weighted probability of an arbitrary finite cylinder represented by its subtype. -/
def cylinderProbability (a b c : ℝ) (n : ℕ)
    (s : Set (IceEnvironment (n + 1))) [Fintype s] : ℝ :=
  ∑ ω : s, rootNormalizedWeight a b c n ω.1

/-- The root partition sum is exactly the mirrored `Z6V`, including a nonzero internal sum. -/
theorem rootPartition_eq_Z6V (a b c : ℝ) (n : ℕ) :
    rootPartition a b c n = Z6V a b c (n + 1) (n + 1) := by
  rw [Z6V_eq_sum_ice]
  exact Fintype.sum_equiv (iceEnvironmentEquiv n) (rootIceWeight a b c n)
    (iceWeight a b c) (fun _ => rfl)

/-- The pulled-back root mass is pointwise the full mirrored six-vertex weight. -/
theorem rootIceWeight_eq_w6V (a b c : ℝ) (n : ℕ) (ω : IceEnvironment (n + 1)) :
    rootIceWeight a b c n ω = w6V a b c (iceEnvironmentEquiv n ω).1 := by
  unfold rootIceWeight iceWeight
  exact (w6V_of_ice a b c (iceEnvironmentEquiv n ω).1 (iceEnvironmentEquiv n ω).2).symm

/-- Every pulled-back weight is nonnegative for nonnegative parameters. -/
theorem rootIceWeight_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (n : ℕ) (ω : IceEnvironment (n + 1)) : 0 ≤ rootIceWeight a b c n ω := by
  unfold rootIceWeight iceWeight
  exact mul_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)) (pow_nonneg hc _)

/-- The root partition function is nonnegative for nonnegative parameters. -/
theorem rootPartition_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (n : ℕ) :
    0 ≤ rootPartition a b c n := by
  unfold rootPartition
  exact Finset.sum_nonneg (fun ω _ => rootIceWeight_nonneg ha hb hc n ω)

/-- Every ice configuration has strictly positive weight for strictly positive parameters. -/
theorem rootIceWeight_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) (ω : IceEnvironment (n + 1)) : 0 < rootIceWeight a b c n ω := by
  unfold rootIceWeight iceWeight
  exact mul_pos (mul_pos (pow_pos ha _) (pow_pos hb _)) (pow_pos hc _)

/-- Nondegeneracy of the normalisation: it uses existence of an actual root ice configuration. -/
theorem rootPartition_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    0 < rootPartition a b c n := by
  unfold rootPartition
  exact Finset.sum_pos (fun ω _ => rootIceWeight_pos ha hb hc n ω) Finset.univ_nonempty

/-- For positive parameters the normalized root weights sum to one. -/
theorem rootNormalizedWeight_total {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) : ∑ ω, rootNormalizedWeight a b c n ω = 1 := by
  simp only [rootNormalizedWeight, ← Finset.sum_div]
  exact div_self (ne_of_gt (rootPartition_pos ha hb hc n))

/-- Every normalized root weight is nonnegative for nonnegative parameters. -/
theorem rootNormalizedWeight_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (n : ℕ) (ω : IceEnvironment (n + 1)) : 0 ≤ rootNormalizedWeight a b c n ω := by
  exact div_nonneg (rootIceWeight_nonneg ha hb hc n ω) (rootPartition_nonneg ha hb hc n)

/-- With positive parameters, no normalized point mass exceeds one. -/
theorem rootNormalizedWeight_le_one {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) (ω : IceEnvironment (n + 1)) : rootNormalizedWeight a b c n ω ≤ 1 := by
  rw [rootNormalizedWeight, div_le_iff₀ (rootPartition_pos ha hb hc n), one_mul]
  exact Finset.single_le_sum
    (fun η _ => rootIceWeight_nonneg ha.le hb.le hc.le n η) (Finset.mem_univ ω)

/-- Weighted expectation is the unnormalised weighted sum divided by the partition function. -/
theorem weightedExpectation_eq_quotient (a b c : ℝ) (n : ℕ)
    (f : IceEnvironment (n + 1) → ℝ) :
    weightedExpectation a b c n f =
      (∑ ω, rootIceWeight a b c n ω * f ω) / rootPartition a b c n := by
  simp only [weightedExpectation, rootNormalizedWeight, div_mul_eq_mul_div, Finset.sum_div]

/-- Arbitrary observables transport to the mirrored weighted ice subtype. -/
theorem weightedExpectation_eq_upstream (a b c : ℝ) (n : ℕ)
    (f : IceEnvironment (n + 1) → ℝ) :
    weightedExpectation a b c n f =
      (∑ ω : {ω : ArrowConfig (n + 1) (n + 1) // ω.IceRule},
        w6V a b c ω.1 * f ((iceEnvironmentEquiv n).symm ω)) / Z6V a b c (n + 1) (n + 1) := by
  rw [weightedExpectation_eq_quotient, rootPartition_eq_Z6V]
  congr 1
  exact Fintype.sum_equiv (iceEnvironmentEquiv n)
    (fun ω => rootIceWeight a b c n ω * f ω)
    (fun ω => w6V a b c ω.1 * f ((iceEnvironmentEquiv n).symm ω))
    (fun ω => by simp [rootIceWeight_eq_w6V])

/-- Every weighted cylinder probability is an explicit unnormalised-sum ratio. -/
theorem cylinderProbability_eq_quotient (a b c : ℝ) (n : ℕ)
    (s : Set (IceEnvironment (n + 1))) [Fintype s] :
    cylinderProbability a b c n s =
      (∑ ω : s, rootIceWeight a b c n ω.1) / rootPartition a b c n := by
  simp only [cylinderProbability, rootNormalizedWeight, Finset.sum_div]

/-- Cylinder probabilities are nonnegative for nonnegative parameters. -/
theorem cylinderProbability_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (n : ℕ) (s : Set (IceEnvironment (n + 1))) [Fintype s] :
    0 ≤ cylinderProbability a b c n s := by
  exact Finset.sum_nonneg (fun ω _ => rootNormalizedWeight_nonneg ha hb hc n ω.1)

/-- Cylinder probabilities are at most one for positive parameters. -/
theorem cylinderProbability_le_one {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) (s : Set (IceEnvironment (n + 1))) [Fintype s] :
    cylinderProbability a b c n s ≤ 1 := by
  classical
  calc
    cylinderProbability a b c n s =
        ∑ ω : IceEnvironment (n + 1),
          if ω ∈ s then rootNormalizedWeight a b c n ω else 0 := by
      unfold cylinderProbability
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (univ.filter fun ω : IceEnvironment (n + 1) => ω ∈ s)
        (by simp) _).symm
    _ ≤ ∑ ω, rootNormalizedWeight a b c n ω := by
      apply Finset.sum_le_sum
      intro ω _
      split_ifs
      · exact le_rfl
      · exact rootNormalizedWeight_nonneg ha.le hb.le hc.le n ω
    _ = 1 := rootNormalizedWeight_total ha hb hc n

/-- At unit parameters every pulled-back weight is one. -/
theorem rootIceWeight_one (n : ℕ) (ω : IceEnvironment (n + 1)) :
    rootIceWeight 1 1 1 n ω = 1 := by
  simp [rootIceWeight, iceWeight]

/-- At unit parameters the root partition function is the root state-space cardinality. -/
theorem rootPartition_one (n : ℕ) :
    rootPartition 1 1 1 n = Fintype.card (IceEnvironment (n + 1)) := by
  simp [rootPartition, rootIceWeight_one]

/-- The normalized unit weights are the literal reciprocal-cardinality root masses. -/
theorem rootNormalizedWeight_one (n : ℕ) (ω : IceEnvironment (n + 1)) :
    rootNormalizedWeight 1 1 1 n ω = (uniformData (n + 1)).mass ω := by
  simp [rootNormalizedWeight, rootPartition_one, rootIceWeight_one, uniformData]

/-- Specialising the weighted expectation recovers the actual root torus expectation. -/
theorem uniform_expectation_eq_weighted (n : ℕ) (f : IceEnvironment (n + 1) → ℝ) :
    (uniformData (n + 1)).expectation f = weightedExpectation 1 1 1 n f := by
  simp only [weightedExpectation, rootNormalizedWeight_one]
  rfl

/-- The actual root probability measure on any cylinder is the unit-weight cylinder sum. -/
theorem uniformMeasure_toReal_eq_cylinderProbability (n : ℕ)
    (s : Set (IceEnvironment (n + 1))) [Fintype s] :
    (SquareIce.TorusLimit.uniformMeasure (n + 1) s).toReal =
      cylinderProbability 1 1 1 n s := by
  rw [SquareIce.TorusLimit.uniformMeasure_apply]
  simp [cylinderProbability, rootNormalizedWeight, rootPartition_one,
    rootIceWeight_one, div_eq_mul_inv]

end
end SquareIce.Environment.Torus.SixVertexWeightedBridge
