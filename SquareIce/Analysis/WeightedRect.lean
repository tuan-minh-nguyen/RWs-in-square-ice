import Mathlib

/-!
# Weighted rectangular edge spaces

This companion to `FiniteCellDuality.lean` constructs the actual positive
rectangular-grid edge weights and their normalized real `L²` inner product.
It proves the constants/means adjoint identity and the exact identity
`(const d)_U = d`.  Potential gradients, zero-boundary cancellation and the
plaquette operator are deliberately not assumed here.
-/

namespace SquareIce
namespace FiniteCell
namespace WeightedRect

noncomputable section
open scoped BigOperators InnerProductSpace Matrix

/-- A strictly positive weight used as an index of a type synonym, so the
weighted inner product can be inferred without out-of-parameter instances. -/
structure PositiveWeight (ι : Type*) where
  weight : ι → ℝ
  positive : ∀ i, 0 < weight i

/-- Real functions with the weighted `L²` structure defined below. -/
def WeightedSpace {ι : Type*} (w : PositiveWeight ι) := ι → ℝ

variable {ι : Type*} [Fintype ι] (w : PositiveWeight ι)

instance : AddCommGroup (WeightedSpace w) := inferInstanceAs (AddCommGroup (ι → ℝ))
instance : Module ℝ (WeightedSpace w) := inferInstanceAs (Module ℝ (ι → ℝ))

/-- The finite weighted `L²` inner-product core. -/
noncomputable instance weightedCore : InnerProductSpace.Core ℝ (WeightedSpace w) where
  inner x y := ∑ i, w.weight i * x i * y i
  conj_inner_symm x y := by
    simp only [map_sum, map_mul, starRingEnd_apply, star_trivial]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  add_left x y z := by
    change (∑ i, w.weight i * (x i + y i) * z i) = _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  smul_left x y r := by
    change (∑ i, w.weight i * (r * x i) * y i) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [starRingEnd_apply, star_trivial]
    ring
  re_inner_nonneg := by
    intro x
    change 0 ≤ ∑ i, w.weight i * x i * x i
    apply Finset.sum_nonneg
    intro i hi
    have h := mul_nonneg (w.positive i).le (sq_nonneg (x i))
    nlinarith
  definite := by
    intro x hx
    change (∑ i, w.weight i * x i * x i) = 0 at hx
    funext i
    have hn0 : ∀ j, 0 ≤ w.weight j * x j * x j := by
      intro j
      have h := mul_nonneg (w.positive j).le (sq_nonneg (x j))
      nlinarith
    have hn : w.weight i * x i * x i = 0 := by
      have hterm : w.weight i * x i * x i ≤ 0 := by
        rw [← hx]
        exact Finset.single_le_sum (fun j hj => hn0 j) (Finset.mem_univ i)
      exact le_antisymm hterm (hn0 i)
    have hwi : w.weight i ≠ 0 := (w.positive i).ne'
    simp only [mul_eq_zero, hwi, false_or] at hn
    change x i = 0
    rcases hn with h | h <;> exact h

noncomputable instance : NormedAddCommGroup (WeightedSpace w) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

noncomputable instance : InnerProductSpace ℝ (WeightedSpace w) :=
  InnerProductSpace.ofCore (𝕜 := ℝ)
    (inferInstance : PreInnerProductSpace.Core ℝ (WeightedSpace w))

instance : FiniteDimensional ℝ (WeightedSpace w) :=
  inferInstanceAs (FiniteDimensional ℝ (ι → ℝ))

@[simp] lemma weighted_inner (x y : WeightedSpace w) :
    inner ℝ x y = ∑ i, w.weight i * x i * y i := rfl

/-- A nondegenerate rectangle `{0,…,R₁}×{0,…,R₂}`. -/
structure Rect where
  size1 : ℕ
  size2 : ℕ
  positive1 : 0 < size1
  positive2 : 0 < size2

namespace Rect
variable (U : Rect)

abbrev Vertex := Fin (U.size1 + 1) × Fin (U.size2 + 1)
abbrev HorizontalEdge := {x : Vertex U // x.1.val < U.size1}
abbrev VerticalEdge := {x : Vertex U // x.2.val < U.size2}
abbrev Edge := HorizontalEdge U ⊕ VerticalEdge U

/-- The one-dimensional trapezoidal weight, with endpoint half weights. -/
def trap (n i : ℕ) : ℝ := if i = 0 ∨ i = n then 1 / 2 else 1

lemma trap_pos (n i : ℕ) : 0 < trap n i := by
  unfold trap
  split_ifs <;> norm_num

lemma trap_sum_range_succ (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range (n + 2), trap (n + 1) i) =
      (∑ i ∈ Finset.range (n + 1), trap n i) + 1 := by
  calc
    (∑ i ∈ Finset.range (n + 2), trap (n + 1) i) =
        (∑ i ∈ Finset.range n, trap (n + 1) i) +
          trap (n + 1) n + trap (n + 1) (n + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    _ = (∑ i ∈ Finset.range n, trap n i) + 1 + 1 / 2 := by
      have hs : (∑ i ∈ Finset.range n, trap (n + 1) i) =
          ∑ i ∈ Finset.range n, trap n i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hin : i < n := Finset.mem_range.mp hi
        simp only [trap, Nat.ne_of_lt hin, Nat.ne_of_lt (hin.trans n.lt_succ_self),
          false_or, reduceIte]
      rw [hs]
      have hn0 : n ≠ 0 := hn.ne'
      have hns : n ≠ n + 1 := Nat.ne_of_lt n.lt_succ_self
      simp [trap, hn0, hns]
    _ = (∑ i ∈ Finset.range n, trap n i) + trap n n + 1 := by
      simp [trap]
      ring
    _ = (∑ i ∈ Finset.range (n + 1), trap n i) + 1 := by
      rw [Finset.sum_range_succ]

lemma trap_sum_range (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range (n + 1), trap n i) = n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.sum_range_succ, trap]
  | succ n hn ih => rw [trap_sum_range_succ n hn, ih]; norm_num

lemma trap_sum_fin (n : ℕ) (hn : 0 < n) :
    (∑ i : Fin (n + 1), trap n i.val) = n := by
  rw [Fin.sum_univ_eq_sum_range (trap n) (n + 1), trap_sum_range n hn]

/-- Total area `R₁R₂`, used in the denominator of the edge inner product. -/
def area : ℝ := (U.size1 : ℝ) * (U.size2 : ℝ)

lemma area_pos : 0 < area U := mul_pos (Nat.cast_pos.mpr U.positive1)
  (Nat.cast_pos.mpr U.positive2)

/-- Unnormalized transverse edge masses (the weight independent of the edge's
own direction). -/
def mass : Edge U → ℝ
  | Sum.inl x => trap U.size2 x.val.2.val
  | Sum.inr x => trap U.size1 x.val.1.val

/-- The exact paper weight `w_U(e)/|U|`, including the `1/|U|` factor. -/
def weight (e : Edge U) : ℝ := (area U)⁻¹ * mass U e

lemma weight_pos (e : Edge U) : 0 < weight U e := by
  apply mul_pos (inv_pos.mpr (area_pos U))
  cases e <;> simp [mass, trap_pos]

def positiveWeight : PositiveWeight (Edge U) := ⟨weight U, weight_pos U⟩

abbrev EdgeField := WeightedSpace (positiveWeight U)

/-- Equivalence between horizontal edges and their two coordinate indices. -/
def horizontalEquiv : Fin U.size1 × Fin (U.size2 + 1) ≃ HorizontalEdge U where
  toFun z := ⟨(z.1.castSucc, z.2), z.1.isLt⟩
  invFun x := ⟨Fin.castLT x.val.1 x.property, x.val.2⟩
  left_inv z := by ext <;> rfl
  right_inv x := by ext <;> rfl

/-- Equivalence between vertical edges and their two coordinate indices. -/
def verticalEquiv : Fin (U.size1 + 1) × Fin U.size2 ≃ VerticalEdge U where
  toFun z := ⟨(z.1, z.2.castSucc), z.2.isLt⟩
  invFun x := ⟨x.val.1, Fin.castLT x.val.2 x.property⟩
  left_inv z := by ext <;> rfl
  right_inv x := by ext <;> rfl

lemma horizontal_mass_total :
    (∑ e : HorizontalEdge U, mass U (Sum.inl e)) = area U := by
  calc
    (∑ e : HorizontalEdge U, mass U (Sum.inl e)) =
        ∑ z : Fin U.size1 × Fin (U.size2 + 1),
          mass U (Sum.inl (horizontalEquiv U z)) := by
      symm
      exact Fintype.sum_equiv (horizontalEquiv U) _ _ (fun z => rfl)
    _ = ∑ _i : Fin U.size1, (U.size2 : ℝ) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i hi
      exact trap_sum_fin U.size2 U.positive2
    _ = area U := by simp [area, Nat.cast_mul]

lemma vertical_mass_total :
    (∑ e : VerticalEdge U, mass U (Sum.inr e)) = area U := by
  calc
    (∑ e : VerticalEdge U, mass U (Sum.inr e)) =
        ∑ z : Fin (U.size1 + 1) × Fin U.size2,
          mass U (Sum.inr (verticalEquiv U z)) := by
      symm
      exact Fintype.sum_equiv (verticalEquiv U) _ _ (fun z => rfl)
    _ = ∑ _y : Fin U.size2, (U.size1 : ℝ) := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      exact trap_sum_fin U.size1 U.positive1
    _ = area U := by simp [area, Nat.cast_mul, mul_comm]

lemma horizontal_weight_total :
    (∑ e : HorizontalEdge U, weight U (Sum.inl e)) = 1 := by
  simp_rw [weight]
  rw [← Finset.mul_sum, horizontal_mass_total]
  exact inv_mul_cancel₀ (area_pos U).ne'

lemma vertical_weight_total :
    (∑ e : VerticalEdge U, weight U (Sum.inr e)) = 1 := by
  simp_rw [weight]
  rw [← Finset.mul_sum, vertical_mass_total]
  exact inv_mul_cancel₀ (area_pos U).ne'

end Rect
end
end WeightedRect
end FiniteCell
end SquareIce


namespace SquareIce
namespace FiniteCell
namespace WeightedRect
noncomputable section
open scoped BigOperators InnerProductSpace Matrix

namespace Rect
variable (U : Rect)

/-- Constant vector edge fields, with horizontal and vertical components
`d 0` and `d 1`. -/
def constant : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EdgeField U where
  toFun d e := match e with
    | Sum.inl _ => d 0
    | Sum.inr _ => d 1
  map_add' d d' := by
    funext e
    cases e <;> rfl
  map_smul' a d := by
    funext e
    cases e <;> rfl

/-- The two normalized edge means, again including the factor `1/|U|`. -/
def mean : EdgeField U →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun F := WithLp.toLp 2 ![
    ∑ e : HorizontalEdge U, weight U (Sum.inl e) * F (Sum.inl e),
    ∑ e : VerticalEdge U, weight U (Sum.inr e) * F (Sum.inr e)]
  map_add' F G := by
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i
    · change (∑ e : HorizontalEdge U, weight U (Sum.inl e) *
        (F (Sum.inl e) + G (Sum.inl e))) =
        (∑ e : HorizontalEdge U, weight U (Sum.inl e) * F (Sum.inl e)) +
        (∑ e : HorizontalEdge U, weight U (Sum.inl e) * G (Sum.inl e))
      simp only [mul_add]
      exact Finset.sum_add_distrib
    · change (∑ e : VerticalEdge U, weight U (Sum.inr e) *
        (F (Sum.inr e) + G (Sum.inr e))) =
        (∑ e : VerticalEdge U, weight U (Sum.inr e) * F (Sum.inr e)) +
        (∑ e : VerticalEdge U, weight U (Sum.inr e) * G (Sum.inr e))
      simp only [mul_add]
      exact Finset.sum_add_distrib
  map_smul' a F := by
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i
    · change (∑ e : HorizontalEdge U, weight U (Sum.inl e) * (a * F (Sum.inl e))) =
        a * ∑ e : HorizontalEdge U, weight U (Sum.inl e) * F (Sum.inl e)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      ac_rfl
    · change (∑ e : VerticalEdge U, weight U (Sum.inr e) * (a * F (Sum.inr e))) =
        a * ∑ e : VerticalEdge U, weight U (Sum.inr e) * F (Sum.inr e)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      ac_rfl

@[simp] lemma constant_apply_inl (d : EuclideanSpace ℝ (Fin 2))
    (e : HorizontalEdge U) : constant U d (Sum.inl e) = d 0 := rfl

@[simp] lemma constant_apply_inr (d : EuclideanSpace ℝ (Fin 2))
    (e : VerticalEdge U) : constant U d (Sum.inr e) = d 1 := rfl

@[simp] lemma mean_apply_zero (F : EdgeField U) : mean U F 0 =
    ∑ e : HorizontalEdge U, weight U (Sum.inl e) * F (Sum.inl e) := rfl

@[simp] lemma mean_apply_one (F : EdgeField U) : mean U F 1 =
    ∑ e : VerticalEdge U, weight U (Sum.inr e) * F (Sum.inr e) := rfl

/-- Exact `(p)_U = p` identity for normalized rectangular edge weights. -/
theorem mean_constant (d : EuclideanSpace ℝ (Fin 2)) : mean U (constant U d) = d := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  fin_cases i
  · change (∑ e : HorizontalEdge U, weight U (Sum.inl e) * d 0) = d 0
    calc
      (∑ e : HorizontalEdge U, weight U (Sum.inl e) * d 0) =
          (∑ e : HorizontalEdge U, weight U (Sum.inl e)) * d 0 := by
            rw [Finset.sum_mul]
      _ = d 0 := by rw [horizontal_weight_total, one_mul]
  · change (∑ e : VerticalEdge U, weight U (Sum.inr e) * d 1) = d 1
    calc
      (∑ e : VerticalEdge U, weight U (Sum.inr e) * d 1) =
          (∑ e : VerticalEdge U, weight U (Sum.inr e)) * d 1 := by
            rw [Finset.sum_mul]
      _ = d 1 := by rw [vertical_weight_total, one_mul]

/-- Constants and means are adjoint in the actual normalized weighted edge
inner product.  This is exactly the `hcm` interface of `FiniteCellDuality`. -/
theorem constant_inner (d : EuclideanSpace ℝ (Fin 2)) (F : EdgeField U) :
    inner ℝ (constant U d) F = inner ℝ d (mean U F) := by
  rw [weighted_inner, Fintype.sum_sum_type, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [constant_apply_inl, constant_apply_inr, mean_apply_zero, mean_apply_one,
    RCLike.inner_apply, starRingEnd_apply, star_trivial]
  rw [Finset.sum_mul, Finset.sum_mul]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro e he
    simp only [positiveWeight]
    ac_rfl
  · apply Finset.sum_congr rfl
    intro e he
    simp only [positiveWeight]
    ac_rfl

end Rect
end
end WeightedRect
end FiniteCell
end SquareIce
