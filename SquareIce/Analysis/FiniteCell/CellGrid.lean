import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Finite rectangular cells with their exact boundary weights

This module constructs the finite-dimensional geometry used in `(celk)` and
`(celmin)`. A rectangle with `m` horizontal and `n` vertical bonds has
`(m+1) × (n+1)` vertices. Horizontal and vertical bonds are separate finite
types, so no exterior bond occurs in any sum.
-/

namespace SquareIce.CellGrid

open scoped BigOperators

/-- A nondegenerate finite rectangular cell. -/
structure Rect where
  m : ℕ
  n : ℕ
  hm : 0 < m
  hn : 0 < n

namespace Natural

def rectSum (m n : ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, g i j

lemma rectSum_neg (g : ℕ → ℕ → ℝ) (m n : ℕ) :
    rectSum m n (fun i j => -g i j) = -rectSum m n g := by
  simp only [rectSum, Finset.sum_neg_distrib]

def dp (g : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := g (i + 1) (j + 1) - g i j
def dm (g : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := g i (j + 1) - g (i + 1) j

def jac (u f : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  dp u i j * dm f i j - dm u i j * dp f i j

lemma rectSum_horizontal (g : ℕ → ℕ → ℝ) (m n : ℕ) :
    rectSum m n (fun i j => g (i + 1) j - g i j) =
      ∑ j ∈ Finset.range n, (g m j - g 0 j) := by
  unfold rectSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Finset.sum_sub_distrib] using Finset.sum_range_sub (fun i => g i j) m

lemma rectSum_vertical (g : ℕ → ℕ → ℝ) (m n : ℕ) :
    rectSum m n (fun i j => g i (j + 1) - g i j) =
      ∑ i ∈ Finset.range m, (g i n - g i 0) := by
  unfold rectSum
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Finset.sum_sub_distrib] using Finset.sum_range_sub (fun j => g i j) n

lemma rectSum_jac_zero (u f : ℕ → ℕ → ℝ) (m n : ℕ)
    (hu : ∀ i j, (i = 0 ∨ i = m ∨ j = 0 ∨ j = n) → u i j = 0) :
    rectSum m n (jac u f) = 0 := by
  let W : ℕ → ℕ → ℝ := fun i j => u i j * f (i - 1) j
  let S : ℕ → ℕ → ℝ := fun i j => u i j * f i (j - 1)
  let N : ℕ → ℕ → ℝ := fun i j => u i j * f i (j + 1)
  let E : ℕ → ℕ → ℝ := fun i j => u i j * f (i + 1) j
  have hp : ∀ i j, jac u f i j =
      (W (i + 1) (j + 1) - W (i + 1) j) +
      (-S (i + 1) (j + 1) + S i (j + 1)) +
      (-N i j + N (i + 1) j) +
      (E i j - E i (j + 1)) := by
    intro i j
    simp only [jac, dp, dm, W, S, N, E, Nat.add_sub_cancel]
    ring
  have hW : rectSum m n (fun i j => W (i + 1) (j + 1) - W (i + 1) j) = 0 := by
    rw [show (fun i j => W (i + 1) (j + 1) - W (i + 1) j) =
      (fun i j => (fun k j => W (k + 1) j) i (j + 1) - (fun k j => W (k + 1) j) i j) by rfl]
    rw [rectSum_vertical]
    apply Finset.sum_eq_zero
    intro i _
    simp only [W]
    rw [hu (i + 1) n (Or.inr (Or.inr (Or.inr rfl))),
      hu (i + 1) 0 (Or.inr (Or.inr (Or.inl rfl)))]
    ring
  have hS : rectSum m n (fun i j => -S (i + 1) (j + 1) + S i (j + 1)) = 0 := by
    have heq : (fun i j => -S (i + 1) (j + 1) + S i (j + 1)) =
        (fun i j => -(S (i + 1) (j + 1) - S i (j + 1))) := by
      funext i j; ring
    rw [heq, rectSum_neg]
    rw [rectSum_horizontal (fun i j => S i (j + 1))]
    simp only [S]
    apply neg_eq_zero.mpr
    apply Finset.sum_eq_zero
    intro j _
    rw [hu m (j + 1) (Or.inr (Or.inl rfl)), hu 0 (j + 1) (Or.inl rfl)]
    ring
  have hN : rectSum m n (fun i j => -N i j + N (i + 1) j) = 0 := by
    have heq : (fun i j => -N i j + N (i + 1) j) =
        (fun i j => N (i + 1) j - N i j) := by funext i j; ring
    rw [heq, rectSum_horizontal]
    apply Finset.sum_eq_zero
    intro j _
    simp only [N]
    rw [hu m j (Or.inr (Or.inl rfl)), hu 0 j (Or.inl rfl)]
    ring
  have hE : rectSum m n (fun i j => E i j - E i (j + 1)) = 0 := by
    have heq : (fun i j => E i j - E i (j + 1)) =
        (fun i j => -(E i (j + 1) - E i j)) := by funext i j; ring
    rw [heq, rectSum_neg, rectSum_vertical]
    apply neg_eq_zero.mpr
    apply Finset.sum_eq_zero
    intro i _
    simp only [E]
    rw [hu i n (Or.inr (Or.inr (Or.inr rfl))), hu i 0 (Or.inr (Or.inr (Or.inl rfl)))]
    ring
  calc
    rectSum m n (jac u f) = rectSum m n (fun i j =>
      (W (i + 1) (j + 1) - W (i + 1) j) +
      (-S (i + 1) (j + 1) + S i (j + 1)) +
      (-N i j + N (i + 1) j) +
      (E i j - E i (j + 1))) := by
        unfold rectSum
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact hp i j
    _ = rectSum m n (fun i j => W (i + 1) (j + 1) - W (i + 1) j) +
        rectSum m n (fun i j => -S (i + 1) (j + 1) + S i (j + 1)) +
        rectSum m n (fun i j => -N i j + N (i + 1) j) +
        rectSum m n (fun i j => E i j - E i (j + 1)) := by
      simp only [rectSum, Finset.sum_add_distrib]
    _ = 0 := by rw [hW, hS, hN, hE]; ring

end Natural

namespace Rect

noncomputable section

variable (U : Rect)

abbrev Vertex := Fin (U.m + 1) × Fin (U.n + 1)
abbrev Face := Fin U.m × Fin U.n
abbrev HEdge := Fin U.m × Fin (U.n + 1)
abbrev VEdge := Fin (U.m + 1) × Fin U.n
abbrev Edge := HEdge U ⊕ VEdge U

/-- Physical degrees of freedom on the positive bonds. -/
def EdgeField := Edge U → ℝ

instance : AddCommGroup (EdgeField U) := inferInstanceAs (AddCommGroup (Edge U → ℝ))
instance : Module ℝ (EdgeField U) := inferInstanceAs (Module ℝ (Edge U → ℝ))
instance : Fintype (Edge U) := inferInstanceAs (Fintype (HEdge U ⊕ VEdge U))
instance : DecidableEq (Edge U) := inferInstanceAs (DecidableEq (HEdge U ⊕ VEdge U))

@[simp] lemma edgeField_add_apply (F G : EdgeField U) (e : Edge U) :
    (F + G) e = F e + G e := rfl
@[simp] lemma edgeField_zero_apply (e : Edge U) : (0 : EdgeField U) e = 0 := rfl
@[simp] lemma edgeField_smul_apply (c : ℝ) (F : EdgeField U) (e : Edge U) :
    (c • F) e = c * F e := rfl

/-- `1/2` at either endpoint of a coordinate interval and `1` inside. -/
def coordWeight (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  if i.val = 0 ∨ i.val = N then 1 / 2 else 1

lemma coordWeight_pos {N : ℕ} (i : Fin (N + 1)) : 0 < coordWeight N i := by
  unfold coordWeight
  split <;> norm_num

lemma coordWeight_le_one {N : ℕ} (i : Fin (N + 1)) : coordWeight N i ≤ 1 := by
  unfold coordWeight
  split <;> norm_num

lemma coordWeight_ne_zero {N : ℕ} (i : Fin (N + 1)) : coordWeight N i ≠ 0 :=
  (coordWeight_pos i).ne'

/-- The exact vertex multiplicity `w_U(x)`. -/
def vertexWeight (x : Vertex U) : ℝ := coordWeight U.m x.1 * coordWeight U.n x.2

/-- The exact positive-bond multiplicity `w_U(x,i)`. -/
def edgeWeight : Edge U → ℝ
  | Sum.inl e => coordWeight U.n e.2
  | Sum.inr e => coordWeight U.m e.1

lemma edgeWeight_pos (e : Edge U) : 0 < edgeWeight U e := by
  cases e <;> exact coordWeight_pos _

lemma edgeWeight_le_one (e : Edge U) : edgeWeight U e ≤ 1 := by
  cases e <;> exact coordWeight_le_one _

lemma vertexWeight_pos (x : Vertex U) : 0 < vertexWeight U x :=
  mul_pos (coordWeight_pos _) (coordWeight_pos _)

/-- The paper's area `|U|`, as a positive real. -/
def area : ℝ := (U.m : ℝ) * (U.n : ℝ)

lemma area_pos : 0 < area U := mul_pos (Nat.cast_pos.mpr U.hm) (Nat.cast_pos.mpr U.hn)
lemma area_ne_zero : area U ≠ 0 := (area_pos U).ne'

/-- The normalized weighted vertex pairing. -/
def vertexInner (f g : Vertex U → ℝ) : ℝ :=
  (area U)⁻¹ * ∑ x, vertexWeight U x * f x * g x

/-- The normalized weighted edge pairing before installing it as the
`InnerProductSpace` instance. -/
def edgeInner (F H : EdgeField U) : ℝ :=
  (area U)⁻¹ * ∑ e, edgeWeight U e * F e * H e

lemma edgeInner_comm (F H : EdgeField U) : edgeInner U F H = edgeInner U H F := by
  unfold edgeInner
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  ring

lemma edgeInner_add_left (F G H : EdgeField U) :
    edgeInner U (F + G) H = edgeInner U F H + edgeInner U G H := by
  simp only [edgeInner, edgeField_add_apply]
  rw [← mul_add]
  congr 1
  simp_rw [show ∀ e : Edge U, edgeWeight U e * (F e + G e) * H e =
    edgeWeight U e * F e * H e + edgeWeight U e * G e * H e by intro e; ring]
  exact Finset.sum_add_distrib

lemma edgeInner_smul_left (c : ℝ) (F H : EdgeField U) :
    edgeInner U (c • F) H = c * edgeInner U F H := by
  simp only [edgeInner, edgeField_smul_apply]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

lemma edgeInner_self_nonneg (F : EdgeField U) : 0 ≤ edgeInner U F F := by
  apply mul_nonneg (inv_nonneg.mpr (area_pos U).le)
  apply Finset.sum_nonneg
  intro e _
  have hw := (edgeWeight_pos U e).le
  nlinarith [sq_nonneg (F e)]

lemma edgeInner_self_eq_zero_iff (F : EdgeField U) :
    edgeInner U F F = 0 ↔ F = 0 := by
  constructor
  · intro h
    have hs : (∑ e, edgeWeight U e * F e * F e) = 0 := by
      have ha : (area U)⁻¹ ≠ 0 := inv_ne_zero (area_ne_zero U)
      exact (mul_eq_zero.mp h).resolve_left ha
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => by
      have hw := (edgeWeight_pos U e).le
      nlinarith [sq_nonneg (F e)])).mp hs
    funext e
    have he := hz e (Finset.mem_univ e)
    have hw : edgeWeight U e ≠ 0 := (edgeWeight_pos U e).ne'
    have he' : edgeWeight U e * (F e * F e) = 0 := by
      simpa only [mul_assoc] using he
    have : F e * F e = 0 := (mul_eq_zero.mp he').resolve_left hw
    exact mul_self_eq_zero.mp this
  · rintro rfl
    simp [edgeInner]

/-- Positive-definite core for the actual normalized weighted edge product. -/
@[instance_reducible] noncomputable instance edgeCore : InnerProductSpace.Core ℝ (EdgeField U) where
  inner := edgeInner U
  conj_inner_symm F H := by exact edgeInner_comm U H F
  re_inner_nonneg F := edgeInner_self_nonneg U F
  add_left := edgeInner_add_left U
  smul_left F H c := edgeInner_smul_left U c F H
  definite F h := (edgeInner_self_eq_zero_iff U F).mp h

@[instance_reducible] noncomputable instance : NormedAddCommGroup (EdgeField U) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

@[instance_reducible] noncomputable instance : InnerProductSpace ℝ (EdgeField U) :=
  InnerProductSpace.ofCore (𝕜 := ℝ) (F := EdgeField U)
    (inferInstance : PreInnerProductSpace.Core ℝ (EdgeField U))

noncomputable instance : FiniteDimensional ℝ (EdgeField U) :=
  inferInstanceAs (FiniteDimensional ℝ (Edge U → ℝ))

@[simp] lemma inner_eq_edgeInner (F H : EdgeField U) :
    inner ℝ F H = edgeInner U F H := rfl

lemma norm_sq_eq_sum (F : EdgeField U) :
    ‖F‖ ^ 2 = (area U)⁻¹ * ∑ e, edgeWeight U e * F e * F e := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ)]
  exact inner_eq_edgeInner U F F

/-- Discrete forward gradient on the finite positive-bond type. -/
def gradient : (Vertex U → ℝ) →ₗ[ℝ] EdgeField U where
  toFun f := fun e => match e with
    | Sum.inl e => f (e.1.succ, e.2) - f (e.1.castSucc, e.2)
    | Sum.inr e => f (e.1, e.2.succ) - f (e.1, e.2.castSucc)
  map_add' f g := by
    funext e
    cases e with
    | inl e =>
      change f (e.1.succ, e.2) + g (e.1.succ, e.2) -
        (f (e.1.castSucc, e.2) + g (e.1.castSucc, e.2)) =
        (f (e.1.succ, e.2) - f (e.1.castSucc, e.2)) +
          (g (e.1.succ, e.2) - g (e.1.castSucc, e.2))
      ring
    | inr e =>
      change f (e.1, e.2.succ) + g (e.1, e.2.succ) -
        (f (e.1, e.2.castSucc) + g (e.1, e.2.castSucc)) =
        (f (e.1, e.2.succ) - f (e.1, e.2.castSucc)) +
          (g (e.1, e.2.succ) - g (e.1, e.2.castSucc))
      ring
  map_smul' c f := by
    funext e
    cases e with
    | inl e =>
      change c * f (e.1.succ, e.2) - c * f (e.1.castSucc, e.2) =
        c * (f (e.1.succ, e.2) - f (e.1.castSucc, e.2))
      ring
    | inr e =>
      change c * f (e.1, e.2.succ) - c * f (e.1, e.2.castSucc) =
        c * (f (e.1, e.2.succ) - f (e.1, e.2.castSucc))
      ring

@[simp] lemma gradient_h (f : Vertex U → ℝ) (e : HEdge U) :
    gradient U f (Sum.inl e) = f (e.1.succ, e.2) - f (e.1.castSucc, e.2) := rfl

@[simp] lemma gradient_v (f : Vertex U → ℝ) (e : VEdge U) :
    gradient U f (Sum.inr e) = f (e.1, e.2.succ) - f (e.1, e.2.castSucc) := rfl


/-- The side weights sum to the side length, with both endpoints present. -/
lemma coordWeight_sum {N : ℕ} (hN : 0 < N) :
    (∑ i : Fin (N + 1), coordWeight N i) = (N : ℝ) := by
  classical
  change (∑ i : Fin (N + 1), (fun k : ℕ =>
    if k = 0 ∨ k = N then (1 / 2 : ℝ) else 1) i.val) = (N : ℝ)
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    if k = 0 ∨ k = N then (1 / 2 : ℝ) else 1) (N + 1)]
  have hfilter : {k ∈ Finset.range (N + 1) | k = 0 ∨ k = N} = {0, N} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hk⟩
      exact hk
    · intro hk
      rcases hk with rfl | rfl
      · exact ⟨Nat.zero_le _, Or.inl rfl⟩
      · exact ⟨Nat.le_refl _, Or.inr rfl⟩
  have hind : (∑ k ∈ Finset.range (N + 1),
      if k = 0 ∨ k = N then (1 : ℝ) else 0) = 2 := by
    rw [Finset.sum_boole, hfilter]
    simp [hN.ne]
  calc
    (∑ k ∈ Finset.range (N + 1), if k = 0 ∨ k = N then (1 / 2 : ℝ) else 1) =
        (∑ _k ∈ Finset.range (N + 1), (1 : ℝ)) -
          (1 / 2 : ℝ) * ∑ k ∈ Finset.range (N + 1),
            if k = 0 ∨ k = N then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      split <;> norm_num
    _ = (N : ℝ) := by
      rw [hind]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one]
      ring


/-- Adjacent averaging, written with ordinary natural-number sums. -/
lemma sum_adjacent_average (g : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (g k + g (k + 1)) / 2) =
      (∑ k ∈ Finset.range (N + 1), g k) - g 0 / 2 - g N / 2 := by
  simp only [add_div]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
  have hfirst := Finset.sum_range_succ g N
  have hsecond := Finset.sum_range_succ' g N
  linarith

/-- Face averaging recovers the exact transverse edge weights. -/
lemma sum_adjacent_average_fin {N : ℕ} (hN : 0 < N) (G : Fin (N + 1) → ℝ) :
    (∑ j : Fin N, (G j.castSucc + G j.succ) / 2) =
      ∑ j : Fin (N + 1), coordWeight N j * G j := by
  classical
  let g : ℕ → ℝ := fun k => if hk : k < N + 1 then G ⟨k, hk⟩ else 0
  have hleft : (∑ j : Fin N, (G j.castSucc + G j.succ) / 2) =
      ∑ k ∈ Finset.range N, (g k + g (k + 1)) / 2 := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hk1 : k + 1 < N + 1 := by omega
    have hk0 : k < N + 1 := by omega
    simp only [hkN, dite_true, g, hk0, hk1]
    rfl
  have hfilter : {k ∈ Finset.range (N + 1) | k = 0 ∨ k = N} = {0, N} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hk⟩; exact hk
    · intro hk
      rcases hk with rfl | rfl
      · exact ⟨Nat.zero_le _, Or.inl rfl⟩
      · exact ⟨Nat.le_refl _, Or.inr rfl⟩
  have hright : (∑ j : Fin (N + 1), coordWeight N j * G j) =
      (∑ k ∈ Finset.range (N + 1), g k) - g 0 / 2 - g N / 2 := by
    rw [Finset.sum_fin_eq_sum_range]
    have hsum : (∑ k ∈ Finset.range (N + 1),
        (if hk : k < N + 1 then coordWeight N ⟨k, hk⟩ * G ⟨k, hk⟩ else 0)) =
        (∑ k ∈ Finset.range (N + 1), g k) -
          (1 / 2 : ℝ) * ∑ k ∈ Finset.range (N + 1),
            if k = 0 ∨ k = N then g k else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hkN : k < N + 1 := Finset.mem_range.mp hk
      simp only [hkN, dite_true, g]
      by_cases he : k = 0 ∨ k = N <;> simp [coordWeight, he] ; ring_nf
    rw [hsum]
    have hend : (∑ k ∈ Finset.range (N + 1),
        if k = 0 ∨ k = N then g k else 0) = g 0 + g N := by
      rw [← Finset.sum_filter, hfilter, Finset.sum_pair hN.ne]
    rw [hend]
    ring
  rw [hleft, sum_adjacent_average, hright]

lemma hWeight_sum : (∑ e : HEdge U, coordWeight U.n e.2) = area U := by
  rw [Fintype.sum_prod_type]
  simp_rw [coordWeight_sum U.hn]
  simp [area, Finset.sum_const, nsmul_eq_mul]

lemma vWeight_sum : (∑ e : VEdge U, coordWeight U.m e.1) = area U := by
  rw [Fintype.sum_prod_type]
  calc
    (∑ i : Fin (U.m + 1), ∑ _j : Fin U.n, coordWeight U.m i) =
        ∑ i : Fin (U.m + 1), (U.n : ℝ) * coordWeight U.m i := by
      apply Finset.sum_congr rfl
      intro i _
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = (U.n : ℝ) * ∑ i : Fin (U.m + 1), coordWeight U.m i := by
      rw [Finset.mul_sum]
    _ = area U := by rw [coordWeight_sum U.hm]; simp [area, mul_comm]

/-- The boundary predicate from `(celmin)`. -/
def onBoundary (x : Vertex U) : Prop :=
  x.1.val = 0 ∨ x.1.val = U.m ∨ x.2.val = 0 ∨ x.2.val = U.n

/-- Vertex functions vanishing on the geometric boundary, as a submodule. -/
def dirichlet : Submodule ℝ (Vertex U → ℝ) where
  carrier := {f | ∀ x, onBoundary U x → f x = 0}
  add_mem' {f g} hf hg x hx := by simp [hf x hx, hg x hx]
  zero_mem' := by simp
  smul_mem' c {f} hf x hx := by simp [hf x hx]

/-- The gradient restricted to zero-boundary potentials. -/
def dirichletGradient : dirichlet U →ₗ[ℝ] EdgeField U :=
  (gradient U).comp (dirichlet U).subtype

/-- `L²_pot(U)`. -/
def pot : Submodule ℝ (EdgeField U) := LinearMap.range (gradient U)

/-- `L²_pot,0(U)`. -/
def potZero : Submodule ℝ (EdgeField U) := LinearMap.range (dirichletGradient U)

/-- `L²_sol,0(U) = L²_pot(U)ᗮ`. -/
def solZero : Submodule ℝ (EdgeField U) := (pot U)ᗮ

/-- `L²_sol(U) = L²_pot,0(U)ᗮ`. -/
def sol : Submodule ℝ (EdgeField U) := (potZero U)ᗮ

lemma potZero_le_pot : potZero U ≤ pot U := by
  rintro F ⟨u, rfl⟩
  exact ⟨u.1, rfl⟩

/-- A constant two-vector as an edge field. -/
def constantField (p : Fin 2 → ℝ) : EdgeField U := fun e => match e with
  | Sum.inl _ => p 0
  | Sum.inr _ => p 1

@[simp] lemma constantField_h (p : Fin 2 → ℝ) (e : HEdge U) :
    constantField U p (Sum.inl e) = p 0 := rfl
@[simp] lemma constantField_v (p : Fin 2 → ℝ) (e : VEdge U) :
    constantField U p (Sum.inr e) = p 1 := rfl

lemma edgeInner_constantField (p q : Fin 2 → ℝ) :
    inner ℝ (constantField U p) (constantField U q) = p 0 * q 0 + p 1 * q 1 := by
  rw [inner_eq_edgeInner]
  simp only [edgeInner, Fintype.sum_sum_type, edgeWeight, constantField_h,
    constantField_v]
  simp_rw [show ∀ e : HEdge U, coordWeight U.n e.2 * p 0 * q 0 =
    coordWeight U.n e.2 * (p 0 * q 0) by intro e; ring]
  simp_rw [show ∀ e : VEdge U, coordWeight U.m e.1 * p 1 * q 1 =
    coordWeight U.m e.1 * (p 1 * q 1) by intro e; ring]
  rw [← Finset.sum_mul, ← Finset.sum_mul, hWeight_sum, vWeight_sum]
  field_simp [area_ne_zero U]

lemma constantField_norm_sq (p : Fin 2 → ℝ) :
    ‖constantField U p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ), edgeInner_constantField]
  simp only [RCLike.re_to_real]
  ring

/-- Componentwise normalized edge means. -/
def edgeMean (F : EdgeField U) : Fin 2 → ℝ
  | 0 => (area U)⁻¹ * ∑ e : HEdge U, coordWeight U.n e.2 * F (Sum.inl e)
  | 1 => (area U)⁻¹ * ∑ e : VEdge U, coordWeight U.m e.1 * F (Sum.inr e)


/-- The horizontal edge average on a plaquette. -/
def faceA (F : EdgeField U) (x : Face U) : ℝ :=
  (F (Sum.inl (x.1, x.2.castSucc)) + F (Sum.inl (x.1, x.2.succ))) / 2

/-- The vertical edge average on a plaquette. -/
def faceB (F : EdgeField U) (x : Face U) : ℝ :=
  (F (Sum.inr (x.1.castSucc, x.2)) + F (Sum.inr (x.1.succ, x.2))) / 2

@[simp] lemma faceA_add (F G : EdgeField U) (x : Face U) :
    faceA U (F + G) x = faceA U F x + faceA U G x := by
  simp only [faceA, edgeField_add_apply]
  ring

@[simp] lemma faceB_add (F G : EdgeField U) (x : Face U) :
    faceB U (F + G) x = faceB U F x + faceB U G x := by
  simp only [faceB, edgeField_add_apply]
  ring

@[simp] lemma faceA_smul (c : ℝ) (F : EdgeField U) (x : Face U) :
    faceA U (c • F) x = c * faceA U F x := by
  simp only [faceA, edgeField_smul_apply]
  ring

@[simp] lemma faceB_smul (c : ℝ) (F : EdgeField U) (x : Face U) :
    faceB U (c • F) x = c * faceB U F x := by
  simp only [faceB, edgeField_smul_apply]
  ring

@[simp] lemma faceA_constant (p : Fin 2 → ℝ) (x : Face U) :
    faceA U (constantField U p) x = p 0 := by simp [faceA]

@[simp] lemma faceB_constant (p : Fin 2 → ℝ) (x : Face U) :
    faceB U (constantField U p) x = p 1 := by simp [faceB]

lemma sum_faceA (F : EdgeField U) :
    (∑ x : Face U, faceA U F x) =
      ∑ e : HEdge U, coordWeight U.n e.2 * F (Sum.inl e) := by
  rw [Fintype.sum_prod_type]
  calc
    (∑ i : Fin U.m, ∑ j : Fin U.n,
        (F (Sum.inl (i, j.castSucc)) + F (Sum.inl (i, j.succ))) / 2) =
        ∑ i : Fin U.m, ∑ j : Fin (U.n + 1),
          coordWeight U.n j * F (Sum.inl (i, j)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact sum_adjacent_average_fin U.hn (fun j => F (Sum.inl (i, j)))
    _ = _ := (Fintype.sum_prod_type (fun e : HEdge U =>
      coordWeight U.n e.2 * F (Sum.inl e))).symm

lemma sum_faceB (F : EdgeField U) :
    (∑ x : Face U, faceB U F x) =
      ∑ e : VEdge U, coordWeight U.m e.1 * F (Sum.inr e) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    (∑ j : Fin U.n, ∑ i : Fin U.m,
        (F (Sum.inr (i.castSucc, j)) + F (Sum.inr (i.succ, j))) / 2) =
        ∑ j : Fin U.n, ∑ i : Fin (U.m + 1),
          coordWeight U.m i * F (Sum.inr (i, j)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact sum_adjacent_average_fin U.hm (fun i => F (Sum.inr (i, j)))
    _ = ∑ i : Fin (U.m + 1), ∑ j : Fin U.n,
        coordWeight U.m i * F (Sum.inr (i, j)) := Finset.sum_comm
    _ = _ := (Fintype.sum_prod_type (fun e : VEdge U =>
      coordWeight U.m e.1 * F (Sum.inr e))).symm

/-- The precise bilinear form `(celk)`, before Riesz representation. -/
def streamForm (h : Face U → ℝ) (F H : EdgeField U) : ℝ :=
  -(2 / area U) * ∑ x : Face U,
    h x * (faceA U F x * faceB U H x - faceB U F x * faceA U H x)

lemma streamForm_skew (h : Face U → ℝ) (F H : EdgeField U) :
    streamForm U h F H = -streamForm U h H F := by
  unfold streamForm
  have hp : ∀ x : Face U,
      h x * (faceA U H x * faceB U F x - faceB U H x * faceA U F x) =
        -(h x * (faceA U F x * faceB U H x - faceB U F x * faceA U H x)) := by
    intro x; ring
  simp_rw [hp]
  rw [Finset.sum_neg_distrib]
  ring

lemma streamForm_add_left (h : Face U → ℝ) (F G H : EdgeField U) :
    streamForm U h (F + G) H = streamForm U h F H + streamForm U h G H := by
  simp only [streamForm, faceA_add, faceB_add]
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma streamForm_add_right (h : Face U → ℝ) (F H K : EdgeField U) :
    streamForm U h F (H + K) = streamForm U h F H + streamForm U h F K := by
  calc
    streamForm U h F (H + K) = -streamForm U h (H + K) F := streamForm_skew U h F _
    _ = -(streamForm U h H F + streamForm U h K F) := by rw [streamForm_add_left]
    _ = (-streamForm U h H F) + (-streamForm U h K F) := by ring
    _ = streamForm U h F H + streamForm U h F K := by
      rw [← streamForm_skew U h F H, ← streamForm_skew U h F K]

lemma streamForm_smul_left (h : Face U → ℝ) (c : ℝ) (F H : EdgeField U) :
    streamForm U h (c • F) H = c * streamForm U h F H := by
  simp only [streamForm, faceA_smul, faceB_smul]
  have hp : ∀ x : Face U, h x *
      (c * faceA U F x * faceB U H x - c * faceB U F x * faceA U H x) =
      c * (h x * (faceA U F x * faceB U H x - faceB U F x * faceA U H x)) := by
    intro x; ring
  simp_rw [hp]
  rw [← Finset.mul_sum]
  ring

lemma streamForm_smul_right (h : Face U → ℝ) (c : ℝ) (F H : EdgeField U) :
    streamForm U h F (c • H) = c * streamForm U h F H := by
  rw [streamForm_skew, streamForm_smul_left, streamForm_skew]
  ring

/-- The face form as a bilinear map, with the field `F` outermost. -/
def streamBilin (h : Face U → ℝ) : EdgeField U →ₗ[ℝ] EdgeField U →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (streamForm U h) (streamForm_add_left U h)
    (streamForm_smul_left U h) (streamForm_add_right U h) (streamForm_smul_right U h)

/-- Riesz dual of the face form in its second argument. -/
def streamDual (h : Face U → ℝ) : EdgeField U →ₗ[ℝ] StrongDual ℝ (EdgeField U) :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp (streamBilin U h).flip

/-- The actual discrete stream operator `K_{h,U}` specified by `(celk)`. -/
def streamOperator (h : Face U → ℝ) : EdgeField U →ₗ[ℝ] EdgeField U := by
  letI := FiniteDimensional.complete ℝ (EdgeField U)
  exact (InnerProductSpace.toDual ℝ (EdgeField U)).symm.toLinearEquiv.toLinearMap.comp
    (streamDual U h)

@[simp] lemma streamBilin_apply (h : Face U → ℝ) (F H : EdgeField U) :
    streamBilin U h F H = streamForm U h F H := rfl

lemma streamOperator_inner_left (h : Face U → ℝ) (F H : EdgeField U) :
    inner ℝ (streamOperator U h F) H = streamForm U h H F := by
  let _ := FiniteDimensional.complete ℝ (EdgeField U)
  change inner ℝ ((InnerProductSpace.toDual ℝ (EdgeField U)).symm
    ((streamBilin U h).flip F).toContinuousLinearMap) H = _
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-- `(celk)` itself, in the paper's argument order. -/
lemma streamOperator_inner (h : Face U → ℝ) (F H : EdgeField U) :
    inner ℝ F (streamOperator U h H) = streamForm U h F H := by
  rw [real_inner_comm, streamOperator_inner_left]

lemma streamOperator_skew (h : Face U → ℝ) (F H : EdgeField U) :
    inner ℝ F (streamOperator U h H) = -inner ℝ H (streamOperator U h F) := by
  rw [streamOperator_inner, streamForm_skew, ← streamOperator_inner]

lemma streamOperator_inner_self (h : Face U → ℝ) (F : EdgeField U) :
    inner ℝ F (streamOperator U h F) = 0 := by
  have hz := streamOperator_skew U h F F
  linarith

lemma streamOperator_adjoint (h : Face U → ℝ) :
    LinearMap.adjoint (streamOperator U h) = -streamOperator U h := by
  apply LinearMap.ext
  intro H
  apply ext_inner_left ℝ
  intro F
  calc
    inner ℝ F ((LinearMap.adjoint (streamOperator U h)) H) =
        inner ℝ (streamOperator U h F) H := LinearMap.adjoint_inner_right _ _ _
    _ = inner ℝ H (streamOperator U h F) := real_inner_comm _ _
    _ = -inner ℝ F (streamOperator U h H) := by
      have hs := streamOperator_skew U h F H
      linarith
    _ = inner ℝ F ((-streamOperator U h) H) := by simp


lemma inner_constantField_right (F : EdgeField U) (q : Fin 2 → ℝ) :
    inner ℝ F (constantField U q) =
      q 0 * ((area U)⁻¹ * ∑ e : HEdge U, coordWeight U.n e.2 * F (Sum.inl e)) +
      q 1 * ((area U)⁻¹ * ∑ e : VEdge U, coordWeight U.m e.1 * F (Sum.inr e)) := by
  rw [inner_eq_edgeInner]
  simp only [edgeInner, Fintype.sum_sum_type, edgeWeight, constantField_h, constantField_v]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  ring

lemma streamForm_constant_right (c : ℝ) (F : EdgeField U) (p : Fin 2 → ℝ) :
    streamForm U (fun _ => c) F (constantField U p) =
      -(2 * c / area U) *
        (p 1 * (∑ e : HEdge U, coordWeight U.n e.2 * F (Sum.inl e)) -
         p 0 * (∑ e : VEdge U, coordWeight U.m e.1 * F (Sum.inr e))) := by
  unfold streamForm
  simp only [faceA_constant, faceB_constant]
  have hp : ∀ x : Face U,
      c * (faceA U F x * p 1 - faceB U F x * p 0) =
        c * p 1 * faceA U F x - c * p 0 * faceB U F x := by
    intro x; ring
  simp_rw [hp]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_faceA, sum_faceB]
  ring

/-- The matrix `C_c = -2c J`, with `J(p₁,p₂)=(p₂,-p₁)`. -/
def gaugeMap (c : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => -2 * c * p 1
  | 1 => 2 * c * p 0

@[simp] lemma gaugeMap_zero (c : ℝ) (p : Fin 2 → ℝ) :
    gaugeMap c p 0 = -2 * c * p 1 := rfl
@[simp] lemma gaugeMap_one (c : ℝ) (p : Fin 2 → ℝ) :
    gaugeMap c p 1 = 2 * c * p 0 := rfl

/-- The exact constant-height identity `K_{c,U}p=C_c p`. -/
theorem streamOperator_const_constant (c : ℝ) (p : Fin 2 → ℝ) :
    streamOperator U (fun _ => c) (constantField U p) =
      constantField U (gaugeMap c p) := by
  apply ext_inner_left ℝ
  intro F
  rw [streamOperator_inner, streamForm_constant_right, inner_constantField_right]
  simp only [gaugeMap_zero, gaugeMap_one]
  ring

def extendVertices (f : Vertex U → ℝ) : ℕ → ℕ → ℝ := fun i j =>
  if hi : i < U.m + 1 then
    if hj : j < U.n + 1 then f (⟨i, hi⟩, ⟨j, hj⟩) else 0
  else 0

lemma extendVertices_dirichlet (u : dirichlet U) {i j : ℕ}
    (hij : i = 0 ∨ i = U.m ∨ j = 0 ∨ j = U.n) :
    extendVertices U u.1 i j = 0 := by
  unfold extendVertices
  split <;> rename_i hi
  · split <;> rename_i hj
    · exact u.2 _ (by simpa only [onBoundary] using hij)
    · rfl
  · rfl

lemma face_gradient_jac (f : Vertex U → ℝ) (u : dirichlet U) (x : Face U) :
    faceA U (gradient U f) x * faceB U (gradient U u.1) x -
      faceB U (gradient U f) x * faceA U (gradient U u.1) x =
      -(1 / 2 : ℝ) * Natural.jac (extendVertices U u.1) (extendVertices U f)
        x.1.val x.2.val := by
  have hi : x.1.val < U.m + 1 := Nat.lt_succ_of_lt x.1.isLt
  have hi1 : x.1.val + 1 < U.m + 1 := Nat.succ_lt_succ x.1.isLt
  have hj : x.2.val < U.n + 1 := Nat.lt_succ_of_lt x.2.isLt
  have hj1 : x.2.val + 1 < U.n + 1 := Nat.succ_lt_succ x.2.isLt
  simp only [faceA, faceB, gradient_h, gradient_v, Natural.jac, Natural.dp, Natural.dm,
    extendVertices, hi, hi1, hj, hj1, dite_true]
  have xi0 : x.1.castSucc = ⟨x.1.val, hi⟩ := rfl
  have xi1 : x.1.succ = ⟨1 + x.1.val, by omega⟩ := by apply Fin.ext; simp [Nat.add_comm]
  have xj0 : x.2.castSucc = ⟨x.2.val, hj⟩ := rfl
  have xj1 : x.2.succ = ⟨1 + x.2.val, by omega⟩ := by apply Fin.ext; simp [Nat.add_comm]
  simp only [xi0, xi1, xj0, xj1]
  ring

lemma sum_face_jac_extend (f g : Vertex U → ℝ) :
    (∑ x : Face U, Natural.jac (extendVertices U f) (extendVertices U g)
      x.1.val x.2.val) =
      Natural.rectSum U.m U.n (Natural.jac (extendVertices U f) (extendVertices U g)) := by
  rw [Fintype.sum_prod_type]
  unfold Natural.rectSum
  simp_rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  have hiN : i < U.m := Finset.mem_range.mp hi
  simp only [hiN, dite_true]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j < U.n := Finset.mem_range.mp hj
  simp only [hjN, dite_true]

lemma streamForm_const_gradient (c : ℝ) (f : Vertex U → ℝ) (u : dirichlet U) :
    streamForm U (fun _ => c) (gradient U f) (gradient U u.1) = 0 := by
  have hjac : (∑ x : Face U,
      Natural.jac (extendVertices U u.1) (extendVertices U f) x.1.val x.2.val) = 0 := by
    rw [sum_face_jac_extend]
    apply Natural.rectSum_jac_zero
    intro i j hij
    exact extendVertices_dirichlet U u hij
  have hsum : (∑ x : Face U,
      (fun _ : Face U => c) x *
        (faceA U (gradient U f) x * faceB U (gradient U u.1) x -
         faceB U (gradient U f) x * faceA U (gradient U u.1) x)) = 0 := by
    calc
      _ = ∑ x : Face U, -(c / 2) *
          Natural.jac (extendVertices U u.1) (extendVertices U f) x.1.val x.2.val := by
        apply Finset.sum_congr rfl
        intro x _
        rw [face_gradient_jac]
        ring
      _ = 0 := by rw [← Finset.mul_sum, hjac]; ring
  unfold streamForm
  rw [hsum]
  ring

/-- Constant stream maps a zero-boundary gradient into `L²_sol,0`. -/
theorem streamOperator_const_dirichletGradient_solZero (c : ℝ) (u : dirichlet U) :
    streamOperator U (fun _ => c) (dirichletGradient U u) ∈ solZero U := by
  rw [solZero, Submodule.mem_orthogonal']
  intro F hF
  obtain ⟨f, rfl⟩ := hF
  rw [streamOperator_inner_left]
  exact streamForm_const_gradient U c f u

/-- Exact geometric hypothesis for the abstract `U.map C ≤ S` gauge argument. -/
theorem streamOperator_const_map_potZero (c : ℝ) :
    (potZero U).map (streamOperator U (fun _ => c)) ≤ solZero U := by
  rintro _ ⟨F, hF, rfl⟩
  obtain ⟨u, rfl⟩ := hF
  exact streamOperator_const_dirichletGradient_solZero U c u


lemma abs_mul_le_scaled {a b t : ℝ} (ht : 0 < t) :
    |a * b| ≤ (t * a^2 + t⁻¹ * b^2) / 2 := by
  rw [abs_mul]
  have hraw : 2 * t * |a| * |b| ≤ t^2 * a^2 + b^2 := by
    nlinarith [sq_nonneg (t * |a| - |b|), sq_abs a, sq_abs b]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply le_of_mul_le_mul_right _ ht
  calc
    |a| * |b| * 2 * t = 2 * t * |a| * |b| := by ring
    _ ≤ t^2 * a^2 + b^2 := hraw
    _ = (t * a^2 + t⁻¹ * b^2) * t := by field_simp

def horizontalEnergy (F : EdgeField U) : ℝ :=
  ∑ e : HEdge U, coordWeight U.n e.2 * F (Sum.inl e) * F (Sum.inl e)

def verticalEnergy (F : EdgeField U) : ℝ :=
  ∑ e : VEdge U, coordWeight U.m e.1 * F (Sum.inr e) * F (Sum.inr e)

def unnormalizedEnergy (F : EdgeField U) : ℝ :=
  ∑ e : Edge U, edgeWeight U e * F e * F e

lemma unnormalizedEnergy_eq (F : EdgeField U) :
    unnormalizedEnergy U F = horizontalEnergy U F + verticalEnergy U F := by
  simp only [unnormalizedEnergy, horizontalEnergy, verticalEnergy,
    Fintype.sum_sum_type, edgeWeight]

lemma horizontalEnergy_nonneg (F : EdgeField U) : 0 ≤ horizontalEnergy U F := by
  apply Finset.sum_nonneg
  intro e _
  have hw := (coordWeight_pos e.2).le
  nlinarith [sq_nonneg (F (Sum.inl e))]

lemma verticalEnergy_nonneg (F : EdgeField U) : 0 ≤ verticalEnergy U F := by
  apply Finset.sum_nonneg
  intro e _
  have hw := (coordWeight_pos e.1).le
  nlinarith [sq_nonneg (F (Sum.inr e))]

lemma norm_sq_eq_unnormalizedEnergy (F : EdgeField U) :
    ‖F‖^2 = (area U)⁻¹ * unnormalizedEnergy U F := norm_sq_eq_sum U F

lemma sum_faceA_sq_le (F : EdgeField U) :
    (∑ x : Face U, (faceA U F x)^2) ≤ horizontalEnergy U F := by
  calc
    (∑ x : Face U, (faceA U F x)^2) ≤
        ∑ x : Face U,
          (F (Sum.inl (x.1, x.2.castSucc))^2 + F (Sum.inl (x.1, x.2.succ))^2) / 2 := by
      apply Finset.sum_le_sum
      intro x _
      dsimp [faceA]
      nlinarith [sq_nonneg (F (Sum.inl (x.1, x.2.castSucc)) -
        F (Sum.inl (x.1, x.2.succ)))]
    _ = horizontalEnergy U F := by
      rw [Fintype.sum_prod_type]
      unfold horizontalEnergy
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      simpa only [Prod.fst, Prod.snd, ← pow_two, mul_assoc] using
        (sum_adjacent_average_fin U.hn (fun j => F (Sum.inl (i, j))^2))

lemma sum_faceB_sq_le (F : EdgeField U) :
    (∑ x : Face U, (faceB U F x)^2) ≤ verticalEnergy U F := by
  calc
    (∑ x : Face U, (faceB U F x)^2) ≤
        ∑ x : Face U,
          (F (Sum.inr (x.1.castSucc, x.2))^2 + F (Sum.inr (x.1.succ, x.2))^2) / 2 := by
      apply Finset.sum_le_sum
      intro x _
      dsimp [faceB]
      nlinarith [sq_nonneg (F (Sum.inr (x.1.castSucc, x.2)) -
        F (Sum.inr (x.1.succ, x.2)))]
    _ = verticalEnergy U F := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      unfold verticalEnergy
      rw [Fintype.sum_prod_type]
      conv_rhs => rw [← Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simpa only [Prod.fst, Prod.snd, ← pow_two, mul_assoc] using
        (sum_adjacent_average_fin U.hm (fun i => F (Sum.inr (i, j))^2))

lemma sum_abs_faceDet_le_scaled (F H : EdgeField U) {t : ℝ} (ht : 0 < t) :
    (∑ x : Face U, |faceA U F x * faceB U H x - faceB U F x * faceA U H x|) ≤
      (t / 2) * (horizontalEnergy U F + verticalEnergy U F) +
      (t⁻¹ / 2) * (horizontalEnergy U H + verticalEnergy U H) := by
  calc
    (∑ x : Face U, |faceA U F x * faceB U H x - faceB U F x * faceA U H x|) ≤
        ∑ x : Face U, ((t / 2) * ((faceA U F x)^2 + (faceB U F x)^2) +
          (t⁻¹ / 2) * ((faceA U H x)^2 + (faceB U H x)^2)) := by
      apply Finset.sum_le_sum
      intro x _
      calc
        |faceA U F x * faceB U H x - faceB U F x * faceA U H x| ≤
            |faceA U F x * faceB U H x| + |faceB U F x * faceA U H x| := abs_sub _ _
        _ ≤ (t * (faceA U F x)^2 + t⁻¹ * (faceB U H x)^2) / 2 +
            (t * (faceB U F x)^2 + t⁻¹ * (faceA U H x)^2) / 2 :=
          add_le_add (abs_mul_le_scaled ht) (abs_mul_le_scaled ht)
        _ = (t / 2) * ((faceA U F x)^2 + (faceB U F x)^2) +
            (t⁻¹ / 2) * ((faceA U H x)^2 + (faceB U H x)^2) := by ring
    _ = (t / 2) * ((∑ x : Face U, (faceA U F x)^2) +
          (∑ x : Face U, (faceB U F x)^2)) +
        (t⁻¹ / 2) * ((∑ x : Face U, (faceA U H x)^2) +
          (∑ x : Face U, (faceB U H x)^2)) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by
      have hAF := sum_faceA_sq_le U F
      have hBF := sum_faceB_sq_le U F
      have hAH := sum_faceA_sq_le U H
      have hBH := sum_faceB_sq_le U H
      have ht0 : 0 ≤ t / 2 := by positivity
      have hti0 : 0 ≤ t⁻¹ / 2 := by positivity
      nlinarith


lemma delta_nonneg_of_bound {h : Face U → ℝ} {δ : ℝ}
    (hδ : ∀ x, |h x| ≤ δ) : 0 ≤ δ := by
  let x0 : Face U := (⟨0, U.hm⟩, ⟨0, U.hn⟩)
  exact (abs_nonneg (h x0)).trans (hδ x0)

lemma abs_streamForm_le_scaled (h : Face U → ℝ) (F H : EdgeField U)
    {δ t : ℝ} (ht : 0 < t) (hδ : ∀ x, |h x| ≤ δ) :
    |streamForm U h F H| ≤ δ * (t * ‖F‖^2 + t⁻¹ * ‖H‖^2) := by
  have hδ0 := delta_nonneg_of_bound U hδ
  have habs : |(∑ x : Face U, h x *
      (faceA U F x * faceB U H x - faceB U F x * faceA U H x))| ≤
      δ * ((t / 2) * (horizontalEnergy U F + verticalEnergy U F) +
        (t⁻¹ / 2) * (horizontalEnergy U H + verticalEnergy U H)) := by
    calc
      |(∑ x : Face U, h x *
        (faceA U F x * faceB U H x - faceB U F x * faceA U H x))| ≤
          ∑ x : Face U, |h x *
            (faceA U F x * faceB U H x - faceB U F x * faceA U H x)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : Face U, |h x| *
          |faceA U F x * faceB U H x - faceB U F x * faceA U H x| := by
        apply Finset.sum_congr rfl
        intro x _
        rw [abs_mul]
      _ ≤ ∑ x : Face U, δ *
          |faceA U F x * faceB U H x - faceB U F x * faceA U H x| := by
        apply Finset.sum_le_sum
        intro x _
        exact mul_le_mul_of_nonneg_right (hδ x) (abs_nonneg _)
      _ = δ * ∑ x : Face U,
          |faceA U F x * faceB U H x - faceB U F x * faceA U H x| := by
        rw [Finset.mul_sum]
      _ ≤ δ * ((t / 2) * (horizontalEnergy U F + verticalEnergy U F) +
          (t⁻¹ / 2) * (horizontalEnergy U H + verticalEnergy U H)) :=
        mul_le_mul_of_nonneg_left (sum_abs_faceDet_le_scaled U F H ht) hδ0
  calc
    |streamForm U h F H| = (2 / area U) * |(∑ x : Face U, h x *
      (faceA U F x * faceB U H x - faceB U F x * faceA U H x))| := by
      rw [streamForm, abs_mul, abs_neg,
        abs_of_pos (div_pos (by norm_num) (area_pos U))]
    _ ≤ (2 / area U) * (δ * ((t / 2) *
        (horizontalEnergy U F + verticalEnergy U F) +
        (t⁻¹ / 2) * (horizontalEnergy U H + verticalEnergy U H))) :=
      mul_le_mul_of_nonneg_left habs
        (div_nonneg (by norm_num) (area_pos U).le)
    _ = δ * (t * ‖F‖^2 + t⁻¹ * ‖H‖^2) := by
      simp only [norm_sq_eq_unnormalizedEnergy, unnormalizedEnergy_eq]
      ring

lemma abs_streamForm_le_two (h : Face U → ℝ) (F H : EdgeField U)
    {δ : ℝ} (hδ : ∀ x, |h x| ≤ δ) :
    |streamForm U h F H| ≤ 2 * δ * ‖F‖ * ‖H‖ := by
  by_cases hF : F = 0
  · subst F
    simp [streamForm, faceA, faceB]
  by_cases hH : H = 0
  · subst H
    simp [streamForm, faceA, faceB]
  have hnF : ‖F‖ ≠ 0 := norm_ne_zero_iff.mpr hF
  have hnH : ‖H‖ ≠ 0 := norm_ne_zero_iff.mpr hH
  have hnFp : 0 < ‖F‖ := norm_pos_iff.mpr hF
  have hnHp : 0 < ‖H‖ := norm_pos_iff.mpr hH
  have ht : 0 < ‖H‖ / ‖F‖ := div_pos hnHp hnFp
  calc
    |streamForm U h F H| ≤ δ * ((‖H‖ / ‖F‖) * ‖F‖^2 +
        (‖H‖ / ‖F‖)⁻¹ * ‖H‖^2) :=
      abs_streamForm_le_scaled U h F H ht hδ
    _ = 2 * δ * ‖F‖ * ‖H‖ := by field_simp; ring

lemma streamOperator_norm_apply_le (h : Face U → ℝ) (H : EdgeField U)
    {δ : ℝ} (hδ : ∀ x, |h x| ≤ δ) :
    ‖streamOperator U h H‖ ≤ 2 * δ * ‖H‖ := by
  have hδ0 := delta_nonneg_of_bound U hδ
  have henergy : ‖streamOperator U h H‖^2 =
      streamForm U h (streamOperator U h H) H := by
    rw [← streamOperator_inner_left]
    exact (real_inner_self_eq_norm_sq (streamOperator U h H)).symm
  by_cases hz : ‖streamOperator U h H‖ = 0
  · rw [hz]
    positivity
  have hzpos : 0 < ‖streamOperator U h H‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  apply le_of_mul_le_mul_left _ hzpos
  calc
    ‖streamOperator U h H‖ * ‖streamOperator U h H‖ =
        ‖streamOperator U h H‖^2 := by ring
    _ = streamForm U h (streamOperator U h H) H := henergy
    _ ≤ |streamForm U h (streamOperator U h H) H| := le_abs_self _
    _ ≤ 2 * δ * ‖streamOperator U h H‖ * ‖H‖ :=
      abs_streamForm_le_two U h _ _ hδ
    _ = ‖streamOperator U h H‖ * (2 * δ * ‖H‖) := by ring

lemma streamOperator_opNorm_le (h : Face U → ℝ)
    {δ : ℝ} (hδ : ∀ x, |h x| ≤ δ) :
    ‖(streamOperator U h).toContinuousLinearMap‖ ≤ 2 * δ := by
  have hδ0 := delta_nonneg_of_bound U hδ
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hδ0)
  intro H
  exact streamOperator_norm_apply_le U h H hδ

/-- Vertex mean with the exact corner and side weights. -/
def vertexMean (f : Vertex U → ℝ) : ℝ := vertexInner U f (fun _ => 1)


lemma sum_fin_gradient {N : ℕ} (g : Fin (N + 1) → ℝ) :
    (∑ i : Fin N, (g i.succ - g i.castSucc)) = g (Fin.last N) - g 0 := by
  classical
  let gn : ℕ → ℝ := fun k => if hk : k < N + 1 then g ⟨k, hk⟩ else 0
  have hleft : (∑ i : Fin N, (g i.succ - g i.castSucc)) =
      ∑ k ∈ Finset.range N, (gn (k + 1) - gn k) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hk0 : k < N + 1 := by omega
    have hk1 : k + 1 < N + 1 := by omega
    simp only [hkN, dite_true, gn, hk0, hk1]
    rfl
  rw [hleft, Finset.sum_range_sub]
  have hgN : gn N = g (Fin.last N) := by simp [gn, Fin.last]
  have hg0 : gn 0 = g 0 := by simp [gn]
  rw [hgN, hg0]

@[simp] lemma dirichletGradient_apply (u : dirichlet U) :
    dirichletGradient U u = gradient U u.1 := rfl

lemma horizontal_sum_dirichletGradient (u : dirichlet U) :
    (∑ e : HEdge U, coordWeight U.n e.2 * dirichletGradient U u (Sum.inl e)) = 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have hzero : u.1 (Fin.last U.m, j) = 0 := u.2 _ (by simp [onBoundary])
  have hzero0 : u.1 (0, j) = 0 := u.2 _ (by simp [onBoundary])
  simp only [dirichletGradient_apply, gradient_h]
  rw [← Finset.mul_sum, sum_fin_gradient (N := U.m) (fun i => u.1 (i, j)), hzero, hzero0]
  ring

lemma vertical_sum_dirichletGradient (u : dirichlet U) :
    (∑ e : VEdge U, coordWeight U.m e.1 * dirichletGradient U u (Sum.inr e)) = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  have hzero : u.1 (i, Fin.last U.n) = 0 := u.2 _ (by simp [onBoundary])
  have hzero0 : u.1 (i, 0) = 0 := u.2 _ (by simp [onBoundary])
  simp only [dirichletGradient_apply, gradient_v]
  rw [← Finset.mul_sum, sum_fin_gradient (N := U.n) (fun j => u.1 (i, j)), hzero, hzero0]
  ring

lemma edgeMean_dirichletGradient (u : dirichlet U) (i : Fin 2) :
    edgeMean U (dirichletGradient U u) i = 0 := by
  fin_cases i
  · change (area U)⁻¹ * (∑ e : HEdge U,
      coordWeight U.n e.2 * dirichletGradient U u (Sum.inl e)) = 0
    rw [horizontal_sum_dirichletGradient]
    ring
  · change (area U)⁻¹ * (∑ e : VEdge U,
      coordWeight U.m e.1 * dirichletGradient U u (Sum.inr e)) = 0
    rw [vertical_sum_dirichletGradient]
    ring

/-- The affine coordinate function in a two-vector direction. -/
def coordinate (i : Fin 2) (x : Vertex U) : ℝ :=
  if i = 0 then (x.1.val : ℝ) else (x.2.val : ℝ)

/-- The two-vector with a single unit coordinate. -/
def unitVector (i : Fin 2) : Fin 2 → ℝ := fun j => if j = i then 1 else 0

lemma gradient_coordinate (i : Fin 2) :
    gradient U (coordinate U i) = constantField U (unitVector i) := by
  fin_cases i <;> funext e <;> cases e <;>
    simp [coordinate, unitVector, constantField, gradient_h, gradient_v]

lemma inner_gradient_coordinate (F : EdgeField U) (i : Fin 2) :
    inner ℝ (gradient U (coordinate U i)) F = edgeMean U F i := by
  rw [gradient_coordinate, real_inner_comm, inner_constantField_right]
  fin_cases i <;> simp [unitVector, edgeMean]

lemma edgeMean_solZero (F : EdgeField U) (hF : F ∈ solZero U) (i : Fin 2) :
    edgeMean U F i = 0 := by
  rw [← inner_gradient_coordinate, real_inner_comm]
  exact (Submodule.mem_orthogonal' (K := pot U) (v := F)).mp hF
    (gradient U (coordinate U i)) ⟨coordinate U i, rfl⟩

lemma total_vertexWeight : (∑ x : Vertex U, vertexWeight U x) = area U := by
  rw [Fintype.sum_prod_type]
  calc
    (∑ i : Fin (U.m + 1), ∑ j : Fin (U.n + 1), coordWeight U.m i * coordWeight U.n j) =
        ∑ i : Fin (U.m + 1), coordWeight U.m i * (U.n : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, coordWeight_sum U.hn]
    _ = area U := by
      rw [← Finset.sum_mul, coordWeight_sum U.hm]
      simp [area]

lemma vertexMean_const (c : ℝ) : vertexMean U (fun _ => c) = c := by
  unfold vertexMean vertexInner
  simp_rw [mul_one]
  rw [← Finset.sum_mul, total_vertexWeight]
  field_simp [area_ne_zero U]
end
end Rect
end SquareIce.CellGrid
