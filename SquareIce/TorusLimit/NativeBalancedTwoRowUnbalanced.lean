/- Exact parametrization of the unbalanced two-row complement and total enumeration. -/
import SquareIce.TorusLimit.NativeBalancedTwoRowMatrix

open scoped BigOperators
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeBalancedTwoRowExact

open SquareIce.Environment.Torus.SixVertexBridge

noncomputable section

/-- One forward opposition propagation across a two-row vertex pair. -/
lemma opposition_local (hp hc hc1 v0 v1 : Bool)
    (h0 : inDegree hp hc v1 v0 = 2)
    (h1 : inDegree (!hp) hc1 v0 v1 = 2) : hc1 = !hc := by
  cases hp <;> cases hc <;> cases hc1 <;> cases v0 <;> cases v1 <;>
    simp [inDegree] at h0 h1 ⊢

lemma opposition_nxt {N : ℕ} (ω : TwoRowEnvironment N) {a : Fin N}
    (ha : ω.1.horiz (a, 1) = !(ω.1.horiz (a, 0))) :
    ω.1.horiz (finRotate N a, 1) = !(ω.1.horiz (finRotate N a, 0)) := by
  have h0 := ω.2 (finRotate N a, 0)
  have h1 := ω.2 (finRotate N a, 1)
  simp only [ArrowConfig.left, ArrowConfig.right, ArrowConfig.below,
    ArrowConfig.above, prv_zero_two, prv_one_two, prv,
    Equiv.symm_apply_apply] at h0 h1
  rw [ha] at h1
  exact opposition_local _ _ _ _ _ h0 h1

lemma opposition_iter {N : ℕ} (ω : TwoRowEnvironment N) {a : Fin N}
    (ha : ω.1.horiz (a, 1) = !(ω.1.horiz (a, 0))) (k : ℕ) :
    ω.1.horiz ((finRotate N)^[k] a, 1) =
      !(ω.1.horiz ((finRotate N)^[k] a, 0)) := by
  induction k with
  | zero => exact ha
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact opposition_nxt ω ih

lemma opposition_all_of_point {N : ℕ} (ω : TwoRowEnvironment N) {a : Fin N}
    (ha : ω.1.horiz (a, 1) = !(ω.1.horiz (a, 0))) (b : Fin N) :
    ω.1.horiz (b, 1) = !(ω.1.horiz (b, 0)) := by
  let _ := a.neZero
  let k : Fin N := b - a
  have hk : finCycle k a = b := by
    change a + (b - a) = b
    abel
  rw [finCycle_eq_finRotate_iterate] at hk
  rw [← hk]
  exact opposition_iter ω ha k.1

/-- A single opposed horizontal pair forces the whole cycle to be balanced. -/
theorem twoRowBalanced_of_exists_ne {N : ℕ} (ω : TwoRowEnvironment N)
    {a : Fin N} (ha : ω.1.horiz (a, 0) ≠ ω.1.horiz (a, 1)) :
    TwoRowBalanced ω.1 := by
  have hall := opposition_all_of_point ω (bool_eq_not_of_ne ha)
  intro b
  rw [hall b]
  cases ω.1.horiz (b, 0) <;> decide

lemma horizontal_eq_of_not_twoRowBalanced {N : ℕ} (ω : TwoRowEnvironment N)
    (hω : ¬ TwoRowBalanced ω.1) (a : Fin N) :
    ω.1.horiz (a, 0) = ω.1.horiz (a, 1) := by
  by_contra ha
  exact hω (twoRowBalanced_of_exists_ne ω ha)

/-- In the equal-horizontal case the local equations force constancy and the
same vertical arrow on the two transverse coordinates. -/
lemma unbalanced_local {hp hq hc v0 v1 : Bool}
    (h0 : inDegree hp hc v1 v0 = 2)
    (h1 : inDegree hq hc v0 v1 = 2) :
    hp = hc ∧ hq = hc ∧ v0 = v1 := by
  cases hp <;> cases hq <;> cases hc <;> cases v0 <;> cases v1 <;>
    simp [inDegree] at h0 h1 ⊢

lemma unbalanced_vertex_data {N : ℕ} (ω : TwoRowEnvironment N)
    (hω : ¬ TwoRowBalanced ω.1) (a : Fin N) :
    ω.1.horiz (prv a, 0) = ω.1.horiz (a, 0) ∧
      ω.1.vert (a, 0) = ω.1.vert (a, 1) := by
  have h0 := ω.2 (a, 0)
  have h1 := ω.2 (a, 1)
  simp only [ArrowConfig.left, ArrowConfig.right, ArrowConfig.below,
    ArrowConfig.above, prv_zero_two, prv_one_two] at h0 h1
  rw [← horizontal_eq_of_not_twoRowBalanced ω hω a] at h1
  have h := unbalanced_local h0 h1
  exact ⟨h.1, h.2.2⟩

lemma constant_nxt {N : ℕ} (ω : TwoRowEnvironment N)
    (hω : ¬ TwoRowBalanced ω.1) (a : Fin N) :
    ω.1.horiz (finRotate N a, 0) = ω.1.horiz (a, 0) := by
  have h := (unbalanced_vertex_data ω hω (finRotate N a)).1
  simpa only [prv, Equiv.symm_apply_apply] using h.symm

lemma constant_iter {N : ℕ} (ω : TwoRowEnvironment N)
    (hω : ¬ TwoRowBalanced ω.1) (a : Fin N) (k : ℕ) :
    ω.1.horiz ((finRotate N)^[k] a, 0) = ω.1.horiz (a, 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', constant_nxt ω hω, ih]

lemma horizontal_constant_of_not_twoRowBalanced {N : ℕ} (ω : TwoRowEnvironment N)
    (hω : ¬ TwoRowBalanced ω.1) (a b : Fin N) :
    ω.1.horiz (a, 0) = ω.1.horiz (b, 0) := by
  let _ := a.neZero
  let k : Fin N := a - b
  have hk : finCycle k b = a := by
    change b + (a - b) = a
    abel
  rw [finCycle_eq_finRotate_iterate] at hk
  rw [← hk, constant_iter ω hω b k.1]

/-- Constant horizontal arrows and one vertical Boolean per longitudinal site. -/
def configOfUnbalancedData {N : ℕ} (p : Bool × (Fin N → Bool)) : ArrowConfig N 2 where
  horiz _ := p.1
  vert v := p.2 v.1

lemma ice_configOfUnbalancedData {N : ℕ} (p : Bool × (Fin N → Bool)) :
    (configOfUnbalancedData p).IceRule := by
  intro v
  have h : inDegree p.1 p.1 (p.2 v.1) (p.2 v.1) = 2 := by
    cases p.1 <;> cases p.2 v.1 <;> decide
  simpa [configOfUnbalancedData, ArrowConfig.left, ArrowConfig.right,
    ArrowConfig.below, ArrowConfig.above] using h

lemma not_balanced_configOfUnbalancedData {N : ℕ} [NeZero N]
    (p : Bool × (Fin N → Bool)) : ¬ TwoRowBalanced (configOfUnbalancedData p) := by
  intro h
  exact h 0 rfl

/-- The explicit unbalanced state represented by its genuine finite data. -/
def ofUnbalancedData {N : ℕ} [NeZero N] (p : Bool × (Fin N → Bool)) :
    {ω : TwoRowEnvironment N // ¬ TwoRowBalanced ω.1} :=
  ⟨⟨configOfUnbalancedData p, ice_configOfUnbalancedData p⟩,
    not_balanced_configOfUnbalancedData p⟩

/-- Extract the constant horizontal bit and longitudinal vertical choices. -/
def toUnbalancedData {N : ℕ} [NeZero N]
    (ω : {ω : TwoRowEnvironment N // ¬ TwoRowBalanced ω.1}) :
    Bool × (Fin N → Bool) :=
  (ω.1.1.horiz (0, 0), fun a => ω.1.1.vert (a, 0))

/-- Exact parametrization of all unbalanced states on a positive cycle. -/
def unbalancedDataEquiv (N : ℕ) [NeZero N] :
    (Bool × (Fin N → Bool)) ≃
      {ω : TwoRowEnvironment N // ¬ TwoRowBalanced ω.1} where
  toFun := ofUnbalancedData
  invFun := toUnbalancedData
  left_inv p := by
    rcases p with ⟨s, v⟩
    rfl
  right_inv ω := by
    apply Subtype.ext
    apply Subtype.ext
    apply ArrowConfig.ext
    · funext x
      rcases x with ⟨a, b⟩
      fin_cases b
      · change ω.1.1.horiz (0, 0) = ω.1.1.horiz (a, 0)
        exact horizontal_constant_of_not_twoRowBalanced ω.1 ω.2 0 a
      · change ω.1.1.horiz (0, 0) = ω.1.1.horiz (a, 1)
        rw [← horizontal_eq_of_not_twoRowBalanced ω.1 ω.2 a]
        exact horizontal_constant_of_not_twoRowBalanced ω.1 ω.2 0 a
    · funext x
      rcases x with ⟨a, b⟩
      fin_cases b
      · rfl
      · change ω.1.1.vert (a, 0) = ω.1.1.vert (a, 1)
        exact (unbalanced_vertex_data ω.1 ω.2 a).2

/-- The unbalanced complement has exactly `2^(N+1)` states at positive size `N`. -/
theorem card_unbalanced_twoRow (n : ℕ) :
    Fintype.card {ω : TwoRowEnvironment (n + 1) // ¬ TwoRowBalanced ω.1} =
      2 ^ (n + 2) := by
  rw [← Fintype.card_congr (unbalancedDataEquiv (n + 1)),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [pow_succ, pow_succ]
  ring

/-- Exact total ice-state count on every positive two-row Boolean torus. -/
theorem card_all_twoRow (n : ℕ) :
    Fintype.card (TwoRowEnvironment (n + 1)) =
      3 ^ (n + 1) + 2 ^ (n + 2) + 1 := by
  have h := Fintype.card_congr
    (Equiv.sumCompl (fun ω : TwoRowEnvironment (n + 1) => TwoRowBalanced ω.1))
  rw [Fintype.card_sum, card_balanced_twoRow, card_unbalanced_twoRow] at h
  omega

end

end SquareIce.TorusLimit.NativeBalancedTwoRowExact
