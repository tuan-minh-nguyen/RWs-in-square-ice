/-
Exact balanced and unbalanced enumeration on native rectangular N × 2 tori.

The horizontal-arrow convention is the root convention, transported through a
rectangular version of SixVertexBridge. No size-uniform slice family, raw
rectangular limit, E1 input, small-mass response, QIP, or main theorem is
constructed here.
-/
import SquareIce.TorusLimit.NativeBalancedSliceSharpTwo
import SquareIce.SixVertexRowTrace
import Mathlib.LinearAlgebra.Matrix.Symmetric

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeBalancedTwoRowExact

open InfiniteVolume EnvironmentCompact OrderedBalancedSliceEstimate
open SquareIce.Environment.Torus.SixVertexBridge
open SquareIce.Environment.Torus.SixVertexRowTrace

noncomputable section

/-- Positive-size rectangular arrow configurations as a root configuration. -/
def rectOfArrowConfig {n m : ℕ} (ω : ArrowConfig (n + 1) (m + 1)) :
    RectConfiguration (n + 1) (m + 1) where
  arrow x i := Arrow.equivBool.symm (if i = 0 then ω.horiz x else ω.vert x)

/-- Root rectangular configurations as Boolean arrow configurations. -/
def rectToArrowConfig {n m : ℕ} (ω : RectConfiguration (n + 1) (m + 1)) :
    ArrowConfig (n + 1) (m + 1) where
  horiz v := Arrow.equivBool (ω.arrow v 0)
  vert v := Arrow.equivBool (ω.arrow v 1)

/-- Exact configuration equivalence on every positive rectangular torus. -/
def rectConfigurationArrowEquiv (n m : ℕ) :
    RectConfiguration (n + 1) (m + 1) ≃ ArrowConfig (n + 1) (m + 1) where
  toFun := rectToArrowConfig
  invFun := rectOfArrowConfig
  left_inv ω := by
    apply RectConfiguration.ext
    funext x i
    fin_cases i <;> simp [rectToArrowConfig, rectOfArrowConfig]
  right_inv ω := by
    apply ArrowConfig.ext <;> funext v <;>
      simp [rectToArrowConfig, rectOfArrowConfig]

@[simp] lemma rect_sub_step_zero {n m : ℕ}
    (v : Fin (n + 1) × Fin (m + 1)) :
    (show RectVertex (n + 1) (m + 1) from v) - rectStep (n + 1) (m + 1) 0 =
      (show RectVertex (n + 1) (m + 1) from (prv v.1, v.2)) := by
  apply Prod.ext
  · change v.1 - 1 = (finRotate (n + 1)).symm v.1
    rw [finRotate_symm_apply]
  · change v.2 - 0 = v.2
    exact sub_zero _

@[simp] lemma rect_sub_step_one {n m : ℕ}
    (v : Fin (n + 1) × Fin (m + 1)) :
    (show RectVertex (n + 1) (m + 1) from v) - rectStep (n + 1) (m + 1) 1 =
      (show RectVertex (n + 1) (m + 1) from (v.1, prv v.2)) := by
  apply Prod.ext
  · change v.1 - 0 = v.1
    exact sub_zero _
  · change v.2 - 1 = (finRotate (m + 1)).symm v.2
    rw [finRotate_symm_apply]

@[simp] lemma rect_toArrow_right {n m : ℕ}
    (ω : RectConfiguration (n + 1) (m + 1)) (v : Fin (n + 1) × Fin (m + 1)) :
    (rectToArrowConfig ω).right v = Arrow.equivBool (ω.arrow v 0) := rfl

@[simp] lemma rect_toArrow_above {n m : ℕ}
    (ω : RectConfiguration (n + 1) (m + 1)) (v : Fin (n + 1) × Fin (m + 1)) :
    (rectToArrowConfig ω).above v = Arrow.equivBool (ω.arrow v 1) := rfl

@[simp] lemma rect_toArrow_left {n m : ℕ}
    (ω : RectConfiguration (n + 1) (m + 1)) (v : Fin (n + 1) × Fin (m + 1)) :
    (rectToArrowConfig ω).left v = Arrow.equivBool
      (ω.arrow ((show RectVertex (n + 1) (m + 1) from v) -
        rectStep (n + 1) (m + 1) 0) 0) := by
  change Arrow.equivBool (ω.arrow (prv v.1, v.2) 0) = _
  rw [rect_sub_step_zero]

@[simp] lemma rect_toArrow_below {n m : ℕ}
    (ω : RectConfiguration (n + 1) (m + 1)) (v : Fin (n + 1) × Fin (m + 1)) :
    (rectToArrowConfig ω).below v = Arrow.equivBool
      (ω.arrow ((show RectVertex (n + 1) (m + 1) from v) -
        rectStep (n + 1) (m + 1) 1) 1) := by
  change Arrow.equivBool (ω.arrow (v.1, prv v.2) 1) = _
  rw [rect_sub_step_one]

/-- The root rectangular ice rule is exactly the Boolean incoming-degree rule. -/
theorem rectIceAt_iff_toArrowConfig {n m : ℕ}
    (ω : RectConfiguration (n + 1) (m + 1)) (v : Fin (n + 1) × Fin (m + 1)) :
    RectIceAt ω v ↔
      inDegree ((rectToArrowConfig ω).left v) ((rectToArrowConfig ω).right v)
        ((rectToArrowConfig ω).below v) ((rectToArrowConfig ω).above v) = 2 := by
  unfold RectIceAt
  rw [Fin.sum_univ_two]
  simp only [rect_toArrow_left, rect_toArrow_right,
    rect_toArrow_below, rect_toArrow_above]
  unfold inDegree
  cases h₀ : ω.arrow v 0 <;>
  cases h₁ : ω.arrow ((show RectVertex (n + 1) (m + 1) from v) -
    rectStep (n + 1) (m + 1) 0) 0 <;>
  cases h₂ : ω.arrow v 1 <;>
  cases h₃ : ω.arrow ((show RectVertex (n + 1) (m + 1) from v) -
    rectStep (n + 1) (m + 1) 1) 1 <;>
  norm_num [Arrow.value, Arrow.equivBool]

/-- Actual positive rectangular ice states as computational Boolean states. -/
def rectIceEnvironmentArrowEquiv (n m : ℕ) :
    RectIceEnvironment (n + 1) (m + 1) ≃
      {ω : ArrowConfig (n + 1) (m + 1) // ω.IceRule} :=
  Equiv.subtypeEquiv (rectConfigurationArrowEquiv n m) (fun ω => by
    constructor
    · intro h v
      exact (rectIceAt_iff_toArrowConfig ω v).1 (h v)
    · intro h v
      exact (rectIceAt_iff_toArrowConfig ω v).2 (h v))

/-- Computational Boolean ice states on an `N × 2` torus. -/
abbrev TwoRowEnvironment (N : ℕ) := {ω : ArrowConfig N 2 // ω.IceRule}

/-- Direct Boolean form of the two-row balanced predicate. -/
def TwoRowBalanced {N : ℕ} (ω : ArrowConfig N 2) : Prop :=
  ∀ a : Fin N, ω.horiz (a, 0) ≠ ω.horiz (a, 1)

instance decidableTwoRowBalanced {N : ℕ} (ω : ArrowConfig N 2) :
    Decidable (TwoRowBalanced ω) := by
  unfold TwoRowBalanced
  infer_instance

/-- Native balancedness on transverse size two is opposition of each pair. -/
theorem rectBalanced_two_iff {n : ℕ} (ω : RectIceEnvironment (n + 1) 2) :
    RectBalanced ω ↔ ∀ a : Fin (n + 1),
      ω.1.arrow (a, 0) 0 ≠ ω.1.arrow (a, 1) 0 := by
  have pair : ∀ x y : Arrow, arrowIntValue x + arrowIntValue y = 0 ↔ x ≠ y := by
    intro x y
    cases x <;> cases y <;> decide
  constructor
  · intro h a
    have ha := h a
    change (∑ b : Fin 2, arrowIntValue (ω.1.arrow (a, b) 0)) = 0 at ha
    rwa [Fin.sum_univ_two, pair] at ha
  · intro h a
    change (∑ b : Fin 2, arrowIntValue (ω.1.arrow (a, b) 0)) = 0
    rw [Fin.sum_univ_two, pair]
    exact h a

/-- Transport of root balancedness to the direct Boolean predicate. -/
theorem twoRowBalanced_iff {n : ℕ}
    (ω : {ω : ArrowConfig (n + 1) 2 // ω.IceRule}) :
    TwoRowBalanced ω.1 ↔
      RectBalanced ((rectIceEnvironmentArrowEquiv n 1).symm ω) := by
  rw [rectBalanced_two_iff]
  constructor <;> intro h a
  · have ha := h a
    change Arrow.equivBool.symm (ω.1.horiz (a, 0)) ≠
      Arrow.equivBool.symm (ω.1.horiz (a, 1))
    exact fun he => ha (Arrow.equivBool.symm.injective he)
  · have ha := h a
    change Arrow.equivBool.symm (ω.1.horiz (a, 0)) ≠
      Arrow.equivBool.symm (ω.1.horiz (a, 1)) at ha
    exact fun he => ha (congrArg Arrow.equivBool.symm he)

lemma bool_eq_not_of_ne {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all

@[simp] lemma prv_zero_two : prv (0 : Fin 2) = 1 := by decide
@[simp] lemma prv_one_two : prv (1 : Fin 2) = 0 := by decide

/-- The two local ice equations after imposing horizontal opposition. -/
def BalancedLocal (hp hc v0 v1 : Bool) : Prop :=
  inDegree hp hc v1 v0 = 2 ∧ inDegree (!hp) (!hc) v0 v1 = 2

instance decidableBalancedLocal (hp hc v0 v1 : Bool) :
    Decidable (BalancedLocal hp hc v0 v1) := by
  unfold BalancedLocal
  infer_instance

/-- The allowed vertical pair at one horizontal-cycle edge. -/
abbrev BalancedVertical (hp hc : Bool) :=
  {p : Bool × Bool // BalancedLocal hp hc p.1 p.2}

instance fintypeBalancedVertical (hp hc : Bool) : Fintype (BalancedVertical hp hc) :=
  Subtype.fintype _

/-- There are two choices across an equal edge and one across a change. -/
theorem card_balancedVertical (hp hc : Bool) :
    Fintype.card (BalancedVertical hp hc) = if hp = hc then 2 else 1 := by
  cases hp <;> cases hc <;> decide

/-- A horizontal Boolean cycle together with its independent local choices. -/
abbrev BalancedData (N : ℕ) :=
  Σ h : Fin N → Bool, (a : Fin N) → BalancedVertical (h (prv a)) (h a)

/-- The arrow configuration reconstructed from balanced data. -/
def configOfBalancedData {N : ℕ} (d : BalancedData N) : ArrowConfig N 2 where
  horiz v := if v.2 = 0 then d.1 v.1 else !(d.1 v.1)
  vert v := if v.2 = 0 then (d.2 v.1).1.1 else (d.2 v.1).1.2

lemma ice_configOfBalancedData {N : ℕ} (d : BalancedData N) :
    (configOfBalancedData d).IceRule := by
  intro v
  rcases v with ⟨a, b⟩
  fin_cases b
  · simpa [configOfBalancedData, ArrowConfig.left, ArrowConfig.right,
      ArrowConfig.below, ArrowConfig.above, BalancedLocal] using (d.2 a).2.1
  · simpa [configOfBalancedData, ArrowConfig.left, ArrowConfig.right,
      ArrowConfig.below, ArrowConfig.above, BalancedLocal] using (d.2 a).2.2

lemma balanced_configOfBalancedData {N : ℕ} (d : BalancedData N) :
    TwoRowBalanced (configOfBalancedData d) := by
  intro a
  change d.1 a ≠ !(d.1 a)
  cases d.1 a <;> decide

/-- The reconstructed balanced state on the computational ice carrier. -/
def ofBalancedData {N : ℕ} (d : BalancedData N) :
    {ω : TwoRowEnvironment N // TwoRowBalanced ω.1} :=
  ⟨⟨configOfBalancedData d, ice_configOfBalancedData d⟩,
    balanced_configOfBalancedData d⟩

/-- Extract balanced data from an actual balanced arrow configuration. -/
def toBalancedData {N : ℕ}
    (ω : {ω : TwoRowEnvironment N // TwoRowBalanced ω.1}) : BalancedData N :=
  ⟨fun a => ω.1.1.horiz (a, 0), fun a =>
    ⟨(ω.1.1.vert (a, 0), ω.1.1.vert (a, 1)), by
      have h0 := ω.1.2 (a, 0)
      have h1 := ω.1.2 (a, 1)
      have hp : ω.1.1.horiz (prv a, 1) = !(ω.1.1.horiz (prv a, 0)) :=
        bool_eq_not_of_ne (ω.2 (prv a))
      have hc : ω.1.1.horiz (a, 1) = !(ω.1.1.horiz (a, 0)) :=
        bool_eq_not_of_ne (ω.2 a)
      simp only [ArrowConfig.left, ArrowConfig.right,
        ArrowConfig.below, ArrowConfig.above, prv_zero_two, prv_one_two] at h0 h1
      rw [hp, hc] at h1
      exact ⟨h0, h1⟩⟩⟩

/-- Exact parametrization of balanced two-row ice states. -/
def balancedDataEquiv (N : ℕ) :
    {ω : TwoRowEnvironment N // TwoRowBalanced ω.1} ≃ BalancedData N where
  toFun := toBalancedData
  invFun := ofBalancedData
  left_inv ω := by
    apply Subtype.ext
    apply Subtype.ext
    apply ArrowConfig.ext
    · funext v
      rcases v with ⟨a, b⟩
      fin_cases b
      · rfl
      · simpa [ofBalancedData, configOfBalancedData, toBalancedData] using
          bool_eq_not_of_ne (Ne.symm (ω.2 a))
    · funext v
      rcases v with ⟨a, b⟩
      fin_cases b <;> rfl
  right_inv d := by
    rcases d with ⟨h, v⟩
    apply Sigma.ext rfl
    apply heq_of_eq
    funext a
    apply Subtype.ext
    apply Prod.ext <;> rfl

/-- Cardinality of the balanced data as a cyclic matrix-weight sum. -/
theorem card_balancedData (N : ℕ) :
    Fintype.card (BalancedData N) = ∑ h : Fin N → Bool,
      ∏ a : Fin N, (if h (prv a) = h a then 2 else 1) := by
  classical
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro h hh
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro a ha
  exact card_balancedVertical _ _

/- Finite sanity checks: the exact formulas recover the existing two-torus. -/
set_option maxRecDepth 10000
theorem kernel_card_twoRowEnvironment_two : Fintype.card (TwoRowEnvironment 2) = 18 := by decide
theorem kernel_card_balancedTwoRowEnvironment_two :
    Fintype.card {ω : TwoRowEnvironment 2 // TwoRowBalanced ω.1} = 10 := by decide
theorem kernel_card_twoRowEnvironment_three : Fintype.card (TwoRowEnvironment 3) = 44 := by decide
theorem kernel_card_balancedTwoRowEnvironment_three :
    Fintype.card {ω : TwoRowEnvironment 3 // TwoRowBalanced ω.1} = 28 := by decide

end

end SquareIce.TorusLimit.NativeBalancedTwoRowExact
