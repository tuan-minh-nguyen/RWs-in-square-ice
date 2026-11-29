/-
Finite translation-invariant environment generators.

This file formalizes the algebraic part of Nguyen, Section 2.2:
(def.G), (G.adjoint), (def.S), (def.A), (S.A.adjoints),
(S.energy), and the quadratic-form part of (eq:resolvent.energy).
No probability normalization is needed for the algebraic identities.
-/
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Translate
import Mathlib.Algebra.Order.Star.Real

set_option linter.unusedSectionVars false

namespace SquareIce.Environment

noncomputable section

open scoped BigOperators
open Finset

variable {G Ω : Type*} [AddGroup G] [AddAction G Ω] [Fintype Ω]

/-- A marked arrow field on a finite environment space.  `w ω i` is the
orientation at the origin, and the action `z +ᵥ ω` is Nguyen's `τ_z ω`. -/
structure Data (G Ω : Type*) [AddGroup G] [AddAction G Ω] where
  step : Fin 2 → G
  arrow : Ω → Fin 2 → ℝ
  mass : Ω → ℝ

namespace Data

variable (D : Data G Ω)

/-- The paper's ice rule (eq:ice.rule) at the marked point. -/
def IceRule : Prop :=
  ∀ (ω : Ω), ∑ i, (D.arrow ω i - D.arrow ((-D.step i) +ᵥ ω) i) = 0

/-- Invariance of the reference weights under every spatial translation. -/
def MassInvariant : Prop :=
  ∀ (z : G) (ω : Ω), D.mass (z +ᵥ ω) = D.mass ω

/-- Arrows take precisely the two values `+1` and `-1`. -/
def ValidArrows : Prop :=
  ∀ (ω : Ω) (i : Fin 2), D.arrow ω i = 1 ∨ D.arrow ω i = -1

def expectation (f : Ω → ℝ) : ℝ := ∑ ω, D.mass ω * f ω

def pairing (f g : Ω → ℝ) : ℝ := D.expectation (fun ω => f ω * g ω)

def normSq (f : Ω → ℝ) : ℝ := D.pairing f f

/-- A jump along `z`, with environment-dependent rate `c`. -/
def jump (_D : Data G Ω) (c : Ω → ℝ) (z : G) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  c ω * (f (z +ᵥ ω) - f ω)

/-- The reverse jump used in the adjoint of `jump c z`. -/
def reverseJump (_D : Data G Ω) (c : Ω → ℝ) (z : G) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  c ((-z) +ᵥ ω) * f ((-z) +ᵥ ω) - c ω * f ω

def forwardRate (ω : Ω) (i : Fin 2) : ℝ :=
  (1 + D.arrow ω i) / 2

def backwardRate (ω : Ω) (i : Fin 2) : ℝ :=
  (1 - D.arrow ((-D.step i) +ᵥ ω) i) / 2

def adjointForwardRate (ω : Ω) (i : Fin 2) : ℝ :=
  (1 - D.arrow ω i) / 2

def adjointBackwardRate (ω : Ω) (i : Fin 2) : ℝ :=
  (1 + D.arrow ((-D.step i) +ᵥ ω) i) / 2

/-- Nguyen's environment generator (eq:def.G), on a finite state space. -/
def generator (f : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i,
    (D.jump (fun ω => D.forwardRate ω i) (D.step i) f ω +
      D.jump (fun ω => D.backwardRate ω i) (-D.step i) f ω)

/-- The literal Hilbert-space adjoint, before using the ice rule to collect
its diagonal terms. -/
def adjointGenerator (f : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i,
    (D.reverseJump (fun ω => D.forwardRate ω i) (D.step i) f ω +
      D.reverseJump (fun ω => D.backwardRate ω i) (-D.step i) f ω)

/-- Nguyen's compact displayed adjoint (eq:G.adjoint). -/
def paperAdjointGenerator (f : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i,
    (D.jump (fun ω => D.adjointBackwardRate ω i) (-D.step i) f ω +
      D.jump (fun ω => D.adjointForwardRate ω i) (D.step i) f ω)

/-- Half the sum of the generator and its adjoint. -/
def symmetricPart (f : Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * (D.generator f ω + D.adjointGenerator f ω)

/-- Half the difference of the generator and its adjoint. -/
def skewPart (f : Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * (D.generator f ω - D.adjointGenerator f ω)

/-- The explicit symmetric generator in (eq:def.S). -/
def explicitSymmetric (f : Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, (f (D.step i +ᵥ ω) + f ((-D.step i) +ᵥ ω) - 2 * f ω)

/-- One coordinate of the symmetric generator. -/
def axisSymmetric (_D : Data G Ω) (z : G) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * (f (z +ᵥ ω) + f ((-z) +ᵥ ω) - 2 * f ω)

/-- The explicit skew generator in (eq:def.A). -/
def explicitSkew (f : Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * ∑ i,
    (D.arrow ω i * f (D.step i +ᵥ ω) -
      D.arrow ((-D.step i) +ᵥ ω) i * f ((-D.step i) +ᵥ ω))

/-- One translated quadratic variation. -/
def quadratic (z : G) (f : Ω → ℝ) : ℝ :=
  D.expectation (fun ω => (f (z +ᵥ ω) - f ω) ^ 2)

/-- The exact finite-state Dirichlet form in (eq:S.energy). -/
def dirichlet (f : Ω → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i, (D.quadratic (D.step i) f + D.quadratic (-D.step i) f)

lemma pairing_comm (f g : Ω → ℝ) : D.pairing f g = D.pairing g f := by
  unfold pairing expectation
  apply Finset.sum_congr rfl
  intro ω _
  ring

lemma expectation_comp_vadd (hμ : D.MassInvariant) (z : G) (f : Ω → ℝ) :
    D.expectation (fun ω => f (z +ᵥ ω)) = D.expectation f := by
  unfold expectation
  calc
    ∑ ω, D.mass ω * f (z +ᵥ ω) =
        ∑ ω, D.mass (z +ᵥ ω) * f (z +ᵥ ω) := by
          apply Finset.sum_congr rfl
          intro ω _
          rw [hμ]
    _ = ∑ ω, D.mass ω * f ω := by
      simpa only [AddAction.toPerm_apply] using
        (Equiv.sum_comp (AddAction.toPerm z) (fun ω => D.mass ω * f ω))

lemma pairing_sum_right {ι : Type*} [Fintype ι] (f : Ω → ℝ) (g : ι → Ω → ℝ) :
    D.pairing f (fun ω => ∑ i, g i ω) = ∑ i, D.pairing f (g i) := by
  classical
  simp only [pairing, expectation, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma pairing_sum_left {ι : Type*} [Fintype ι] (f : ι → Ω → ℝ) (g : Ω → ℝ) :
    D.pairing (fun ω => ∑ i, f i ω) g = ∑ i, D.pairing (f i) g := by
  classical
  simp only [pairing, expectation, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma pairing_add_right (f g h : Ω → ℝ) :
    D.pairing f (fun ω => g ω + h ω) = D.pairing f g + D.pairing f h := by
  simp only [pairing, expectation, mul_add, Finset.sum_add_distrib]

lemma pairing_add_left (f g h : Ω → ℝ) :
    D.pairing (fun ω => f ω + g ω) h = D.pairing f h + D.pairing g h := by
  unfold pairing expectation
  calc
    ∑ ω, D.mass ω * ((f ω + g ω) * h ω) =
        ∑ ω, (D.mass ω * (f ω * h ω) + D.mass ω * (g ω * h ω)) := by
          apply Finset.sum_congr rfl
          intro ω _
          ring
    _ = _ := Finset.sum_add_distrib

lemma pairing_neg_right (f g : Ω → ℝ) :
    D.pairing f (fun ω => -g ω) = -D.pairing f g := by
  simp only [pairing, expectation, mul_neg, Finset.sum_neg_distrib]

lemma pairing_neg_left (f g : Ω → ℝ) :
    D.pairing (fun ω => -f ω) g = -D.pairing f g := by
  unfold pairing expectation
  calc
    ∑ ω, D.mass ω * ((-f ω) * g ω) = ∑ ω, -(D.mass ω * (f ω * g ω)) := by
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ = _ := by rw [Finset.sum_neg_distrib]

lemma pairing_smul_right (c : ℝ) (f g : Ω → ℝ) :
    D.pairing f (fun ω => c * g ω) = c * D.pairing f g := by
  simp only [pairing, expectation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

lemma pairing_smul_left (c : ℝ) (f g : Ω → ℝ) :
    D.pairing (fun ω => c * f ω) g = c * D.pairing f g := by
  simp only [pairing, expectation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- The detailed finite-sum calculation behind the adjoint formula. -/
lemma pairing_jump (hμ : D.MassInvariant) (c : Ω → ℝ) (z : G) (f g : Ω → ℝ) :
    D.pairing f (D.jump c z g) = D.pairing (D.reverseJump c z f) g := by
  unfold pairing expectation jump reverseJump
  have hshift :
      (∑ ω, D.mass ω * (f ω * (c ω * g (z +ᵥ ω)))) =
        ∑ ω, D.mass ω * ((c ((-z) +ᵥ ω) * f ((-z) +ᵥ ω)) * g ω) := by
    apply Fintype.sum_equiv (AddAction.toPerm z)
    intro ω
    simp only [AddAction.toPerm_apply, neg_vadd_vadd]
    rw [hμ]
    ring
  calc
    (∑ x, D.mass x * (f x * (c x * (g (z +ᵥ x) - g x)))) =
        ∑ x, (D.mass x * (f x * (c x * g (z +ᵥ x))) -
          D.mass x * (f x * (c x * g x))) := by
            apply Finset.sum_congr rfl
            intro ω _
            ring
    _ = (∑ x, D.mass x * (f x * (c x * g (z +ᵥ x)))) -
        ∑ x, D.mass x * (f x * (c x * g x)) := by rw [Finset.sum_sub_distrib]
    _ = (∑ x, D.mass x * ((c ((-z) +ᵥ x) * f ((-z) +ᵥ x)) * g x)) -
          ∑ x, D.mass x * (c x * (f x * g x)) := by
            rw [hshift]
            congr 1
            apply Finset.sum_congr rfl
            intro ω _
            ring
    _ = ∑ x, (D.mass x * ((c ((-z) +ᵥ x) * f ((-z) +ᵥ x)) * g x) -
          D.mass x * (c x * (f x * g x))) := by rw [Finset.sum_sub_distrib]
    _ = ∑ x, D.mass x *
          ((c ((-z) +ᵥ x) * f ((-z) +ᵥ x) - c x * f x) * g x) := by
            apply Finset.sum_congr rfl
            intro ω _
            ring

/-- The exact adjoint relation for the environment generator. -/
theorem generator_adjoint (hμ : D.MassInvariant) (f g : Ω → ℝ) :
    D.pairing f (D.generator g) = D.pairing (D.adjointGenerator f) g := by
  have hforward (i : Fin 2) :
      D.pairing f (D.jump (fun ω => D.forwardRate ω i) (D.step i) g) =
        D.pairing (D.reverseJump (fun ω => D.forwardRate ω i) (D.step i) f) g :=
    D.pairing_jump hμ (fun ω => D.forwardRate ω i) (D.step i) f g
  have hbackward (i : Fin 2) :
      D.pairing f (D.jump (fun ω => D.backwardRate ω i) (-D.step i) g) =
        D.pairing (D.reverseJump (fun ω => D.backwardRate ω i) (-D.step i) f) g :=
    D.pairing_jump hμ (fun ω => D.backwardRate ω i) (-D.step i) f g
  unfold generator adjointGenerator
  rw [D.pairing_sum_right, D.pairing_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.pairing_add_right, D.pairing_add_left, hforward, hbackward]

/-- The compact formula (G.adjoint) uses precisely the ice-rule cancellation
in its diagonal term. -/
theorem adjointGenerator_eq_paper (hice : D.IceRule) (f : Ω → ℝ) :
    D.adjointGenerator f = D.paperAdjointGenerator f := by
  funext ω
  have h := hice ω
  simp only [adjointGenerator, paperAdjointGenerator, reverseJump, jump,
    forwardRate, backwardRate, adjointForwardRate, adjointBackwardRate,
    neg_neg, neg_vadd_vadd, Fin.sum_univ_two] at *
  linear_combination -f ω * h

theorem adjointGenerator_adjoint (hμ : D.MassInvariant) (f g : Ω → ℝ) :
    D.pairing f (D.adjointGenerator g) = D.pairing (D.generator f) g := by
  calc
    D.pairing f (D.adjointGenerator g) = D.pairing (D.adjointGenerator g) f :=
      D.pairing_comm _ _
    _ = D.pairing g (D.generator f) := (D.generator_adjoint hμ g f).symm
    _ = D.pairing (D.generator f) g := D.pairing_comm _ _

lemma paperAdjointGenerator_const (c : ℝ) :
    D.paperAdjointGenerator (fun _ => c) = 0 := by
  funext ω
  simp [paperAdjointGenerator, jump]

lemma adjointGenerator_const (hice : D.IceRule) (c : ℝ) :
    D.adjointGenerator (fun _ => c) = 0 := by
  rw [D.adjointGenerator_eq_paper hice]
  exact D.paperAdjointGenerator_const c

lemma generator_const (c : ℝ) : D.generator (fun _ => c) = 0 := by
  funext ω
  simp [generator, jump]

/-- Invariance of the reference weights for the finite environment process. -/
theorem expectation_generator (hμ : D.MassInvariant) (hice : D.IceRule) (f : Ω → ℝ) :
    D.expectation (D.generator f) = 0 := by
  have h := D.generator_adjoint hμ (fun _ => 1) f
  rw [D.adjointGenerator_const hice] at h
  simpa [pairing, expectation] using h

/-- The symmetric/skew decomposition agrees with the displayed formulas. -/
theorem symmetricPart_eq_explicit (hice : D.IceRule) (f : Ω → ℝ) :
    D.symmetricPart f = D.explicitSymmetric f := by
  unfold symmetricPart
  rw [D.adjointGenerator_eq_paper hice]
  funext ω
  simp only [generator, paperAdjointGenerator, jump, forwardRate,
    backwardRate, adjointForwardRate, adjointBackwardRate, explicitSymmetric,
    Fin.sum_univ_two]
  ring

/-- The skew part has no diagonal term once the ice rule is imposed. -/
theorem skewPart_eq_explicit (hice : D.IceRule) (f : Ω → ℝ) :
    D.skewPart f = D.explicitSkew f := by
  unfold skewPart
  rw [D.adjointGenerator_eq_paper hice]
  funext ω
  have h := hice ω
  simp only [generator, paperAdjointGenerator, jump, forwardRate,
    backwardRate, adjointForwardRate, adjointBackwardRate, explicitSkew,
    Fin.sum_univ_two] at *
  linear_combination (-f ω / 2) * h

lemma explicitSymmetric_eq_sum (f : Ω → ℝ) (ω : Ω) :
    D.explicitSymmetric f ω = ∑ i, D.axisSymmetric (D.step i) f ω := by
  simp only [explicitSymmetric, axisSymmetric, Fin.sum_univ_two]
  ring

/-- `S` is self-adjoint in the weighted reference pairing. -/
theorem symmetricPart_adjoint (hμ : D.MassInvariant) (f g : Ω → ℝ) :
    D.pairing f (D.symmetricPart g) = D.pairing (D.symmetricPart f) g := by
  unfold symmetricPart
  simp only [pairing_smul_right, pairing_smul_left, pairing_add_right,
    pairing_add_left]
  rw [D.generator_adjoint hμ, D.adjointGenerator_adjoint hμ]
  ring

/-- `A` is skew-adjoint in the weighted reference pairing. -/
theorem skewPart_adjoint (hμ : D.MassInvariant) (f g : Ω → ℝ) :
    D.pairing f (D.skewPart g) = -D.pairing (D.skewPart f) g := by
  unfold skewPart
  have hsub (u v : Ω → ℝ) :
      D.pairing f (fun ω => u ω - v ω) = D.pairing f u - D.pairing f v := by
    rw [show (fun ω => u ω - v ω) = (fun ω => u ω + (-v ω)) by funext; ring]
    rw [D.pairing_add_right, D.pairing_neg_right]
    ring
  have hsub' (u v : Ω → ℝ) :
      D.pairing (fun ω => u ω - v ω) g = D.pairing u g - D.pairing v g := by
    rw [show (fun ω => u ω - v ω) = (fun ω => u ω + (-v ω)) by funext; ring]
    rw [D.pairing_add_left, D.pairing_neg_left]
    ring
  simp only [pairing_smul_right, pairing_smul_left]
  rw [hsub, hsub']
  rw [D.generator_adjoint hμ f g, D.adjointGenerator_adjoint hμ f g]
  ring

lemma pairing_skew_self (hμ : D.MassInvariant) (f : Ω → ℝ) :
    D.pairing f (D.skewPart f) = 0 := by
  have h := D.skewPart_adjoint hμ f f
  rw [D.pairing_comm (D.skewPart f) f] at h
  linarith

lemma expectation_shift_mul (hμ : D.MassInvariant) (z : G) (f : Ω → ℝ) :
    D.expectation (fun ω => f ω * f (z +ᵥ ω)) =
      D.expectation (fun ω => f ((-z) +ᵥ ω) * f ω) := by
  have h := D.expectation_comp_vadd hμ z (fun ω => f ((-z) +ᵥ ω) * f ω)
  simpa only [neg_vadd_vadd] using h

lemma expectation_shift_mul' (hμ : D.MassInvariant) (z : G) (f : Ω → ℝ) :
    D.expectation (fun ω => f ω * f (z +ᵥ ω)) =
      D.expectation (fun ω => f ω * f ((-z) +ᵥ ω)) := by
  simpa only [mul_comm] using D.expectation_shift_mul hμ z f

lemma expectation_shift_sq (hμ : D.MassInvariant) (z : G) (f : Ω → ℝ) :
    D.expectation (fun ω => f (z +ᵥ ω) ^ 2) = D.expectation (fun ω => f ω ^ 2) :=
  D.expectation_comp_vadd hμ z (fun ω => f ω ^ 2)

lemma pairing_axisSymmetric (z : G) (f : Ω → ℝ) :
    D.pairing f (D.axisSymmetric z f) =
      (1 / 2 : ℝ) *
        (D.expectation (fun ω => f ω * f (z +ᵥ ω)) +
          D.expectation (fun ω => f ω * f ((-z) +ᵥ ω)) -
          2 * D.expectation (fun ω => f ω * f ω)) := by
  unfold axisSymmetric pairing expectation
  calc
    (∑ x, D.mass x * (f x *
        (1 / 2 * (f (z +ᵥ x) + f (-z +ᵥ x) - 2 * f x)))) =
        ∑ x, (1 / 2 : ℝ) *
          (D.mass x * (f x * f (z +ᵥ x)) +
            D.mass x * (f x * f (-z +ᵥ x)) -
            2 * (D.mass x * (f x * f x))) := by
              apply Finset.sum_congr rfl
              intro ω _
              ring
    _ = (1 / 2 : ℝ) * ∑ x,
          (D.mass x * (f x * f (z +ᵥ x)) +
            D.mass x * (f x * f (-z +ᵥ x)) -
            2 * (D.mass x * (f x * f x))) := by rw [Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

lemma quadratic_expand (z : G) (f : Ω → ℝ) :
    D.quadratic z f =
      D.expectation (fun ω => f (z +ᵥ ω) ^ 2) +
        D.expectation (fun ω => f ω ^ 2) -
        2 * D.expectation (fun ω => f ω * f (z +ᵥ ω)) := by
  unfold quadratic expectation
  calc
    (∑ x, D.mass x * (f (z +ᵥ x) - f x) ^ 2) =
        ∑ x, (D.mass x * f (z +ᵥ x) ^ 2 + D.mass x * f x ^ 2 -
          2 * (D.mass x * (f x * f (z +ᵥ x)))) := by
            apply Finset.sum_congr rfl
            intro ω _
            ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

/-- Energy of one symmetric coordinate. -/
lemma axisSymmetric_energy (hμ : D.MassInvariant) (z : G) (f : Ω → ℝ) :
    -D.pairing f (D.axisSymmetric z f) =
      (1 / 4 : ℝ) * (D.quadratic z f + D.quadratic (-z) f) := by
  have hplusSq := D.expectation_shift_sq hμ z f
  have hminusSq := D.expectation_shift_sq hμ (-z) f
  rw [D.pairing_axisSymmetric, D.quadratic_expand, D.quadratic_expand]
  simp only [pow_two] at *
  linear_combination (-1 / 4 : ℝ) * hplusSq + (-1 / 4 : ℝ) * hminusSq

/-- The finite-state version of (eq:S.energy). -/
theorem dirichlet_eq_neg_pairing_symmetric (hμ : D.MassInvariant)
    (hice : D.IceRule) (f : Ω → ℝ) :
    D.dirichlet f = -D.pairing f (D.symmetricPart f) := by
  rw [D.symmetricPart_eq_explicit hice]
  have hsum : D.explicitSymmetric f =
      (fun ω => ∑ i, D.axisSymmetric (D.step i) f ω) := by
    funext ω
    exact D.explicitSymmetric_eq_sum f ω
  rw [hsum, D.pairing_sum_right]
  unfold dirichlet
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (D.axisSymmetric_energy hμ (D.step i) f).symm

lemma quadratic_nonneg (hmass : ∀ ω, 0 ≤ D.mass ω) (z : G) (f : Ω → ℝ) :
    0 ≤ D.quadratic z f := by
  unfold quadratic expectation
  apply Finset.sum_nonneg
  intro ω _
  exact mul_nonneg (hmass ω) (sq_nonneg _)

theorem dirichlet_nonneg (hmass : ∀ ω, 0 ≤ D.mass ω) (f : Ω → ℝ) :
    0 ≤ D.dirichlet f := by
  unfold dirichlet
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  exact add_nonneg (D.quadratic_nonneg hmass _ _) (D.quadratic_nonneg hmass _ _)

/-- The quadratic-form identity following from `(λ-G)u = Φ`. -/
theorem resolvent_energy (hμ : D.MassInvariant) (hice : D.IceRule)
    (lam : ℝ) (u forcing : Ω → ℝ)
    (hres : (fun ω => lam * u ω - D.generator u ω) = forcing) :
    D.pairing forcing u = lam * D.normSq u + D.dirichlet u := by
  rw [← hres]
  have hlin :
      D.pairing (fun ω => lam * u ω - D.generator u ω) u =
        lam * D.pairing u u - D.pairing (D.generator u) u := by
    rw [show (fun ω => lam * u ω - D.generator u ω) =
      (fun ω => lam * u ω + (-D.generator u ω)) by funext; ring]
    rw [D.pairing_add_left, D.pairing_smul_left, D.pairing_neg_left]
    ring
  rw [hlin, D.pairing_comm (D.generator u) u]
  have hdecomp : D.generator u =
      (fun ω => D.symmetricPart u ω + D.skewPart u ω) := by
    funext ω
    simp [symmetricPart, skewPart]
    ring
  rw [hdecomp, D.pairing_add_right, D.pairing_skew_self hμ]
  rw [D.dirichlet_eq_neg_pairing_symmetric hμ hice]
  simp [normSq]
  ring

lemma totalExitRate_eq_two (hice : D.IceRule) (ω : Ω) :
    (∑ i, (D.forwardRate ω i + D.backwardRate ω i)) = 2 := by
  have h := hice ω
  simp only [forwardRate, backwardRate, Fin.sum_univ_two] at *
  linarith

lemma forwardRate_nonneg (hw : D.ValidArrows) (ω : Ω) (i : Fin 2) :
    0 ≤ D.forwardRate ω i := by
  rcases hw ω i with h | h <;> simp [forwardRate, h]

lemma backwardRate_nonneg (hw : D.ValidArrows) (ω : Ω) (i : Fin 2) :
    0 ≤ D.backwardRate ω i := by
  rcases hw ((-D.step i) +ᵥ ω) i with h | h <;> simp [backwardRate, h]

end Data

end

end SquareIce.Environment


namespace SquareIce.Environment.Torus

noncomputable section

open scoped BigOperators

/-- Vertices of `(Z/nZ)^2`. -/
abbrev Vertex (n : ℕ) := ZMod n × ZMod n

/-- An arrow orientation. -/
inductive Arrow where
  | forward
  | backward
  deriving DecidableEq, Repr

def Arrow.equivBool : Arrow ≃ Bool where
  toFun a := match a with | .forward => true | .backward => false
  invFun b := match b with | true => .forward | false => .backward
  left_inv a := by cases a <;> rfl
  right_inv b := by cases b <;> rfl

instance : Fintype Arrow := Fintype.ofEquiv _ Arrow.equivBool.symm

def Arrow.value : Arrow → ℝ
  | .forward => 1
  | .backward => -1

/-- A periodic arrow configuration. -/
@[ext] structure Configuration (n : ℕ) where
  arrow : Vertex n → Fin 2 → Arrow

/-- The two positive lattice directions. -/
def step (n : ℕ) (i : Fin 2) : Vertex n :=
  if i = 0 then (1, 0) else (0, 1)

/-- Translation follows `(τ_z ω)(x) = ω(x+z)`, as in the paper. -/
def translate {n : ℕ} (z : Vertex n) (ω : Configuration n) : Configuration n :=
  ⟨fun x i => ω.arrow (x + z) i⟩

instance configurationAddAction (n : ℕ) : AddAction (Vertex n) (Configuration n) where
  vadd := translate
  zero_vadd ω := by
    apply Configuration.ext
    funext x i
    change ω.arrow (x + 0) i = ω.arrow x i
    rw [add_zero]
  add_vadd z₁ z₂ ω := by
    apply Configuration.ext
    funext x i
    change (translate (z₁ + z₂) ω).arrow x i =
      (translate z₁ (translate z₂ ω)).arrow x i
    simp only [translate]
    congr 1
    abel

@[simp] lemma configuration_vadd_arrow {n : ℕ} (z : Vertex n)
    (ω : Configuration n) (x : Vertex n) (i : Fin 2) :
    (z +ᵥ ω).arrow x i = ω.arrow (x + z) i := rfl

/-- Nguyen's ice rule at one vertex, written with `x-e_i`. -/
def IceAt {n : ℕ} (ω : Configuration n) (x : Vertex n) : Prop :=
  ∑ i, ((ω.arrow x i).value - (ω.arrow (x - step n i) i).value) = 0

def IceConfiguration {n : ℕ} (ω : Configuration n) : Prop := ∀ x, IceAt ω x

lemma ice_translate {n : ℕ} (z : Vertex n) (ω : Configuration n)
    (hω : IceConfiguration ω) : IceConfiguration (z +ᵥ ω) := by
  intro x
  simpa [IceAt, sub_add_eq_add_sub] using hω (x + z)

/-- The finite six-vertex state space on a torus. -/
def IceEnvironment (n : ℕ) := {ω : Configuration n // IceConfiguration ω}

instance iceEnvironmentAddAction (n : ℕ) : AddAction (Vertex n) (IceEnvironment n) where
  vadd z ω := ⟨z +ᵥ ω.1, ice_translate z ω.1 ω.2⟩
  zero_vadd ω := by
    apply Subtype.ext
    exact zero_vadd (Vertex n) ω.1
  add_vadd z₁ z₂ ω := by
    apply Subtype.ext
    exact add_vadd z₁ z₂ ω.1

@[simp] lemma iceEnvironment_vadd_arrow {n : ℕ} (z : Vertex n)
    (ω : IceEnvironment n) (x : Vertex n) (i : Fin 2) :
    (z +ᵥ ω).1.arrow x i = ω.1.arrow (x + z) i := rfl

/-- An explicit configuration, used to show that the finite state space is nonempty. -/
def allForward (n : ℕ) : Configuration n := ⟨fun _ _ => .forward⟩

lemma ice_allForward (n : ℕ) : IceConfiguration (allForward n) := by
  intro x
  simp [IceAt, allForward, Arrow.value]

instance iceEnvironmentNonempty (n : ℕ) : Nonempty (IceEnvironment n) :=
  ⟨⟨allForward n, ice_allForward n⟩⟩

/-- Arrow configurations are equivalent to their fields of arrows. -/
def configurationEquiv (n : ℕ) :
    Configuration n ≃ (Vertex n → Fin 2 → Arrow) where
  toFun := Configuration.arrow
  invFun f := ⟨f⟩
  left_inv ω := by cases ω; rfl
  right_inv f := rfl

noncomputable instance configurationFintype (n : ℕ) [NeZero n] :
    Fintype (Configuration n) := by
  classical
  exact Fintype.ofEquiv _ (configurationEquiv n).symm

noncomputable instance iceEnvironmentFintype (n : ℕ) [NeZero n] :
    Fintype (IceEnvironment n) := by
  classical
  exact Subtype.fintype _

/-- The normalized uniform square-ice torus measure, packaged with the arrow
observable at the origin. -/
def uniformData (n : ℕ) [NeZero n] :
    Data (Vertex n) (IceEnvironment n) where
  step := step n
  arrow ω i := (ω.1.arrow 0 i).value
  mass _ := (Fintype.card (IceEnvironment n) : ℝ)⁻¹

lemma uniformData_validArrows (n : ℕ) [NeZero n] :
    (uniformData n).ValidArrows := by
  intro ω i
  change (ω.1.arrow 0 i).value = 1 ∨ (ω.1.arrow 0 i).value = -1
  cases ω.1.arrow 0 i <;> simp [Arrow.value]

lemma uniformData_massInvariant (n : ℕ) [NeZero n] :
    (uniformData n).MassInvariant := by
  intro z ω
  rfl

lemma uniformData_mass_nonneg (n : ℕ) [NeZero n] (ω : IceEnvironment n) :
    0 ≤ (uniformData n).mass ω := by
  simp [uniformData]

lemma uniformData_iceRule (n : ℕ) [NeZero n] :
    (uniformData n).IceRule := by
  intro ω
  have h := ω.2 0
  simpa [Data.IceRule, uniformData, IceAt] using h

lemma uniform_card_cast_ne_zero (n : ℕ) [NeZero n] :
    (Fintype.card (IceEnvironment n) : ℝ) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos : 0 < Fintype.card (IceEnvironment n)))

/-- The reference weights really are a probability mass function. -/
theorem uniformData_total_mass (n : ℕ) [NeZero n] :
    ∑ ω, (uniformData n).mass ω = 1 := by
  classical
  simp only [uniformData, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (uniform_card_cast_ne_zero n)

/-- Infinitesimal stationarity of the normalized uniform torus measure. -/
theorem uniform_expectation_generator (n : ℕ) [NeZero n]
    (f : IceEnvironment n → ℝ) :
    (uniformData n).expectation ((uniformData n).generator f) = 0 :=
  (uniformData n).expectation_generator
    (uniformData_massInvariant n) (uniformData_iceRule n) f

/-- The Dirichlet-energy identity, specialized to the square-ice torus. -/
theorem uniform_dirichlet_energy (n : ℕ) [NeZero n]
    (f : IceEnvironment n → ℝ) :
    (uniformData n).dirichlet f =
      -(uniformData n).pairing f ((uniformData n).symmetricPart f) :=
  (uniformData n).dirichlet_eq_neg_pairing_symmetric
    (uniformData_massInvariant n) (uniformData_iceRule n) f

/-- The concrete torus generator is literally Nguyen's displayed rate formula. -/
theorem uniform_generator_eq_paper (n : ℕ) [NeZero n]
    (f : IceEnvironment n → ℝ) (ω : IceEnvironment n) :
    (uniformData n).generator f ω =
      ∑ i,
        (((1 + (ω.1.arrow 0 i).value) / 2) * (f (step n i +ᵥ ω) - f ω) +
          ((1 - (ω.1.arrow (-step n i) i).value) / 2) *
            (f (-step n i +ᵥ ω) - f ω)) := by
  simp [Data.generator, Data.jump, uniformData, Data.forwardRate,
    Data.backwardRate]

/-- The symmetric part is the rate-`1/2` nearest-neighbor Laplacian. -/
theorem uniform_symmetric_eq_paper (n : ℕ) [NeZero n]
    (f : IceEnvironment n → ℝ) :
    (uniformData n).symmetricPart f =
      fun ω => (1 / 2 : ℝ) *
        ∑ i, (f (step n i +ᵥ ω) + f (-step n i +ᵥ ω) - 2 * f ω) := by
  exact (uniformData n).symmetricPart_eq_explicit (uniformData_iceRule n) f

/-- The skew part is the displayed drift-only operator (def.A). -/
theorem uniform_skew_eq_paper (n : ℕ) [NeZero n]
    (f : IceEnvironment n → ℝ) :
    (uniformData n).skewPart f = (uniformData n).explicitSkew f :=
  (uniformData n).skewPart_eq_explicit (uniformData_iceRule n) f

/-- The Hilbert-space adjoint has exactly the paper's compact difference form. -/
theorem uniform_adjoint_eq_paper (n : ℕ) [NeZero n]
    (f : IceEnvironment n → ℝ) :
    (uniformData n).adjointGenerator f = (uniformData n).paperAdjointGenerator f :=
  (uniformData n).adjointGenerator_eq_paper (uniformData_iceRule n) f

/-- The ice rule gives total jump rate two. -/
theorem uniform_total_exit_rate (n : ℕ) [NeZero n] (ω : IceEnvironment n) :
    ∑ i, ((uniformData n).forwardRate ω i + (uniformData n).backwardRate ω i) = 2 :=
  (uniformData n).totalExitRate_eq_two (uniformData_iceRule n) ω

/-- Nonnegativity of the Dirichlet form at the normalized uniform measure. -/
theorem uniform_dirichlet_nonneg (n : ℕ) [NeZero n]
    (f : IceEnvironment n → ℝ) : 0 ≤ (uniformData n).dirichlet f :=
  (uniformData n).dirichlet_nonneg (uniformData_mass_nonneg n) f

/-- The exact quadratic-form identity for a finite massive resolvent equation. -/
theorem uniform_resolvent_energy (n : ℕ) [NeZero n]
    (lam : ℝ) (u forcing : IceEnvironment n → ℝ)
    (hres : (fun ω => lam * u ω - (uniformData n).generator u ω) = forcing) :
    (uniformData n).pairing forcing u =
      lam * (uniformData n).normSq u + (uniformData n).dirichlet u :=
  (uniformData n).resolvent_energy (uniformData_massInvariant n)
    (uniformData_iceRule n) lam u forcing hres

end

end SquareIce.Environment.Torus
