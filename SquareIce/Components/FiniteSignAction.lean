import Mathlib
import SquareIce.Probability.Rademacher

/-!
# Finite Boolean actions and uniform sign fibers

A finite family of involutions acting independently onBoolean observables
forces the corresponding sign fibers to be equinumerous.  This file proves the
counting statement; `ComponentSignLaw.lean` constructs the action from actual
square-ice component flips.
-/

open scoped BigOperators
open Classical
namespace SquareIce.FiniteSignAction

universe u v

structure Data (ι : Type u) (Ω : Type v) [DecidableEq ι] where
  sign : Ω → ι → Bool
  flip : ι → Equiv.Perm Ω
  flip_sign : ∀ i j h, sign (flip i h) j =
    if i = j then !(sign h j) else sign h j

variable {ι : Type u} {Ω : Type v} [DecidableEq ι]

namespace Data

/-- Apply coordinate flips in list order, with the head applied last. -/
def transform (D : Data ι Ω) (b : ι → Bool) : List ι → Equiv.Perm Ω
  | [] => Equiv.refl Ω
  | i :: l => (D.transform b l).trans (if b i then D.flip i else Equiv.refl Ω)

lemma sign_transform (D : Data ι Ω) (b : ι → Bool) (l : List ι)
    (hl : l.Nodup) (h : Ω) (i : ι) :
    D.sign (D.transform b l h) i =
      if i ∈ l ∧ b i then !(D.sign h i) else D.sign h i := by
  induction l with
  | nil => simp [transform]
  | cons a l ih =>
      have ha : a ∉ l := (List.nodup_cons.mp hl).1
      have hl' : l.Nodup := (List.nodup_cons.mp hl).2
      by_cases hia : i = a
      · subst i
        cases hb : b a <;> simp [transform, hb, D.flip_sign, ih hl', ha]
      · have hia' : a ≠ i := Ne.symm hia
        cases hb : b a <;> simp [transform, hb, D.flip_sign, hia, hia', ih hl', ha]

variable [Fintype ι]

lemma sign_transform_univ (D : Data ι Ω) (b : ι → Bool) (h : Ω) (i : ι) :
    D.sign (D.transform b (Finset.univ.toList) h) i =
      if b i then !(D.sign h i) else D.sign h i := by
  rw [sign_transform D b _ (Finset.univ : Finset ι).nodup_toList]
  simp

/-- The explicit permutation moving one prescribed sign vector to another. -/
noncomputable def flipBetween (D : Data ι Ω) (s t : ι → Bool) : Equiv.Perm Ω :=
  D.transform (fun i => if s i = t i then false else true) Finset.univ.toList

lemma sign_flipBetween (D : Data ι Ω) (s t : ι → Bool) (h : Ω) :
    D.sign (D.flipBetween s t h) = t ↔ D.sign h = s := by
  constructor
  · intro ht
    funext i
    have hi := congrFun ht i
    rw [flipBetween, sign_transform_univ] at hi
    cases hs : D.sign h i <;> cases hs' : s i <;> cases ht' : t i <;>
      simp [hs, hs', ht'] at hi ⊢
  · intro hs
    funext i
    rw [flipBetween, sign_transform_univ]
    have hi := congrFun hs i
    cases hh : D.sign h i <;> cases hs' : s i <;> cases ht' : t i <;>
      simp [hh, hs', ht'] at hi ⊢

/-- Two fibers of the sign map are explicitly equivalent. -/
noncomputable def fiberEquiv (D : Data ι Ω) (s t : ι → Bool) :
    {h : Ω // D.sign h = s} ≃ {h : Ω // D.sign h = t} where
  toFun h := ⟨D.flipBetween s t h, (D.sign_flipBetween s t h).2 h.2⟩
  invFun h := ⟨(D.flipBetween s t).symm h.1, (D.sign_flipBetween s t ((D.flipBetween s t).symm h.1)).1 (by
    simpa only [Equiv.apply_symm_apply] using h.2)⟩
  left_inv h := by
    apply Subtype.ext
    exact Equiv.symm_apply_apply _ _
  right_inv h := by
    apply Subtype.ext
    exact Equiv.apply_symm_apply _ _

end Data

open Data

variable [Fintype ι] [Fintype Ω]

lemma card_sign_fiber_eq (D : Data ι Ω) (s t : ι → Bool) :
    Fintype.card {h : Ω // D.sign h = s} =
      Fintype.card {h : Ω // D.sign h = t} :=
  Fintype.card_congr (D.fiberEquiv s t)

lemma sign_fiber_decomposition (D : Data ι Ω) :
    Fintype.card Ω = ∑ s : ι → Bool, Fintype.card {h : Ω // D.sign h = s} := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset Ω)) (t := (Finset.univ : Finset (ι → Bool)))
    (f := D.sign) (by simp [Set.MapsTo])
  simpa only [Finset.card_univ, ← Fintype.card_subtype] using h

/-- Exact finite conditional-independence law: every Boolean sign fiber has
cardinality `card Ω / 2^|ι|`, written without division. -/
theorem card_eq_two_pow_mul_sign_fiber (D : Data ι Ω) (s : ι → Bool) :
    Fintype.card Ω = 2 ^ Fintype.card ι * Fintype.card {h : Ω // D.sign h = s} := by
  have hdecomp := sign_fiber_decomposition D
  calc
    Fintype.card Ω = ∑ t : ι → Bool, Fintype.card {h : Ω // D.sign h = t} := hdecomp
    _ = ∑ _t : ι → Bool, Fintype.card {h : Ω // D.sign h = s} := by
      apply Finset.sum_congr rfl
      intro t ht
      exact card_sign_fiber_eq D t s
    _ = 2 ^ Fintype.card ι * Fintype.card {h : Ω // D.sign h = s} := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
      simp only [nsmul_eq_mul]
      norm_cast

lemma exists_sign (D : Data ι Ω) [Nonempty Ω] (s : ι → Bool) :
    ∃ h : Ω, D.sign h = s := by
  let h : Ω := Classical.arbitrary Ω
  exact ⟨D.flipBetween (D.sign h) s h,
    (D.sign_flipBetween (D.sign h) s h).2 rfl⟩

lemma sign_fiber_nonempty (D : Data ι Ω) [Nonempty Ω] (s : ι → Bool) :
    Nonempty {h : Ω // D.sign h = s} := by
  obtain ⟨h, hs⟩ := exists_sign D s
  exact ⟨⟨h, hs⟩⟩

/-- The uniform probability of every complete sign vector is exactly
`2^(-|ι|)`. -/
theorem expect_sign_fiber (D : Data ι Ω) [Nonempty Ω] (s : ι → Bool) :
    (𝔼 h : Ω, (if D.sign h = s then (1 : ℝ) else 0)) =
      (2 ^ Fintype.card ι : ℝ)⁻¹ := by
  have hsum : (∑ h : Ω, (if D.sign h = s then (1 : ℝ) else 0)) =
      (Fintype.card {h : Ω // D.sign h = s} : ℝ) := by
    rw [Fintype.card_subtype]
    simp
  rw [Fintype.expect_eq_sum_div_card, hsum, card_eq_two_pow_mul_sign_fiber D s]
  have hcard : 0 < Fintype.card {h : Ω // D.sign h = s} :=
    Fintype.card_pos_iff.mpr (sign_fiber_nonempty D s)
  have hq : (Fintype.card {h : Ω // D.sign h = s} : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcard)
  have hn : (2 ^ Fintype.card ι : ℝ) ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  field_simp

end SquareIce.FiniteSignAction
