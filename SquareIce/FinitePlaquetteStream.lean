/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Stream identity on finite plaquette domains

We index each plaquette by its south-west vertex and each positive edge by its
initial vertex. A test function supported on the interior vertices vanishes at
both endpoints of every boundary edge.
-/

open scoped BigOperators

namespace SquareIce.Stream.FinitePlaquette

abbrev Lattice := ℤ × ℤ

def e₁ : Lattice := (1, 0)
def e₂ : Lattice := (0, 1)

/-- The vertices of the plaquettes indexed by `F`. -/
def vertices (F : Finset Lattice) : Finset Lattice :=
  F ∪ (F.image fun x => x + e₁) ∪ (F.image fun x => x + e₂) ∪
    (F.image fun x => x + e₁ + e₂)

/-- The initial vertices of the positive edges in the direction perpendicular
to the shift `w`. -/
def edgeBases (F : Finset Lattice) (w : Lattice) : Finset Lattice :=
  F ∪ (F.image fun x => x + w)

/-- All four plaquettes incident to a vertex of the support belong to `F`. -/
def SupportedInInterior (F : Finset Lattice) (g : Lattice → ℝ) : Prop :=
  ∀ x, g x ≠ 0 → x ∈ F ∧ x - e₁ ∈ F ∧ x - e₂ ∈ F ∧ x - e₁ - e₂ ∈ F

def edgeDifference (u : Lattice) (f : Lattice → ℝ) (x : Lattice) : ℝ :=
  f (x + u) - f x

def bond (u : Lattice) (g f : Lattice → ℝ) (x : Lattice) : ℝ :=
  (g x + g (x + u)) * edgeDifference u f x

def jacobian (g f : Lattice → ℝ) (x : Lattice) : ℝ :=
  (g (x + e₁ + e₂) - g x) * (f (x + e₂) - f (x + e₁)) -
    (g (x + e₂) - g (x + e₁)) * (f (x + e₁ + e₂) - f x)

noncomputable def componentGenerator (u : Lattice) (ω f : Lattice → ℝ)
    (x : Lattice) : ℝ :=
  (1 + ω x) / 2 * (f (x + u) - f x) +
    (1 - ω (x - u)) / 2 * (f (x - u) - f x)

/-- The two directional contributions to the walk generator with the arrows
specified by the face height. -/
noncomputable def generator (h f : Lattice → ℝ) (x : Lattice) : ℝ :=
  componentGenerator e₁ (fun y => h y - h (y - e₂)) f x +
    componentGenerator e₂ (fun y => h (y - e₁) - h y) f x

private theorem sum_shift_of_support (F : Finset Lattice) (u : Lattice)
    (g : Lattice → ℝ) (hg : ∀ x, g x ≠ 0 → x ∈ F ∧ x + u ∈ F) :
    (∑ x ∈ F, g (x - u)) = ∑ x ∈ F, g x := by
  let E := F.map (Equiv.addRight (-u)).toEmbedding
  have hmem (x : Lattice) (hx : g x ≠ 0) : x ∈ E :=
    Finset.mem_map.mpr ⟨x + u, (hg x hx).2, by simp⟩
  calc
    (∑ x ∈ F, g (x - u)) = ∑ x ∈ E, g x := by
      rw [show E = F.map (Equiv.addRight (-u)).toEmbedding from rfl, Finset.sum_map]
      change (∑ x ∈ F, g (x - u)) = ∑ x ∈ F, g (x + -u)
      simp only [sub_eq_add_neg]
    _ = ∑ x ∈ E ∩ F, g x := (Finset.sum_subset Finset.inter_subset_left fun x hx hs =>
      by
        by_contra hne
        exact hs (Finset.mem_inter.mpr ⟨hx, (hg x hne).1⟩)).symm
    _ = ∑ x ∈ F, g x := Finset.sum_subset Finset.inter_subset_right fun x hx hs => by
      by_contra hne
      exact hs (Finset.mem_inter.mpr ⟨hmem x hne, hx⟩)

private theorem componentWeakForm (F : Finset Lattice) (u : Lattice) (ω g f : Lattice → ℝ)
    (hg : ∀ x, g x ≠ 0 → x ∈ F ∧ x - u ∈ F) :
    2 * (∑ x ∈ F, g x * (-componentGenerator u ω f x)) =
      (∑ x ∈ F, edgeDifference u g x * edgeDifference u f x) -
        ∑ x ∈ F, ω x * bond u g f x := by
  let H := fun x => g (x + u) * (1 - ω x) * edgeDifference u f x
  have hH (x : Lattice) (hx : H x ≠ 0) : x ∈ F ∧ x + u ∈ F := by
    have hne : g (x + u) ≠ 0 := by
      intro h
      exact hx (by simp [H, h])
    have hh := hg (x + u) hne
    exact ⟨by simpa using hh.2, hh.1⟩
  have hback : (∑ x ∈ F, g x * (1 - ω (x - u)) * edgeDifference u f (x - u)) =
      ∑ x ∈ F, g (x + u) * (1 - ω x) * edgeDifference u f x := by
    simpa only [H, sub_add_cancel] using sum_shift_of_support F u H hH
  calc
    2 * (∑ x ∈ F, g x * (-componentGenerator u ω f x)) =
        ∑ x ∈ F, (-g x * (1 + ω x) * edgeDifference u f x +
          g x * (1 - ω (x - u)) * edgeDifference u f (x - u)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [componentGenerator, edgeDifference, sub_add_cancel]
      ring
    _ = ∑ x ∈ F, (-g x * (1 + ω x) * edgeDifference u f x +
          g (x + u) * (1 - ω x) * edgeDifference u f x) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hback]
    _ = ∑ x ∈ F, (edgeDifference u g x * edgeDifference u f x - ω x * bond u g f x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [edgeDifference, bond]
      ring
    _ = _ := Finset.sum_sub_distrib _ _

private theorem horizontal_plaquettes {F : Finset Lattice} {g : Lattice → ℝ}
    (hg : SupportedInInterior F g) (x : Lattice)
    (hx : g x ≠ 0 ∨ g (x + e₁) ≠ 0) : x ∈ F ∧ x - e₂ ∈ F := by
  rcases hx with hx | hx
  · exact ⟨(hg x hx).1, (hg x hx).2.2.1⟩
  · have hh := hg (x + e₁) hx
    exact ⟨by simpa using hh.2.1, by simpa using hh.2.2.2⟩

private theorem vertical_plaquettes {F : Finset Lattice} {g : Lattice → ℝ}
    (hg : SupportedInInterior F g) (x : Lattice)
    (hx : g x ≠ 0 ∨ g (x + e₂) ≠ 0) : x ∈ F ∧ x - e₁ ∈ F := by
  rcases hx with hx | hx
  · exact ⟨(hg x hx).1, (hg x hx).2.1⟩
  · have hh := hg (x + e₂) hx
    refine ⟨by simpa using hh.2.2.1, ?_⟩
    convert hh.2.2.2 using 1
    abel

private theorem endpoints_of_bond_nonzero {u x : Lattice} {g f : Lattice → ℝ}
    (h : bond u g f x ≠ 0) : g x ≠ 0 ∨ g (x + u) ≠ 0 := by
  by_cases hx : g x = 0
  · exact Or.inr fun hnext => h (by simp [bond, hx, hnext])
  · exact Or.inl hx

private theorem heightCurl (F : Finset Lattice) (h g f : Lattice → ℝ)
    (hg : SupportedInInterior F g) :
    (∑ x ∈ F, (h x - h (x - e₂)) * bond e₁ g f x) +
      (∑ x ∈ F, (h (x - e₁) - h x) * bond e₂ g f x) =
        ∑ x ∈ F, h x * jacobian g f x := by
  have h₁ : (∑ x ∈ F, h (x - e₂) * bond e₁ g f x) =
      ∑ x ∈ F, h x * bond e₁ g f (x + e₂) := by
    have hs := sum_shift_of_support F e₂ (fun x => h x * bond e₁ g f (x + e₂))
      (fun x hx => by
        have hb : bond e₁ g f (x + e₂) ≠ 0 := fun hz => hx (by simp [hz])
        have hmem := horizontal_plaquettes hg (x + e₂) (endpoints_of_bond_nonzero hb)
        exact ⟨by simpa using hmem.2, hmem.1⟩)
    simpa only [sub_add_cancel] using hs
  have h₂ : (∑ x ∈ F, h (x - e₁) * bond e₂ g f x) =
      ∑ x ∈ F, h x * bond e₂ g f (x + e₁) := by
    have hs := sum_shift_of_support F e₁ (fun x => h x * bond e₂ g f (x + e₁))
      (fun x hx => by
        have hb : bond e₂ g f (x + e₁) ≠ 0 := fun hz => hx (by simp [hz])
        have hmem := vertical_plaquettes hg (x + e₁) (endpoints_of_bond_nonzero hb)
        exact ⟨by simpa using hmem.2, hmem.1⟩)
    simpa only [sub_add_cancel] using hs
  simp only [sub_mul, Finset.sum_sub_distrib, h₁, h₂]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hcomm : x + e₂ + e₁ = x + e₁ + e₂ := by abel
  simp only [bond, edgeDifference, jacobian, hcomm]
  ring

/-- The finite-domain stream identity for a test function vanishing on the
vertex boundary and extended by zero off the domain. -/
theorem stream_identity (F : Finset Lattice) (h g f : Lattice → ℝ)
    (hg : SupportedInInterior F g) :
    2 * (∑ x ∈ vertices F, g x * (-generator h f x)) =
      ((∑ x ∈ edgeBases F e₂, edgeDifference e₁ g x * edgeDifference e₁ f x) +
       (∑ x ∈ edgeBases F e₁, edgeDifference e₂ g x * edgeDifference e₂ f x)) -
        ∑ x ∈ F, h x * jacobian g f x := by
  have hvertex : (∑ x ∈ F, g x * (-generator h f x)) =
      ∑ x ∈ vertices F, g x * (-generator h f x) := by
    apply Finset.sum_subset
    · intro x hx
      simp only [vertices, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl hx))
    · intro x _ hx
      have hz : g x = 0 := by
        by_contra hn
        exact hx (hg x hn).1
      simp [hz]
  have hedge (u w : Lattice) (hs : ∀ x, g x ≠ 0 ∨ g (x + u) ≠ 0 → x ∈ F) :
      (∑ x ∈ F, edgeDifference u g x * edgeDifference u f x) =
        ∑ x ∈ edgeBases F w, edgeDifference u g x * edgeDifference u f x := by
    apply Finset.sum_subset
    · exact Finset.subset_union_left
    · intro x _ hx
      have hx₀ : g x = 0 := by
        by_contra hn
        exact hx (hs x (Or.inl hn))
      have hx₁ : g (x + u) = 0 := by
        by_contra hn
        exact hx (hs x (Or.inr hn))
      simp [edgeDifference, hx₀, hx₁]
  have hsplit : (∑ x ∈ F, g x * (-generator h f x)) =
      (∑ x ∈ F, g x * (-componentGenerator e₁ (fun y => h y - h (y - e₂)) f x)) +
        ∑ x ∈ F, g x * (-componentGenerator e₂ (fun y => h (y - e₁) - h y) f x) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    unfold generator
    ring
  rw [← hvertex, hsplit, mul_add,
    componentWeakForm F e₁ _ g f (fun x hx => ⟨(hg x hx).1, (hg x hx).2.1⟩),
    componentWeakForm F e₂ _ g f (fun x hx => ⟨(hg x hx).1, (hg x hx).2.2.1⟩),
    hedge e₁ e₂ (fun x hx => (horizontal_plaquettes hg x hx).1),
    hedge e₂ e₁ (fun x hx => (vertical_plaquettes hg x hx).1),
    ← heightCurl F h g f hg]
  ring

/-- The sum of the plaquette Jacobians vanishes for the same test function. -/
theorem sum_jacobian (F : Finset Lattice) (g f : Lattice → ℝ)
    (hg : SupportedInInterior F g) :
    ∑ x ∈ F, jacobian g f x = 0 := by
  have h := (heightCurl F (fun _ => 1) g f hg).symm
  simpa only [sub_self, zero_mul, Finset.sum_const_zero, zero_add, one_mul] using h

/-- Adding a constant to the height leaves the finite-domain height term
unchanged. -/
theorem jacobian_gauge_invariance (F : Finset Lattice) (h g f : Lattice → ℝ)
    (hg : SupportedInInterior F g) (c : ℝ) :
    (∑ x ∈ F, (h x + c) * jacobian g f x) = ∑ x ∈ F, h x * jacobian g f x := by
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_jacobian F g f hg,
    mul_zero, add_zero]

end SquareIce.Stream.FinitePlaquette
