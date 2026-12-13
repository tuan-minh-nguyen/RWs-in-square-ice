/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.Basic
import SquareIce.SixVertex.LocalWeight
import Mathlib.Probability.Distributions.Uniform

set_option autoImplicit false
set_option warningAsError true

/-!
# Finite-volume six-vertex Gibbs measures

For a finite vertex set, the variables are the orientations of incident edges.
The boundary datum gives the orientations of the edges with exactly one
endpoint in the set. At each vertex in the set, the two incoming and two
outgoing arrows determine its Boltzmann weight.
-/

open scoped BigOperators ENNReal
open Finset ProbabilityTheory
open SquareIce.InfiniteVolume
open SquareIce.Environment.Torus.SixVertexBridge (inDegree)
open SquareIce.Environment.Torus.SixVertexWeightedBridge (localWeight localWeight_pos
  localWeight_one_one)

namespace SquareIce.FiniteVolume

abbrev Edge := Axis × Lattice

/-- Each edge is indexed by its positive direction and its initial vertex. -/
def incidentEdges (Λ : Finset Lattice) : Finset Edge :=
  (univ ×ˢ Λ) ∪ (univ ×ˢ Λ).image (fun e : Edge => (e.1, e.2 - step e.1))

theorem mem_incidentEdges_iff (Λ : Finset Lattice) (e : Edge) :
    e ∈ incidentEdges Λ ↔ e.2 ∈ Λ ∨ e.2 + step e.1 ∈ Λ := by
  rcases e with ⟨i, x⟩
  change (i, x) ∈ incidentEdges Λ ↔ x ∈ Λ ∨ x + step i ∈ Λ
  rw [incidentEdges, mem_union, mem_product, mem_image]
  constructor
  · rintro (⟨_, hx⟩ | ⟨⟨j, y⟩, hy, h⟩)
    · exact Or.inl hx
    · change (j, y - step j) = (i, x) at h
      rw [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact Or.inr (by simpa using (mem_product.mp hy).2)
  · rintro (hx | hx)
    · exact Or.inl ⟨mem_univ _, hx⟩
    · exact Or.inr ⟨(i, x + step i), mem_product.mpr ⟨mem_univ _, hx⟩, by simp⟩

/-- The edges with exactly one endpoint in the domain. -/
def boundaryEdges (Λ : Finset Lattice) : Finset Edge :=
  (incidentEdges Λ).filter (fun e => e.2 ∉ Λ ∨ e.2 + step e.1 ∉ Λ)

theorem mem_boundaryEdges_iff (Λ : Finset Lattice) (e : Edge) :
    e ∈ boundaryEdges Λ ↔
      (e.2 ∈ Λ ∧ e.2 + step e.1 ∉ Λ) ∨
      (e.2 ∉ Λ ∧ e.2 + step e.1 ∈ Λ) := by
  rw [boundaryEdges, mem_filter, mem_incidentEdges_iff]
  tauto

abbrev BoundaryCondition (Λ : Finset Lattice) := boundaryEdges Λ → Bool
abbrev ArrowAssignment (Λ : Finset Lattice) := incidentEdges Λ → Bool

/-- The arrow on the edge from the preceding vertex to `x`, in its positive
axis orientation. -/
def precedingArrow {Λ : Finset Lattice} (a : ArrowAssignment Λ) (x : Λ) (i : Axis) : Bool :=
  a ⟨(i, x.1 - step i), (mem_incidentEdges_iff Λ _).2 (Or.inr (by
    rw [sub_add_cancel]
    exact x.2))⟩

/-- The arrow on the edge from `x` to the next vertex, in its positive axis
orientation. -/
def followingArrow {Λ : Finset Lattice} (a : ArrowAssignment Λ) (x : Λ) (i : Axis) : Bool :=
  a ⟨(i, x.1), (mem_incidentEdges_iff Λ _).2 (Or.inl x.2)⟩

/-- Finite ice configurations with prescribed boundary arrows. -/
def Configuration (Λ : Finset Lattice) (η : BoundaryCondition Λ) :=
  {a : ArrowAssignment Λ //
    (∀ x : Λ, inDegree (precedingArrow a x 0) (followingArrow a x 0)
      (precedingArrow a x 1) (followingArrow a x 1) = 2) ∧
    (∀ e : boundaryEdges Λ, a ⟨e.1, (mem_filter.mp e.2).1⟩ = η e)}

noncomputable instance {Λ : Finset Lattice} (η : BoundaryCondition Λ) :
    Fintype (Configuration Λ η) := by
  unfold Configuration
  exact Fintype.ofFinite _

/-- The boundary induced by a full-plane environment. -/
def boundaryOfEnvironment (Λ : Finset Lattice) (ω : Environment) : BoundaryCondition Λ :=
  fun e => decide (arrow e.1.1 ω e.1.2 = 1)

private lemma inDegree_eq_two_of_iceLocal {l r d u : ℤ} (h : IceLocal l r d u) :
    inDegree (decide (l = 1)) (decide (r = 1)) (decide (d = 1)) (decide (u = 1)) = 2 := by
  rcases (iceLocal_iff_six l r d u).1 h with h | h | h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ <;>
    decide

/-- Restricting a full-plane ice environment gives an admissible configuration
for its induced boundary condition. -/
def restrictEnvironment (Λ : Finset Lattice) (ω : Environment) :
    Configuration Λ (boundaryOfEnvironment Λ ω) := by
  refine ⟨fun e => decide (arrow e.1.1 ω e.1.2 = 1), ?_, fun _ => rfl⟩
  intro x
  exact inDegree_eq_two_of_iceLocal (iceLocal_at ω x.1)

section

variable {Λ : Finset Lattice} {η : BoundaryCondition Λ}

noncomputable section

/-- The product of the local Boltzmann weights in the domain. -/
def boltzmannWeight (a b c : ℝ) (ω : Configuration Λ η) : ℝ :=
  ∏ x : Λ, localWeight a b c (precedingArrow ω.1 x 0) (followingArrow ω.1 x 0)
    (precedingArrow ω.1 x 1) (followingArrow ω.1 x 1)

/-- The finite-domain partition function with boundary condition `η`. -/
def partitionFunction (a b c : ℝ) (η : BoundaryCondition Λ) : ℝ :=
  ∑ ω : Configuration Λ η, boltzmannWeight a b c ω

theorem boltzmannWeight_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ω : Configuration Λ η) : 0 < boltzmannWeight a b c ω :=
  Finset.prod_pos fun x _ => localWeight_pos ha hb hc (ω.2.1 x)

theorem partitionFunction_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (η : BoundaryCondition Λ) [Nonempty (Configuration Λ η)] :
    0 < partitionFunction a b c η :=
  Finset.sum_pos (fun ω _ => boltzmannWeight_pos ha hb hc ω) Finset.univ_nonempty

/-- The finite-volume Gibbs probability on configurations with boundary `η`. -/
def gibbsLaw {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (η : BoundaryCondition Λ) [Nonempty (Configuration Λ η)] : PMF (Configuration Λ η) :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (boltzmannWeight a b c ω / partitionFunction a b c η))
    (by
      have hZ := partitionFunction_pos ha hb hc η
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun ω _ => div_nonneg (boltzmannWeight_pos ha hb hc ω).le hZ.le)]
      rw [← Finset.sum_div, ← partitionFunction, div_self hZ.ne', ENNReal.ofReal_one])

theorem gibbsLaw_apply {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ω : Configuration Λ η) [Nonempty (Configuration Λ η)] :
    gibbsLaw ha hb hc η ω =
      ENNReal.ofReal (boltzmannWeight a b c ω / partitionFunction a b c η) := rfl

@[simp] theorem boltzmannWeight_one (ω : Configuration Λ η) :
    boltzmannWeight 1 1 1 ω = 1 := by
  unfold boltzmannWeight
  simp [localWeight_one_one, ω.2.1]

@[simp] theorem partitionFunction_one :
    partitionFunction 1 1 1 η = Fintype.card (Configuration Λ η) := by
  simp [partitionFunction]

/-- When all weights are one, the Gibbs measure is the uniform law. -/
theorem gibbsLaw_one (η : BoundaryCondition Λ) [Nonempty (Configuration Λ η)] :
    gibbsLaw zero_lt_one zero_lt_one zero_lt_one η = PMF.uniformOfFintype (Configuration Λ η) := by
  ext ω
  rw [gibbsLaw_apply, boltzmannWeight_one, partitionFunction_one, PMF.uniformOfFintype_apply,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_one,
    ENNReal.ofReal_natCast, one_div]

end

end

end SquareIce.FiniteVolume
