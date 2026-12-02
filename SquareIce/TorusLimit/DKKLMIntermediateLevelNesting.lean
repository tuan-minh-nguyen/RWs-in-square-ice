import SquareIce.TorusLimit.DKKLMIntermediateLevelGeometry

set_option warningAsError true

/-!
# Automatic nesting of intermediate-level signed circuits

Two disjoint signed agreement circuits with a common point in their bounded
Jordan interiors are nested.  The proof needs no prescribed outer-vertex
incidence: a vertex with maximal second coordinate across the two circuits is
outside the other circuit's bounded interior by the polygon far-above winding
calculation.  This is the finite planar ordering step needed before a family
of intermediate levels can be listed from outside to inside.
-/

open SquareIce
open SquareIce.RaySpinka.PlanarDuality
open SquareIce.PartialCircuitBlocking
open SquareIce.TorusLimit.DKKLMAuxiliary

namespace SquareIce.DKKLMIntermediateLevelGeometry

/-- At a common maximizer of the second coordinates of all circuit vertices,
the other circuit has zero winding.  Equality in the maximum is harmless. -/
theorem winding_eq_zero_of_mem_max_second {h : ℤ × ℤ → ℤ} {κ : ℤ}
    {γ δ : List (ℤ × ℤ)} (C : SignedAgreementCircuit h κ γ)
    {z : ℤ × ℤ} (hmax : ∀ w ∈ γ.toFinset ∪ δ.toFinset, w.2 ≤ z.2) :
    (agreementCircuitPolygon C).winding (Pick.toReal z) = 0 := by
  let _ : NeZero γ.dropLast.length := ⟨by
    simp only [List.length_dropLast, ne_eq]
    have hlen := C.2.2.2
    omega⟩
  apply Pick.winding_eq_zero_of_above
  intro i
  have hi := agreementCircuitPolygon_vert_mem' C i
  have hi' : (agreementCircuitPolygon C).vert i ∈ γ.toFinset ∪ δ.toFinset := by
    simp only [Finset.mem_union, List.mem_toFinset]
    exact Or.inl hi
  change (((agreementCircuitPolygon C).vert i).2 : ℝ) ≤ (z.2 : ℝ)
  exact_mod_cast hmax _ hi'

/-- A maximal-second-coordinate vertex of one circuit is not in the other's
bounded Jordan interior. -/
theorem not_mem_boundedComplementInterior_of_mem_max_second
    {h : ℤ × ℤ → ℤ} {κ : ℤ} {γ δ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ)
    {z : ℤ × ℤ} (hmax : ∀ w ∈ γ.toFinset ∪ δ.toFinset, w.2 ≤ z.2) :
    Pick.toReal z ∉ boundedComplementInterior (agreementCircuitPolygon C) := by
  intro hzC
  have hw := ((mem_boundedComplementInterior_iff_winding
    (agreementCircuitPolygon C) (agreementCircuitPolygon_isSimple C)
      (Pick.toReal z)).mp hzC).2
  exact hw (winding_eq_zero_of_mem_max_second C hmax)

/-- **Automatic Jordan nesting of disjoint signed circuits.**  A common point
in the two bounded interiors and disjoint traces imply inclusion in one
direction or the other; no outer-vertex hypothesis is required. -/
theorem boundedComplementInterior_nested_of_disjoint
    {h : ℤ × ℤ → ℤ} {κ ι : ℤ} {γ δ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) (D : SignedAgreementCircuit h ι δ)
    (hdisjoint : Disjoint (PathTrace γ) (PathTrace δ))
    {s : ℝ × ℝ} (hsC : s ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hsD : s ∈ boundedComplementInterior (agreementCircuitPolygon D)) :
    boundedComplementInterior (agreementCircuitPolygon C) ⊆
        boundedComplementInterior (agreementCircuitPolygon D) ∨
      boundedComplementInterior (agreementCircuitPolygon D) ⊆
        boundedComplementInterior (agreementCircuitPolygon C) := by
  classical
  have hγ : γ.toFinset.Nonempty := by
    simpa using nonempty_of_signedAgreementCircuit C
  have hne : (γ.toFinset ∪ δ.toFinset).Nonempty := hγ.mono Finset.subset_union_left
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image (γ.toFinset ∪ δ.toFinset)
    (fun w : ℤ × ℤ => w.2) hne
  have hz' : z ∈ γ ∨ z ∈ δ := by simpa using hz
  rcases hz' with hzγ | hzδ
  · refine Or.inr (boundedComplementInterior_subset_of_outer_vertex D C
      hdisjoint.symm hsD hsC hzγ ?_)
    exact not_mem_boundedComplementInterior_of_mem_max_second (C := D) (γ := δ) (δ := γ)
      (by simpa [Finset.union_comm] using hmax)
  · refine Or.inl (boundedComplementInterior_subset_of_outer_vertex C D
      hdisjoint hsC hsD hzδ ?_)
    exact not_mem_boundedComplementInterior_of_mem_max_second (C := C) (γ := γ) (δ := δ) hmax

/-- Every pair in the literal forty-four-level family is nested in at least
one direction. -/
theorem IntermediateLevelCircuitFamily.nested {h : ℤ × ℤ → ℤ}
    {seed : ℤ × ℤ} {r R : ℕ} (F : IntermediateLevelCircuitFamily h seed r R)
    (i j : Fin 44) :
    boundedComplementInterior (agreementCircuitPolygon (F.exactLevel i).1) ⊆
        boundedComplementInterior (agreementCircuitPolygon (F.exactLevel j).1) ∨
      boundedComplementInterior (agreementCircuitPolygon (F.exactLevel j).1) ⊆
        boundedComplementInterior (agreementCircuitPolygon (F.exactLevel i).1) := by
  by_cases hij : i = j
  · subst j
    exact Or.inl (fun _ h => h)
  exact boundedComplementInterior_nested_of_disjoint
    (F.exactLevel i).1 (F.exactLevel j).1 (F.disjoint_pathTrace hij)
    (F.surrounds i) (F.surrounds j)

end SquareIce.DKKLMIntermediateLevelGeometry
