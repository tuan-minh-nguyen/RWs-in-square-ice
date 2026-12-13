import SquareIce.Components.Annuli.ContinuousSquareAnnulus
import PicksTheorem.Defs
import Mathlib.Analysis.Normed.Module.Convex
import SquareIce.Components.Geometry.CircuitGeometry

set_option warningAsError true

namespace SquareIce

open Components Metric Set

/-- Embed a nonempty integer-vertex list as a cyclic lattice polygon. -/
def closedListPolygon (γ : List (ℤ × ℤ)) (hγ : 0 < γ.length) : Pick.LatticePolygon := by
  letI : NeZero γ.length := ⟨Nat.ne_of_gt hγ⟩
  exact
    { n := γ.length
      pos := hγ
      vert := fun i => γ.get ⟨i.val, i.val_lt⟩ }

lemma closedListPolygon_vert (γ : List (ℤ × ℤ)) (hγ : 0 < γ.length)
    [NeZero γ.length] (i : ZMod γ.length) :
    (closedListPolygon γ hγ).vert i = γ.get ⟨i.val, i.val_lt⟩ := by
  rfl

/-- The embedded polygon of an actual circuit, without the repeated closing vertex. -/
def agreementCircuitPolygon {h : ℤ × ℤ → ℤ} {κ : ℤ} {γ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) : Pick.LatticePolygon :=
  closedListPolygon γ.dropLast (by
    rw [List.length_dropLast]
    have := C.2.2.2
    omega)

lemma agreementCircuitPolygon_n {h : ℤ × ℤ → ℤ} {κ : ℤ} {γ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) :
    (agreementCircuitPolygon C).n = γ.dropLast.length := by
  rfl

lemma agreementCircuitPolygon_vert {h : ℤ × ℤ → ℤ} {κ : ℤ} {γ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) [NeZero γ.dropLast.length]
    (i : ZMod γ.dropLast.length) :
    (agreementCircuitPolygon C).vert i = γ.dropLast.get ⟨i.val, i.val_lt⟩ := by
  rfl

lemma circuit_first_eq_last {h : ℤ × ℤ → ℤ} {κ : ℤ} {γ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) :
    γ[0]'(by have := C.2.2.2; omega) =
      γ[γ.length - 1]'(by have := C.2.2.2; omega) := by
  have hne : γ ≠ [] := by intro h; have := C.2.2.2; simp [h] at this
  have hh := C.2.1
  rw [List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne] at hh
  simpa only [List.head_eq_getElem_zero hne, List.getLast_eq_getElem hne] using
    Option.some.inj hh

lemma agreementCircuitPolygon_vert_succ_of_lt {h : ℤ × ℤ → ℤ} {κ : ℤ}
    {γ : List (ℤ × ℤ)} (C : SignedAgreementCircuit h κ γ)
    [NeZero γ.dropLast.length]
    (i : ZMod γ.dropLast.length) (hi : i.val + 1 < γ.dropLast.length) :
    (agreementCircuitPolygon C).vert (i + (1 : ZMod γ.dropLast.length)) =
      γ.dropLast.get ⟨i.val + 1, hi⟩ := by
  rw [agreementCircuitPolygon_vert]
  congr 1
  apply Fin.ext
  calc
    (i + (1 : ZMod γ.dropLast.length)).val = i.val + (1 : ZMod γ.dropLast.length).val :=
      ZMod.val_add_of_lt (by simpa only [ZMod.val_one'' (by
        have := C.2.2.2
        simp only [List.length_dropLast]
        omega : γ.dropLast.length ≠ 1)] using hi)
    _ = i.val + 1 := by rw [ZMod.val_one'' (by
      have := C.2.2.2
      simp only [List.length_dropLast]
      omega : γ.dropLast.length ≠ 1)]

lemma agreementCircuitPolygon_cyclic_agreement {h : ℤ × ℤ → ℤ} {κ : ℤ}
    {γ : List (ℤ × ℤ)} (C : SignedAgreementCircuit h κ γ)
    (i : ZMod γ.dropLast.length) :
    AgreementDiagonal h ((agreementCircuitPolygon C).vert i)
      ((agreementCircuitPolygon C).vert (i + (1 : ZMod γ.dropLast.length))) := by
  let _ : NeZero γ.dropLast.length := ⟨by
    simp only [List.length_dropLast, ne_eq]
    have := C.2.2.2
    omega⟩
  by_cases hi : i.val + 1 < γ.dropLast.length
  · have hk : i.val + 1 < γ.length := by
      simp only [List.length_dropLast] at hi
      omega
    have hc := List.isChain_iff_getElem.mp C.path.2 i.val hk
    rw [agreementCircuitPolygon_vert C i, agreementCircuitPolygon_vert_succ_of_lt C i hi]
    simpa only [List.get_eq_getElem, List.getElem_dropLast] using hc
  · have hlast : i.val + 1 = γ.dropLast.length := by
      have := i.val_lt
      omega
    have hnext : (i + (1 : ZMod γ.dropLast.length)).val = 0 := by
      rw [ZMod.val_add, ZMod.val_one'' (by
        have := C.2.2.2
        simp only [List.length_dropLast]
        omega : γ.dropLast.length ≠ 1), hlast, Nat.mod_self]
    have hzero : i + (1 : ZMod γ.dropLast.length) = 0 := (ZMod.val_eq_zero _).mp hnext
    have hk : γ.length - 2 + 1 < γ.length := by have := C.2.2.2; omega
    have hc := List.isChain_iff_getElem.mp C.path.2 (γ.length - 2) hk
    rw [hzero]
    rw [agreementCircuitPolygon_vert C i, agreementCircuitPolygon_vert C 0]
    simp only [List.get_eq_getElem, ZMod.val_zero, List.getElem_dropLast]
    have hi0 : i.val = γ.length - 2 := by
      simp only [List.length_dropLast] at hlast
      omega
    simp only [hi0]
    convert hc using 1
    have hlen : γ.length - 2 + 1 = γ.length - 1 := by have := C.2.2.2; omega
    simpa only [hlen] using circuit_first_eq_last C

/-- The bounded-side Jordan interior of a polygon: off its boundary, the whole
complementary connected component is bounded. -/
def boundedComplementInterior (P : Pick.LatticePolygon) : Set (ℝ × ℝ) :=
  {q | q ∉ P.boundary ∧ Bornology.IsBounded (connectedComponentIn P.boundaryᶜ q)}


/-- A closed ball inside the open inner radius of the annulus belongs to
the bounded complementary component of the polygon. -/
theorem closedBall_subset_boundedComplementInterior_of_annulus
    {P : Pick.LatticePolygon} {center : ℝ × ℝ} {s r R : ℝ}
    (hann : P.boundary ⊆ realSquareAnnulus center r R)
    (hin : center ∈ boundedComplementInterior P) (hs : 0 ≤ s) (hsr : s ≤ r) :
    closedBall center s ⊆ boundedComplementInterior P := by
  have hsub : closedBall center s ⊆ P.boundaryᶜ := by
    intro p hp hb
    have hlt : r < dist p center := (hann hb).1
    exact (not_lt_of_ge ((mem_closedBall.mp hp).trans hsr)) hlt
  have hcc := (convex_closedBall center s).isPreconnected.subset_connectedComponentIn
    (mem_closedBall_self hs) hsub
  intro q hq
  refine ⟨hsub hq, ?_⟩
  rw [← connectedComponentIn_eq (hcc hq)]
  exact hin.2

/-- The actual polygon trace has the prescribed annular support precisely
when its vertices and the nearest point on each edge have that support. -/
theorem diagonal_polygon_boundary_subset_realSquareAnnulus_iff
    (P : Pick.LatticePolygon) (x : ℝ × ℝ) (r R : ℝ)
    (h₁ : ∀ i, let d := (P.vert (i + 1)).1 - (P.vert i).1; d = 1 ∨ d = -1)
    (h₂ : ∀ i, let d := (P.vert (i + 1)).2 - (P.vert i).2; d = 1 ∨ d = -1) :
    P.boundary ⊆ realSquareAnnulus x r R ↔
      (∀ i, Pick.toReal (P.vert i) ∈ realSquareAnnulus x r R) ∧
      (∀ i, let u := Pick.toReal (P.vert i)
            let v := Pick.toReal (P.vert (i + 1))
            AffineMap.lineMap u v (diagonalAnnulusMinParameter x u v) ∈
              realSquareAnnulus x r R) := by
  have hedge (i : ZMod P.n) :
      P.edgeSeg i ⊆ realSquareAnnulus x r R ↔
        Pick.toReal (P.vert i) ∈ realSquareAnnulus x r R ∧
        Pick.toReal (P.vert (i + 1)) ∈ realSquareAnnulus x r R ∧
        (let u := Pick.toReal (P.vert i)
         let v := Pick.toReal (P.vert (i + 1))
         AffineMap.lineMap u v (diagonalAnnulusMinParameter x u v) ∈
           realSquareAnnulus x r R) := by
    apply diagonal_segment_subset_realSquareAnnulus_iff
    · rcases h₁ i with h | h
      · left
        change ((P.vert (i + 1)).1 : ℝ) - ((P.vert i).1 : ℝ) = 1
        exact_mod_cast h
      · right
        change ((P.vert (i + 1)).1 : ℝ) - ((P.vert i).1 : ℝ) = -1
        exact_mod_cast h
    · rcases h₂ i with h | h
      · left
        change ((P.vert (i + 1)).2 : ℝ) - ((P.vert i).2 : ℝ) = 1
        exact_mod_cast h
      · right
        change ((P.vert (i + 1)).2 : ℝ) - ((P.vert i).2 : ℝ) = -1
        exact_mod_cast h
  rw [Pick.LatticePolygon.boundary, Set.iUnion_subset_iff]
  constructor
  · intro h
    exact ⟨fun i => ((hedge i).mp (h i)).1, fun i => ((hedge i).mp (h i)).2.2⟩
  · rintro ⟨hv, hp⟩ i
    exact (hedge i).mpr ⟨hv i, hv (i + 1), hp i⟩

end SquareIce
