import SquareIce.Components.ContinuousSquareAnnulus
import PicksTheorem.Defs

set_option warningAsError true

namespace SquareIce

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

/-- The bounded-side Jordan interior of a polygon: off its boundary, the whole
complementary connected component is bounded. -/
def boundedComplementInterior (P : Pick.LatticePolygon) : Set (ℝ × ℝ) :=
  {q | q ∉ P.boundary ∧ Bornology.IsBounded (connectedComponentIn P.boundaryᶜ q)}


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
