import SquareIce.Components.FourTorusHorizontalFrozen
import SquareIce.Components.FourTorusVerticalFrozen
import SquareIce.Components.FourTorusLastVerticalFrozen

/-!
# Exact frozen-class cardinalities on the four-torus

This file assembles the three independently checked neighbour-inequality
branches.  The principal statements concern the literal `frozenPlus`,
`frozenMinus`, and `frozenCylinder` finsets at target `(2,0)` with an empty
conditioning cylinder.  No branching, FKG, or all-modulus assertion is made.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume
open scoped BigOperators

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
namespace FourData

noncomputable section

/-- Classical equality is needed only to form unions of the noncomputable
height finsets; all numerical certificates themselves remain kernel-computed. -/
local instance torusHeightFourDecidableEq : DecidableEq (TorusHeight 4) :=
  Classical.decEq _

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

lemma disjoint_horizontal_vertical_frozenPlus :
    Disjoint (frozenPlusBranch HorizontalUnequalBranch)
      (frozenPlusBranch VerticalUnequalBranch) := by
  refine Finset.disjoint_left.mpr ?_
  intro h ha hb
  simp only [frozenPlusBranch, Finset.mem_filter] at ha hb
  exact ha.2 hb.2.1

lemma disjoint_horizontalVertical_last_frozenPlus :
    Disjoint (frozenPlusBranch HorizontalUnequalBranch ∪
      frozenPlusBranch VerticalUnequalBranch)
      (frozenPlusBranch LastVerticalUnequalBranch) := by
  refine Finset.disjoint_left.mpr ?_
  intro h hab hc
  simp only [frozenPlusBranch, Finset.mem_union, Finset.mem_filter] at hab hc
  rcases hab with ha | hb
  · exact ha.2 hc.2.1
  · exact hb.2.2 hc.2.2.1

lemma disjoint_horizontal_vertical_frozenMinus :
    Disjoint (frozenMinusBranch HorizontalUnequalBranch)
      (frozenMinusBranch VerticalUnequalBranch) := by
  refine Finset.disjoint_left.mpr ?_
  intro h ha hb
  simp only [frozenMinusBranch, Finset.mem_filter] at ha hb
  exact ha.2 hb.2.1

lemma disjoint_horizontalVertical_last_frozenMinus :
    Disjoint (frozenMinusBranch HorizontalUnequalBranch ∪
      frozenMinusBranch VerticalUnequalBranch)
      (frozenMinusBranch LastVerticalUnequalBranch) := by
  refine Finset.disjoint_left.mpr ?_
  intro h hab hc
  simp only [frozenMinusBranch, Finset.mem_union, Finset.mem_filter] at hab hc
  rcases hab with ha | hb
  · exact ha.2 hc.2.1
  · exact hb.2.2 hc.2.2.1

/-- The three frozen-plus branches exactly cover the literal frozen-plus class. -/
lemma frozenPlusBranches_union :
    frozenPlusBranch HorizontalUnequalBranch ∪ frozenPlusBranch VerticalUnequalBranch ∪
      frozenPlusBranch LastVerticalUnequalBranch =
        frozenPlus (n := 4) fourIndices ∅ () := by
  ext h
  simp only [Finset.mem_union, frozenPlusBranch, Finset.mem_filter]
  rw [mem_frozenPlus_four_iff_dataOf]
  constructor
  · rintro ((⟨hf, _⟩ | ⟨hf, _⟩) | ⟨hf, _⟩)
    · exact hf
    · exact hf
    · exact hf
  · intro hf
    rcases (not_legalTargetData_iff (dataOf h)).mp hf.1 with ha | hb | hc
    · exact Or.inl (Or.inl ⟨hf, ha⟩)
    · exact Or.inl (Or.inr ⟨hf, hb⟩)
    · exact Or.inr ⟨hf, hc⟩

/-- The three frozen-minus branches exactly cover the literal frozen-minus class. -/
lemma frozenMinusBranches_union :
    frozenMinusBranch HorizontalUnequalBranch ∪ frozenMinusBranch VerticalUnequalBranch ∪
      frozenMinusBranch LastVerticalUnequalBranch =
        frozenMinus (n := 4) fourIndices ∅ () := by
  ext h
  simp only [Finset.mem_union, frozenMinusBranch, Finset.mem_filter]
  rw [mem_frozenMinus_four_iff_dataOf]
  constructor
  · rintro ((⟨hf, _⟩ | ⟨hf, _⟩) | ⟨hf, _⟩)
    · exact hf
    · exact hf
    · exact hf
  · intro hf
    rcases (not_legalTargetData_iff (dataOf h)).mp hf.1 with ha | hb | hc
    · exact Or.inl (Or.inl ⟨hf, ha⟩)
    · exact Or.inl (Or.inr ⟨hf, hb⟩)
    · exact Or.inr ⟨hf, hc⟩

/-- **Literal frozen-plus cardinality** at the target `(2,0)`, empty cylinder. -/
theorem card_frozenPlus_four :
    (frozenPlus (n := 4) fourIndices ∅ ()).card = 466 := by
  rw [← frozenPlusBranches_union,
    Finset.card_union_of_disjoint disjoint_horizontalVertical_last_frozenPlus,
    Finset.card_union_of_disjoint disjoint_horizontal_vertical_frozenPlus,
    card_horizontalFrozenPlus_four, card_verticalFrozenPlus_four,
    card_lastVerticalFrozenPlus_four]

/-- **Literal frozen-minus cardinality** at the target `(2,0)`, empty cylinder. -/
theorem card_frozenMinus_four :
    (frozenMinus (n := 4) fourIndices ∅ ()).card = 68 := by
  rw [← frozenMinusBranches_union,
    Finset.card_union_of_disjoint disjoint_horizontalVertical_last_frozenMinus,
    Finset.card_union_of_disjoint disjoint_horizontal_vertical_frozenMinus,
    card_horizontalFrozenMinus_four, card_verticalFrozenMinus_four,
    card_lastVerticalFrozenMinus_four]

/-- The full frozen residual at this target has exactly 534 configurations. -/
theorem card_frozenCylinder_four :
    (frozenCylinder (n := 4) fourIndices ∅ ()).card = 534 := by
  have h := card_frozenPlus_add_frozenMinus (n := 4) fourIndices ∅ ()
  rw [card_frozenPlus_four, card_frozenMinus_four] at h
  omega

/-- The actual finite ensemble splits into 456 legal and 534 frozen heights. -/
theorem card_emptyPlusSet_four :
    (plusSet (SelectedPlus (n := 4) fourIndices) ∅).card = 990 := by
  have h := card_legal_add_frozen (n := 4) (u := fourIndices) (s := ∅) (i := ())
  rw [card_legalCylinder_four, card_frozenCylinder_four] at h
  simpa using h.symm

end
end FourData
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
