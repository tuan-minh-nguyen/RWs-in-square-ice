import SquareIce.Components.FrozenResidual
import SquareIce.Components.N2CrossingFiniteEnergy

/-!
# Exact frozen/legal residual counts on the actual two-torus

The target is the non-origin even face `(1,1)` and the conditioning cylinder is
empty.  On this torus the right and left neighbours coincide, as do the upper
and lower neighbours.  Legality at the target is therefore exactly equality of
the two odd heights.  Transport through the existing six-height equivalence
gives exact counts for all four legal/frozen sign classes and for the literal
`plusExtension`.  This is a finite residual computation, not a new general
branching or even-spin FKG assertion.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume
open scoped BigOperators

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy

open SquareIce.CrossingFirstMoment.TwoTorus

noncomputable section

/-- The fixed non-origin even target and its empty-cylinder index map. -/
def twoTarget : Lattice := (1, 1)
def twoIndices : Unit → Lattice := fun _ => twoTarget

lemma twoTarget_ne_origin : vertexMod 2 twoTarget ≠ vertexMod 2 0 := by
  decide

lemma twoTarget_even : EvenFace twoTarget := by
  exact ⟨1, by norm_num [twoTarget, EvenFace]⟩

lemma twoIndices_orbitSeparated : OrbitSeparated 2 twoIndices ∅ () := by
  simp [OrbitSeparated]

lemma two_centreAnchor (h : TorusHeight 2) :
    centreAnchor h twoTarget = h.1.1 (0, 1) := by
  apply torusHeight_apply_of_vertexMod_eq 2
  decide

/-- At `(1,1)` on the two-torus the two neighbour values determine every
neighbour of the target orbit. -/
lemma two_neighbour_value (h : TorusHeight 2) {x y : Lattice}
    (hxy : Adjacent x y) (hx : vertexMod 2 x = vertexMod 2 twoTarget) :
    h.1.1 y = h.1.1 (1, 0) ∨ h.1.1 y = h.1.1 (0, 1) := by
  rcases hxy with hxy | hxy | hxy | hxy
  · right
    subst y
    apply torusHeight_apply_of_vertexMod_eq 2
    rw [vertexMod_add, hx]
    decide
  · right
    have hy : y = x - (1, 0) := by rw [hxy]; abel
    rw [hy]
    apply torusHeight_apply_of_vertexMod_eq 2
    rw [vertexMod_sub, hx]
    decide
  · left
    subst y
    apply torusHeight_apply_of_vertexMod_eq 2
    rw [vertexMod_add, hx]
    decide
  · left
    have hy : y = x - (0, 1) := by rw [hxy]; abel
    rw [hy]
    apply torusHeight_apply_of_vertexMod_eq 2
    rw [vertexMod_sub, hx]
    decide

/-- Literal legality is equality of the two odd representative heights. -/
lemma legalCenter_two_iff (h : TorusHeight 2) :
    LegalCenter 2 h twoTarget ↔ h.1.1 (1, 0) = h.1.1 (0, 1) := by
  constructor
  · intro hf
    calc
      h.1.1 (1, 0) = h.1.1 (1, 2) :=
        torusHeight_apply_of_vertexMod_eq 2 (by decide)
      _ = centreAnchor h twoTarget :=
        hf.2 twoTarget (twoTarget + (0, 1))
          (Or.inr (Or.inr (Or.inl rfl))) rfl
      _ = h.1.1 (0, 1) := two_centreAnchor h
  · intro hbc
    refine ⟨twoTarget_ne_origin, ?_⟩
    intro x y hxy hx
    rw [two_centreAnchor]
    rcases two_neighbour_value h hxy hx with hy | hy
    · rw [hy, hbc]
    · exact hy

lemma mem_legalPlus_two_iff (h : TorusHeight 2) :
    h ∈ legalPlus (n := 2) twoIndices ∅ () ↔
      torusHeightTwoEquiv h ∈ ({Pattern.pp0, Pattern.mm0} : Finset Pattern) := by
  obtain ⟨p, rfl⟩ := height_eq_pattern h
  rw [heightTwoEquiv_pattern]
  simp [mem_legalPlus, mem_legalCylinder, mem_plusSet, twoIndices]
  rw [legalCenter_two_iff]
  cases p <;>
    simp [twoTarget, evenSpin, signPow, patternHeight_b, patternHeight_c,
      patternHeight_d, Pattern.b, Pattern.c, Pattern.d]

lemma mem_legalMinus_two_iff (h : TorusHeight 2) :
    h ∈ legalMinus (n := 2) twoIndices ∅ () ↔
      torusHeightTwoEquiv h ∈ ({Pattern.pp2, Pattern.mm2} : Finset Pattern) := by
  obtain ⟨p, rfl⟩ := height_eq_pattern h
  rw [heightTwoEquiv_pattern]
  simp [mem_legalMinus, mem_legalCylinder, mem_plusSet, twoIndices]
  rw [legalCenter_two_iff]
  cases p <;>
    simp [twoTarget, evenSpin, signPow, patternHeight_b, patternHeight_c,
      patternHeight_d, Pattern.b, Pattern.c, Pattern.d]

lemma mem_frozenPlus_two_iff (h : TorusHeight 2) :
    h ∈ frozenPlus (n := 2) twoIndices ∅ () ↔
      torusHeightTwoEquiv h ∈ ({Pattern.pm0, Pattern.mp0} : Finset Pattern) := by
  obtain ⟨p, rfl⟩ := height_eq_pattern h
  rw [heightTwoEquiv_pattern]
  simp [mem_frozenPlus, mem_frozenCylinder, mem_plusSet, twoIndices]
  rw [legalCenter_two_iff]
  cases p <;>
    simp [twoTarget, evenSpin, signPow, patternHeight_b, patternHeight_c,
      patternHeight_d, Pattern.b, Pattern.c, Pattern.d]

lemma mem_frozenMinus_two_iff (h : TorusHeight 2) :
    h ∈ frozenMinus (n := 2) twoIndices ∅ () ↔
      torusHeightTwoEquiv h ∈ (∅ : Finset Pattern) := by
  obtain ⟨p, rfl⟩ := height_eq_pattern h
  rw [heightTwoEquiv_pattern]
  simp [mem_frozenMinus, mem_frozenCylinder, mem_plusSet, twoIndices]
  rw [legalCenter_two_iff]
  cases p <;>
    simp [twoTarget, evenSpin, signPow, patternHeight_b, patternHeight_c,
      patternHeight_d, Pattern.b, Pattern.c, Pattern.d]

lemma mem_legalCylinder_two_iff (h : TorusHeight 2) :
    h ∈ legalCylinder (n := 2) twoIndices ∅ () ↔
      torusHeightTwoEquiv h ∈
        ({Pattern.pp0, Pattern.pp2, Pattern.mm0, Pattern.mm2} : Finset Pattern) := by
  obtain ⟨p, rfl⟩ := height_eq_pattern h
  rw [heightTwoEquiv_pattern]
  simp [mem_legalCylinder, mem_plusSet, twoIndices]
  rw [legalCenter_two_iff]
  cases p <;>
    simp [twoTarget, patternHeight_b, patternHeight_c, Pattern.b, Pattern.c]

lemma mem_plusExtension_two_iff (h : TorusHeight 2) :
    h ∈ plusExtension (n := 2) twoIndices ∅ () ↔
      torusHeightTwoEquiv h ∈
        ({Pattern.pp0, Pattern.mm0, Pattern.pm0, Pattern.mp0} : Finset Pattern) := by
  obtain ⟨p, rfl⟩ := height_eq_pattern h
  rw [heightTwoEquiv_pattern]
  cases p <;>
    simp [plusExtension, SelectedPlus, twoIndices, twoTarget, EvenFace,
      evenSpin, signPow, patternHeight_d, Pattern.d]

/-- The four residual classes transported to explicit finite pattern sets. -/
noncomputable def legalPlusTwoEquiv :
    {h : TorusHeight 2 // h ∈ legalPlus (n := 2) twoIndices ∅ ()} ≃
      {p : Pattern // p ∈ ({Pattern.pp0, Pattern.mm0} : Finset Pattern)} :=
  torusHeightTwoEquiv.subtypeEquiv mem_legalPlus_two_iff

noncomputable def legalMinusTwoEquiv :
    {h : TorusHeight 2 // h ∈ legalMinus (n := 2) twoIndices ∅ ()} ≃
      {p : Pattern // p ∈ ({Pattern.pp2, Pattern.mm2} : Finset Pattern)} :=
  torusHeightTwoEquiv.subtypeEquiv mem_legalMinus_two_iff

noncomputable def frozenPlusTwoEquiv :
    {h : TorusHeight 2 // h ∈ frozenPlus (n := 2) twoIndices ∅ ()} ≃
      {p : Pattern // p ∈ ({Pattern.pm0, Pattern.mp0} : Finset Pattern)} :=
  torusHeightTwoEquiv.subtypeEquiv mem_frozenPlus_two_iff

noncomputable def frozenMinusTwoEquiv :
    {h : TorusHeight 2 // h ∈ frozenMinus (n := 2) twoIndices ∅ ()} ≃
      {p : Pattern // p ∈ (∅ : Finset Pattern)} :=
  torusHeightTwoEquiv.subtypeEquiv mem_frozenMinus_two_iff

noncomputable def legalCylinderTwoEquiv :
    {h : TorusHeight 2 // h ∈ legalCylinder (n := 2) twoIndices ∅ ()} ≃
      {p : Pattern // p ∈
        ({Pattern.pp0, Pattern.pp2, Pattern.mm0, Pattern.mm2} : Finset Pattern)} :=
  torusHeightTwoEquiv.subtypeEquiv mem_legalCylinder_two_iff

noncomputable def plusExtensionTwoEquiv :
    {h : TorusHeight 2 // h ∈ plusExtension (n := 2) twoIndices ∅ ()} ≃
      {p : Pattern // p ∈
        ({Pattern.pp0, Pattern.mm0, Pattern.pm0, Pattern.mp0} : Finset Pattern)} :=
  torusHeightTwoEquiv.subtypeEquiv mem_plusExtension_two_iff

/-- Exact legal-plus count over all six actual torus heights. -/
theorem card_legalPlus_two : (legalPlus (n := 2) twoIndices ∅ ()).card = 2 := by
  rw [← Fintype.card_coe, Fintype.card_congr legalPlusTwoEquiv]
  decide +kernel

/-- Exact legal-minus count over all six actual torus heights. -/
theorem card_legalMinus_two : (legalMinus (n := 2) twoIndices ∅ ()).card = 2 := by
  rw [← Fintype.card_coe, Fintype.card_congr legalMinusTwoEquiv]
  decide +kernel

/-- Exact frozen-plus count over all six actual torus heights. -/
theorem card_frozenPlus_two : (frozenPlus (n := 2) twoIndices ∅ ()).card = 2 := by
  rw [← Fintype.card_coe, Fintype.card_congr frozenPlusTwoEquiv]
  decide +kernel

/-- No frozen-minus height occurs in this case. -/
theorem card_frozenMinus_two : (frozenMinus (n := 2) twoIndices ∅ ()).card = 0 := by
  rw [← Fintype.card_coe, Fintype.card_congr frozenMinusTwoEquiv]
  decide +kernel

/-- The legal cylinder has four elements and is genuinely nonempty. -/
theorem card_legalCylinder_two : (legalCylinder (n := 2) twoIndices ∅ ()).card = 4 := by
  rw [← Fintype.card_coe, Fintype.card_congr legalCylinderTwoEquiv]
  decide +kernel

/-- The literal extension has four elements. -/
theorem card_plusExtension_two : (plusExtension (n := 2) twoIndices ∅ ()).card = 4 := by
  rw [← Fintype.card_coe, Fintype.card_congr plusExtensionTwoEquiv]
  decide +kernel

/-- The requested named comparison, with the two exact residual counts and
nonvacuity retained as separate checked results above. -/
theorem frozenMinus_le_frozenPlus_two :
    (frozenMinus (n := 2) twoIndices ∅ ()).card ≤
      (frozenPlus (n := 2) twoIndices ∅ ()).card := by
  rw [card_frozenMinus_two, card_frozenPlus_two]
  norm_num

/-- The exact residual identity evaluates to `6 + 2 = 2 * 4 + 0`; no use of
`HasPlusBranching` is made. -/
theorem card_cylinder_eq_two :
    (plusSet (SelectedPlus (n := 2) twoIndices) ∅).card = 6 := by
  have h := card_cylinder_add_frozenPlus (n := 2) (u := twoIndices)
    (s := ∅) (i := ()) twoIndices_orbitSeparated twoTarget_even
  rw [card_frozenPlus_two, card_plusExtension_two, card_frozenMinus_two] at h
  omega

end
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
