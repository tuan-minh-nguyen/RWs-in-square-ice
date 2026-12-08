import SquareIce.Components.ZeroWindingFibreFiniteEnergy
import SquareIce.Components.TwoTorusFrozenExact

set_option warningAsError true

/-!
# The complete remote-fibre finite-energy estimate on the two-torus

At the non-origin even face of the actual period-two zero-winding carrier,
there are no frozen-minus completions.  That exact finite classification
removes the residual-comparison premise from the general remote-fibre bound.
This is a one-site result on this finite model, not a volume-uniform DKKLM
finite-energy theorem or an ordered-crossing recursion.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume
open scoped BigOperators ENNReal

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.SmallWidth

open SquareIce.CrossingFirstMoment.TwoTorus

noncomputable section

/-- Every remote frozen-minus completion at `twoTarget` belongs to the already
classified empty frozen-minus residual on the two-torus. -/
theorem card_remoteFrozenMinus_twoTarget (C : Finset (TorusHeight 2))
    (h : TorusHeight 2) : (remoteFrozenMinus twoTarget C h).card = 0 := by
  have hs : remoteFrozenMinus twoTarget C h ⊆ frozenMinus (n := 2) twoIndices ∅ () := by
    intro g hg
    have hm := mem_remoteFrozenMinus.mp hg
    apply mem_frozenMinus.mpr
    refine ⟨?_, hm.2.2⟩
    apply mem_frozenCylinder.mpr
    exact ⟨by simp, hm.2.1⟩
  have he : frozenMinus (n := 2) twoIndices ∅ () = ∅ :=
    Finset.card_eq_zero.mp card_frozenMinus_two
  rw [he] at hs
  exact Finset.card_eq_zero.mpr (Finset.subset_empty.mp hs)

/-- The volume-independent comparison holds on every complete remote fibre at
`twoTarget`, with no additional frozen-signature hypothesis. -/
theorem card_remoteFibre_le_two_mul_remotePlus_twoTarget
    (C : Finset (TorusHeight 2)) (hC : OffOrbitEvent twoTarget C)
    (h : TorusHeight 2) :
    (remoteFibre twoTarget C h).card ≤ 2 * (remotePlus twoTarget C h).card := by
  have hb := card_remoteFibre_le_mul_remotePlus (q := 1) (z := twoTarget)
    (C := C) (h := h) (by norm_num) (offOrbitEvent_legalFlip_invariant hC)
  rw [card_remoteFrozenMinus_twoTarget] at hb
  simpa using hb

/-- Unconditional normalized one-spin lower bound on the actual period-two
zero-winding model.  The off-orbit event and its selected nonempty fibre are
unchanged; no `hfrozen` premise remains. -/
theorem one_div_two_le_remotePlusProbability_twoTarget
    (C : Finset (TorusHeight 2)) (hC : OffOrbitEvent twoTarget C)
    (h : TorusHeight 2) (hh : h ∈ C) :
    (1 : ℝ) / 2 ≤ remotePlusProbability twoTarget C h := by
  have hfrozen : (remoteFrozenMinus twoTarget C h).card ≤
      1 * (remoteFrozenPlus twoTarget C h).card := by
    rw [card_remoteFrozenMinus_twoTarget]
    exact Nat.zero_le _
  have hb := inv_succ_le_remotePlusProbability (q := 1)
    (z := ⟨twoTarget, twoTarget_even⟩) (by norm_num) hC hh hfrozen
  norm_num at hb ⊢
  exact hb

end
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.SmallWidth
