import SquareIce.Probability.RaySpinkaPlanarFKG

/-!
# Positive signs at the two sources of a bridge

The uniform signed law over an absolute-height profile assigns signs
independently to its free components. Forcing the components of two
positive-profile faces to carry plus signs costs a factor of at most
four, as in DCKMO Lemma 3.7.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaPlanarFKG

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- At least a quarter of the compatible signed heights in an absolute
fibre are positive at both specified positive-profile faces. -/
theorem signedFibre_card_le_four_mul_card_positive_pair {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (x : AbsoluteHom C) (u v : positiveSupport x.1) :
    let H := {h : SignedHom C // absoluteOfSignedHom C h = x}
    Nat.card H ≤ 4 * Nat.card {h : H // 0 < h.1.1.1 u.1 ∧ 0 < h.1.1.1 v.1} := by
  classical
  intro H
  let F := FreeComponent x.1 C.Bpos
  let U := (positiveSupportGraph x.1).connectedComponentMk u
  let V := (positiveSupportGraph x.1).connectedComponentMk v
  let E := {h : H // 0 < h.1.1.1 u.1 ∧ 0 < h.1.1.1 v.1}
  let σ : H ≃ (F → Bool) :=
    (adaptedFiberEquiv C x).trans (boundaryHeightFiberEquiv x.1 C.Bpos (absoluteHom_Bpos_pos x))
  let force (τ : F → Bool) (c : F) := if c.1 = U ∨ c.1 = V then true else τ c
  have hon (τ : F → Bool) (w : positiveSupport x.1)
      (hw : (positiveSupportGraph x.1).connectedComponentMk w = U ∨
        (positiveSupportGraph x.1).connectedComponentMk w = V) :
      0 < (σ.symm (force τ)).1.1.1 w.1 := by
    change 0 < (signedPlanarHeight x.1 (extendBoundarySign (force τ))).1 w.1
    rw [signedPlanarHeight_at_positive, componentSign]
    have hsign : extendBoundarySign (force τ) ((positiveSupportGraph x.1).connectedComponentMk w) = true := by
      by_cases hc : ComponentTouches x.1 C.Bpos ((positiveSupportGraph x.1).connectedComponentMk w)
      · exact extendBoundarySign_of_touches _ hc
      · let c : F := ⟨(positiveSupportGraph x.1).connectedComponentMk w, hc⟩
        rw [show ((positiveSupportGraph x.1).connectedComponentMk w) = c.1 from rfl,
          extendBoundarySign_of_free]
        exact if_pos hw
    rw [hsign, if_pos (rfl : true = true), one_mul]
    exact w.2
  let encode (h : H) : E × Bool × Bool :=
    (⟨σ.symm (force (σ h)), hon (σ h) u (Or.inl rfl), hon (σ h) v (Or.inr rfl)⟩,
      extendBoundarySign (σ h) U, extendBoundarySign (σ h) V)
  have hinj : Function.Injective encode := by
    intro a b h
    apply σ.injective
    funext c
    by_cases hU : c.1 = U
    · have hbit := congrArg (fun q : E × Bool × Bool => q.2.1) h
      change extendBoundarySign (σ a) U = extendBoundarySign (σ b) U at hbit
      rwa [← hU, extendBoundarySign_of_free, extendBoundarySign_of_free] at hbit
    by_cases hV : c.1 = V
    · have hbit := congrArg (fun q : E × Bool × Bool => q.2.2) h
      change extendBoundarySign (σ a) V = extendBoundarySign (σ b) V at hbit
      rwa [← hV, extendBoundarySign_of_free, extendBoundarySign_of_free] at hbit
    have hforced := congrArg (fun q : E × Bool × Bool => σ q.1.1 c) h
    change σ (σ.symm (force (σ a))) c = σ (σ.symm (force (σ b))) c at hforced
    simpa only [Equiv.apply_symm_apply, force, hU, hV, or_self, if_false] using hforced
  have hcard := Nat.card_le_card_of_injective encode hinj
  have hb : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  simpa only [Nat.card_prod, hb, show 2 * 2 = 4 by decide, Nat.mul_comm (Nat.card E) 4] using hcard

end SquareIce.RaySpinka.DCKMOBoundaryPushing
