import SquareIce.Probability.DCKMOBoundaryPushing

/-!
# Transport of exact signed height laws

A bijection preserving edges, parity, and the prescribed boundary
values transports the compatible heights by composition.
-/

set_option autoImplicit false
set_option warningAsError true

open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka SquareIce.RaySpinkaPlanarFKG SquareIce.RaySpinkaGeneralHeight

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing.GeneratedApplication

/-- Transport exact-boundary native homs across an equivalence of face
subtypes which preserves lattice adjacency, parity and the boundary data. -/
def signedHomTransport {D E : Set Lattice} (e : D ≃ E)
    (X : NonnegativeExactBoundary D) (Y : NonnegativeExactBoundary E)
    (hadj : ∀ v w, ColoringAdjacent v.1 w.1 ↔ ColoringAdjacent (e v).1 (e w).1)
    (heven : ∀ v, EvenVertex v.1 ↔ EvenVertex (e v).1)
    (hB : ∀ v, v ∈ X.B ↔ e v ∈ Y.B) (hξ : ∀ v, X.ξ v = Y.ξ (e v)) :
    SignedHom X.data ≃ SignedHom Y.data where
  toFun g := by
    have hadj' : ∀ w z : E, ColoringAdjacent w.1 z.1 →
        ColoringAdjacent (e.symm w).1 (e.symm z).1 := by
      intro w z hwz
      apply (hadj (e.symm w) (e.symm z)).2
      simpa using hwz
    have heven' : ∀ w : E, EvenVertex w.1 → EvenVertex (e.symm w).1 := by
      intro w hw
      apply (heven (e.symm w)).2
      simpa using hw
    refine ⟨⟨fun w => g.1.1 (e.symm w), ⟨?_, ?_⟩⟩, (Y.signedCondition_data_iff _).2 ?_⟩
    · intro w z hwz
      exact g.1.2.1 (hadj' w z hwz)
    · intro w hw
      exact g.1.2.2 _ (heven' w hw)
    · intro w hw
      have hb : e.symm w ∈ X.B := by
        apply (hB (e.symm w)).2
        simpa using hw
      calc
        g.1.1 (e.symm w) = X.ξ (e.symm w) := ((X.signedCondition_data_iff _).1 g.2) _ hb
        _ = Y.ξ (e (e.symm w)) := hξ _
        _ = Y.ξ w := by simp
  invFun g := by
    refine ⟨⟨fun v => g.1.1 (e v), ⟨?_, ?_⟩⟩, (X.signedCondition_data_iff _).2 ?_⟩
    · intro v w hvw
      exact g.1.2.1 ((hadj v w).1 hvw)
    · intro v hv
      exact g.1.2.2 _ ((heven v).1 hv)
    · intro v hv
      calc
        g.1.1 (e v) = Y.ξ (e v) := ((Y.signedCondition_data_iff _).1 g.2) _ ((hB v).1 hv)
        _ = X.ξ v := (hξ v).symm
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    simp
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    funext w
    simp

@[simp] theorem signedHomTransport_apply {D E : Set Lattice} (e : D ≃ E)
    (X : NonnegativeExactBoundary D) (Y : NonnegativeExactBoundary E)
    (hadj : ∀ v w, ColoringAdjacent v.1 w.1 ↔ ColoringAdjacent (e v).1 (e w).1)
    (heven : ∀ v, EvenVertex v.1 ↔ EvenVertex (e v).1)
    (hB : ∀ v, v ∈ X.B ↔ e v ∈ Y.B) (hξ : ∀ v, X.ξ v = Y.ξ (e v))
    (g : SignedHom X.data) (v : D) :
    (signedHomTransport e X Y hadj heven hB hξ g).1.1 (e v) = g.1.1 v := by
  simp [signedHomTransport]

end SquareIce.RaySpinka.DCKMOBoundaryPushing.GeneratedApplication
