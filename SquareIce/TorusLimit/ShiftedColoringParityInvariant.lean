import SquareIce.Probability.Estimates.IndexTwoInvariantEvents
import SquareIce.TorusLimit.SquareIceNativeColoringTransferM7
import SquareIce.Components.Signs.SpinSigns

set_option warningAsError true
set_option autoImplicit false

/-!
# Colour rotation of events fixed by even-face translations

The other coset of the even-face translation subgroup is represented by one
horizontal step. Global colour addition commutes with every translation and
has order three. The index-two event argument therefore applies to any full
translation zero-one law on the independently shifted proper colouring.
-/

open MeasureTheory Set

namespace SquareIce.TorusLimit.M7

open SquareIce.InfiniteVolume

private def evenFaceSubgroup : AddSubgroup Lattice where
  carrier := {z | EvenFace z}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    intro a b ha hb
    change Even (a.1 + a.2) at ha
    change Even (b.1 + b.2) at hb
    change Even ((a.1 + b.1) + (a.2 + b.2))
    rw [add_add_add_comm]
    exact ha.add hb
  neg_mem' := by
    intro a ha
    change Even (a.1 + a.2) at ha
    change Even (-a.1 + -a.2)
    rw [← neg_add]
    exact ha.neg

private lemma evenFaceSubgroup_coset (z : Lattice) :
    z ∈ evenFaceSubgroup ∨ ∃ w ∈ evenFaceSubgroup, z = (1, 0) + w := by
  rcases Int.even_or_odd (z.1 + z.2) with hz | ⟨k, hk⟩
  · exact Or.inl hz
  · refine Or.inr ⟨z - (1, 0), ⟨k, ?_⟩, ?_⟩
    · change z.1 - 1 + (z.2 - 0) = k + k
      omega
    · abel

/-- Under the full translation zero-one law, adding one global colour fixes
each measurable event invariant under all parity-preserving translations,
up to a null set for the independently shifted law. -/
theorem ae_mem_iff_colorTranslation_one_of_evenFace_invariant
    (π : ProbabilityMeasure Environment)
    (herg : ∀ B : Set ProperColoring, MeasurableSet B →
      (∀ z : Lattice, nativeColorTranslate z ⁻¹' B = B) →
      (shiftedColoringLaw π : Measure ProperColoring) B = 0 ∨
        (shiftedColoringLaw π : Measure ProperColoring) B = 1)
    {A : Set ProperColoring} (hA : MeasurableSet A)
    (hinv : ∀ z : Lattice, EvenFace z → nativeColorTranslate z ⁻¹' A = A) :
    ∀ᵐ c ∂(shiftedColoringLaw π : Measure ProperColoring),
      c ∈ A ↔ colorTranslation 1 c ∈ A := by
  have hadd (g h : Lattice) (c : ProperColoring) :
      nativeColorTranslate (g + h) c = nativeColorTranslate g (nativeColorTranslate h c) := by
    apply Subtype.ext
    funext v
    exact congrArg c.1 (add_assoc v g h).symm
  have hcomm (g : Lattice) (c : ProperColoring) :
      nativeColorTranslate g (colorTranslation 1 c) =
        colorTranslation 1 (nativeColorTranslate g c) := rfl
  have hthree (c : ProperColoring) :
      colorTranslation 1 (colorTranslation 1 (colorTranslation 1 c)) = c := by
    apply Subtype.ext
    funext v
    change c.1 v + 1 + 1 + 1 = c.1 v
    have h : (1 : ZMod 3) + (1 + 1) = 0 := by decide
    rw [add_assoc, add_assoc, h, add_zero]
  exact ae_mem_iff_of_indexTwo_invariant nativeColorTranslate hadd
    evenFaceSubgroup (1, 0) ⟨1, rfl⟩ evenFaceSubgroup_coset
    (measurable_nativeColorTranslate (1, 0)) herg
    (measurePreserving_colorTranslation_shiftedColoringLaw π 1) hcomm hthree hA hinv

end SquareIce.TorusLimit.M7
