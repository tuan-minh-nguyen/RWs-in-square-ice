import SquareIce.Probability.DCKMOBridgeStripLimit
import SquareIce.Probability.DCKMOSlitDomainComparison

/-!
# Comparison of a capped strip trace with the flat boundary

In the domain between the two low side crossings, subtract an even
cap from the height. The realised boundary values are then at most
the checkerboard values zero and one. The exact uniform law with
this trace is bounded above by the flat law for increasing events.
-/

set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory SimpleGraph SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.SignedCrossingSign SquareIce.DCKMOQuadParity SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

private def exactBoundaryHeight_sub_even {A : Type*} (G : SimpleGraph A) (parity : A → ℤ)
    (B : Set A) (ξ : A → ℤ) {c : ℤ} (hc : Even c) :
    ExactBoundaryHeight G parity B ξ ≃ ExactBoundaryHeight G parity B (fun x => ξ x - c) where
  toFun f := ⟨fun x => f.1 x - c, fun x y h => by
    dsimp only
    rw [sub_sub_sub_cancel_right]
    exact f.2.1 x y h, fun x => by
    have he := Int.even_iff.mp hc
    have hx := f.2.2.1 x
    dsimp only
    omega, fun x hx => by
    change f.1 x - c = ξ x - c
    rw [f.2.2.2 x hx]⟩
  invFun f := ⟨fun x => f.1 x + c, fun x y h => by
    dsimp only
    rw [add_sub_add_right_eq_sub]
    exact f.2.1 x y h, fun x => by
    have he := Int.even_iff.mp hc
    have hx := f.2.2.1 x
    dsimp only
    omega, fun x hx => by
    change f.1 x + c = ξ x
    rw [f.2.2.2 x hx]
    exact sub_add_cancel _ _⟩
  left_inv _ := Subtype.ext (funext fun _ => sub_add_cancel _ _)
  right_inv _ := Subtype.ext (funext fun _ => add_sub_cancel_right _ _)

/-- The checkerboard boundary of a generated domain. -/
def flatGeneratedBoundary (V : Set Lattice) : NonnegativeExactBoundary (generatedFaceDomain V) :=
  ⟨generatedFaceBoundary V, fun x => flatFaceHeight x.1, fun x _ => (flatFaceHeight_bounds x.1).1⟩

theorem flatGeneratedBoundary_admissible {V : Set Lattice} {u v : ℤ} {n : ℕ}
    (hD : generatedFaceDomain V ⊆ stripRectangle u v n) :
    Admissible (flatGeneratedBoundary V).data := by
  let f : StripHeights (flatStripReference n) := ⟨flatStripReference n,
    flatStripReference_isHeight n, flatStripReference_parity n, fun _ _ => rfl⟩
  let X := flatGeneratedBoundary V
  have hf := finite_nonempty_generatedFaceTrace_of_stripHeight (flatStripReference_bound n) hD f
  let C := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2) X.B X.ξ
  let _ : Finite C := hf.1
  let fromSigned (g : SignedHom X.data) : C :=
    ⟨g.1.1, fun _ _ h => g.1.2.1 h.1, fun x => by
      change g.1.1 x % 2 = (x.1.1 + x.1.2) % 2
      by_cases hx : SquareIce.RaySpinka.EvenVertex x.1
      · rw [Int.even_iff.mp (g.1.2.2 x hx), Int.even_iff.mp hx]
      · have ho : ¬ Even (x.1.1 + x.1.2) := hx
        rw [Int.odd_iff.mp (odd_height_value_of_oddParityPropagating
          (oddParityPropagating_generatedFaceDomain V) g.1 x hx), Int.odd_iff.mp (Int.not_even_iff_odd.mp ho)],
      (X.signedCondition_data_iff _).mp g.2⟩
  let f₀ : PlanarHeight (generatedFaceDomain V) := ⟨X.ξ,
    (fun {x y} h => (isHeight_iff_adjacent _).mp flatFaceHeight_isHeight x.1 y.1 h),
    fun x hx => Int.even_iff.mpr ((flatFaceHeight_modEq x.1).eq.trans (Int.even_iff.mp hx))⟩
  refine ⟨Finite.of_injective fromSigned ?_, ⟨⟨f₀, (X.signedCondition_data_iff _).mpr (fun _ _ => rfl)⟩⟩⟩
  intro g h he
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun q : C => q.1) he

/-- On a realised strip trace bounded by an even cap, the probability
of an increasing event after subtracting that cap is at most its
probability under the flat boundary on the same domain. -/
theorem cappedStripTrace_mass_le_flat {V : Set Lattice} {u v : ℤ} {n : ℕ}
    (hD : generatedFaceDomain V ⊆ stripRectangle u v n) [Fintype (generatedFaceDomain V)]
    (f : StripHeights (flatStripReference n)) {c : ℤ} (hc : Even c)
    (hcap : ∀ x ∈ generatedFaceBoundary V, f.1 (Set.inclusion
      (hD.trans (stripRectangle_subset_stripFaces u v n)) x) ≤ c)
    (P : (generatedFaceDomain V → ℤ) → Prop)
    (hP : ∀ h g, h ≤ g → P h → P g) :
    let hDS := hD.trans (stripRectangle_subset_stripFaces u v n)
    let ξ := restrictToSubset hDS f.1
    let A := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2) (generatedFaceBoundary V) ξ
    let _ : Finite A := (finite_nonempty_generatedFaceTrace_of_stripHeight (flatStripReference_bound n) hD f).1
    let _ : Nonempty A := (finite_nonempty_generatedFaceTrace_of_stripHeight (flatStripReference_bound n) hD f).2
    let X := flatGeneratedBoundary V
    let _ : Admissible X.data := flatGeneratedBoundary_admissible hD
    finiteUniformMass (fun g : A => P (fun x => g.1 x - c)) ≤
      (planarSignedUniformMeasure X.data).real {g | P g.1.1} := by
  intro hDS ξ A hAf hAn X hX
  let _ : Finite A := hAf
  let _ : Nonempty A := hAn
  let _ : Admissible X.data := hX
  let B := generatedFaceBoundary V
  let G := generatedFaceGraph V
  let p : generatedFaceDomain V → ℤ := fun x => x.1.1 + x.1.2
  let C := ExactBoundaryHeight G p B (fun x => ξ x - c)
  let e : A ≃ C := exactBoundaryHeight_sub_even G p B ξ hc
  let _ : Finite C := Finite.of_equiv A e
  let _ : Nonempty C := Nonempty.map e hAn
  let Q := ExactBoundaryHeight G p B X.ξ
  let eFlat : Q ≃ SignedHom X.data := generatedFaceExactBoundaryEquivSigned X rfl
  let _ : Finite Q := Finite.of_equiv _ eFlat.symm
  let _ : Nonempty Q := Nonempty.map eFlat.symm hX.nonempty
  have hmass : finiteUniformMass (fun g : A => P (fun x => g.1 x - c)) =
      finiteUniformMass (fun g : C => P g.1) := by
    let eP : {g : A // P (fun x => g.1 x - c)} ≃ {g : C // P g.1} :=
      e.subtypeEquiv (fun _ => Iff.rfl)
    unfold finiteUniformMass
    rw [Nat.card_congr e, Nat.card_congr eP]
  rw [hmass, ← generatedFace_exactBoundary_mass_eq_measureReal X rfl P]
  exact exactBoundaryHeight_cbc G p B (fun x => ξ x - c) X.ξ
    (fun x hx => by
      have hh := hcap x hx
      change ξ x ≤ c at hh
      exact (sub_nonpos.mpr hh).trans (X.nonneg x hx)) P hP

end SquareIce.RaySpinka.DCKMOBoundaryPushing
