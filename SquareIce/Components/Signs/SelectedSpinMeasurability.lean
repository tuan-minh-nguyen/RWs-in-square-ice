import SquareIce.Components.Signs.CoherentComponentSigns

/-!
# Measurable dependence on the selected spins

An even-face spin field observed in the square-ice model has a measurable
representative. Its height is 0 or 2 on even faces and 1 on odd faces.
-/

open MeasureTheory Classical

namespace SquareIce.ComponentBandBridge.CompatibleO1

open Components InfiniteVolume

noncomputable section

private def evenRepresentativeHeight (s : SelectedFaceIndex → ℤ) (x : Lattice) : ℤ :=
  if hx : EvenFace x then if s ⟨x, hx⟩ = 1 then 0 else 2 else 1

private lemma oneLipschitz_evenRepresentativeHeight (s : SelectedFaceIndex → ℤ) :
    OneLipschitz (evenRepresentativeHeight s) := by
  intro x y hxy
  by_cases hx : EvenFace x
  · have hy := not_evenFace_of_oddFace (oddFace_of_even_adjacent hxy hx)
    simp only [evenRepresentativeHeight, dif_pos hx, dif_neg hy]
    split <;> norm_num
  · have hxo := (evenFace_or_oddFace x).resolve_left hx
    have hy := evenFace_of_odd_adjacent (adjacent_symm hxy) hxo
    simp only [evenRepresentativeHeight, dif_neg hx, dif_pos hy]
    split <;> norm_num

private def selectedFieldRepresentative (s : SelectedFaceIndex → ℤ) : Environment :=
  arrowOfHeight (evenRepresentativeHeight s) (oneLipschitz_evenRepresentativeHeight s)

private lemma measurable_evenRepresentativeHeight (x : Lattice) :
    Measurable (fun s => evenRepresentativeHeight s x) := by
  by_cases hx : EvenFace x
  · simp only [evenRepresentativeHeight, dif_pos hx]
    exact Measurable.ite ((measurable_pi_apply (⟨x, hx⟩ : SelectedFaceIndex)) (measurableSet_singleton 1))
      measurable_const measurable_const
  · simp only [evenRepresentativeHeight, dif_neg hx]
    exact measurable_const

private lemma measurable_selectedFieldRepresentative : Measurable selectedFieldRepresentative := by
  apply measurable_toEnvironment
  intro i x
  fin_cases i
  · exact (measurable_evenRepresentativeHeight x).sub
      (measurable_evenRepresentativeHeight (x - (0, 1)))
  · exact (measurable_evenRepresentativeHeight (x - (1, 0))).sub
      (measurable_evenRepresentativeHeight x)

private lemma selectedField_selectedFieldRepresentative (ω : Environment) :
    selectedField (selectedFieldRepresentative (selectedField ω)) = selectedField ω := by
  have h₀ : evenRepresentativeHeight (selectedField ω) 0 = 0 := by
    have h₀e : EvenFace (0 : Lattice) := by simp [EvenFace]
    simp [evenRepresentativeHeight, h₀e, selectedField, evenSpin]
  have hheight : evenRepresentativeHeight (selectedField ω) =
      normalizedHeight (selectedFieldRepresentative (selectedField ω)) :=
    normalizedHeight_unique h₀
      (arrowOfHeight_rep _ (oneLipschitz_evenRepresentativeHeight (selectedField ω)))
  funext u
  change evenSpin (normalizedHeight (selectedFieldRepresentative (selectedField ω))) u.1 =
    evenSpin (normalizedHeight ω) u.1
  rw [← hheight]
  change evenSpin (evenRepresentativeHeight (selectedField ω)) u.1 = selectedField ω u
  have hor : selectedField ω u = 1 ∨ selectedField ω u = -1 := evenSpin_eq_or _ _
  rcases hor with h | h <;> norm_num [evenSpin, evenRepresentativeHeight, u.2, h, signPow]

/-- A measurable function constant on the fibres of the selected spin
observation is measurable with respect to that observation. -/
theorem measurable_of_const_on_selectedField {α : Type*} [MeasurableSpace α]
    {f : Environment → α} (hf : Measurable f)
    (h : ∀ ⦃ω η⦄, selectedField ω = selectedField η → f ω = f η) :
    Measurable[selectedGeometrySigma] f := by
  have heq : f = (f ∘ selectedFieldRepresentative) ∘ selectedField := by
    funext ω
    exact h (selectedField_selectedFieldRepresentative ω).symm
  rw [heq]
  exact (hf.comp measurable_selectedFieldRepresentative).comp (comap_measurable selectedField)

namespace FullPlaneSignLaw

open E3Integrity

/-- The finiteness of a marked component is measurable from the selected
even spins. -/
theorem measurableSet_selectedFiniteComponent (i : OddFaceIndex) :
    MeasurableSet[selectedGeometrySigma] {ω | FiniteComponentAt i.1 ω} := by
  let f (ω : Environment) : ℝ := if FiniteComponentAt i.1 ω then 1 else 0
  have hf : Measurable f := Measurable.ite (measurableSet_finiteComponentAt i.1)
    measurable_const measurable_const
  have hfm := measurable_of_const_on_selectedField hf (fun ω η h => by
    simp only [f, finiteComponentAt_iff_of_selectedField_eq h i.1])
  have he : f ⁻¹' {1} = {ω | FiniteComponentAt i.1 ω} := by
    ext ω
    by_cases h : FiniteComponentAt i.1 ω <;> simp [f, h]
  rw [← he]
  exact hfm (measurableSet_singleton 1)

end FullPlaneSignLaw

end

end SquareIce.ComponentBandBridge.CompatibleO1
