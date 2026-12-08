import SquareIce.Components.FrozenFibreNeighbourPinning
import SquareIce.Components.FourTorusEnumeration
import SquareIce.Components.O1FullPlaneConditionalDKKLM
import SquareIce.TorusLimit.FiniteDLRDoubleDefect

set_option autoImplicit false
set_option warningAsError true

/-!
# Why exact neighbour pinning is outside the buffered DKKLM event class

The frozen-fibre counterexample conditions on an exact-height cylinder.  This
module exhibits a second genuine period-four height with exactly the same
full-plane even-spin field, but with a different height at the even face
`(2,2)`.  That face lies in the east crossing rectangle at `x = 0`, `n = 1`;
in particular it fails the `n / 5` exterior-distance test.

Consequently the pinned cylinder is not measurable for the literal
`rectangleExteriorSigma`.  This is a hypothesis exclusion, not a contradiction
with DKKLM (325) or (333).  The same calculation also records the stronger
reason for the exclusion: exact raw heights contain information which even
spins do not determine.  No positive finite-energy estimate is asserted.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment
open SquareIce.Environment.Torus SquareIce.InfiniteVolume
open MeasureTheory Set
open scoped BigOperators ENNReal Classical

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FrozenDefect.NeighbourPinning.BufferFidelity

open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData
open SquareIce.UnpinnedDKKLM.FullPlaneConditional

noncomputable section

/-- A genuine period-four height with the same even spins as the frozen
witness.  All odd representatives are `-1`; the even representative at
`(2,2)` is `0`, rather than the frozen witness's `-4`. -/
def interiorAlternateData : FourData where
  o10 := -1
  o30 := -1
  o01 := -1
  o21 := -1
  o03 := -1
  o23 := -1
  o12 := -1
  o32 := -1
  e00 := 0
  e20 := -2
  e02 := -2
  e22 := 0
  e11 := -2
  e31 := -2
  e13 := -2
  e33 := -2

lemma interiorAlternateData_allCenters : AllCentersValid interiorAlternateData := by
  norm_num [AllCentersValid, centerValid, interiorAlternateData]

lemma interiorAlternateData_valid : Valid interiorAlternateData :=
  valid_of_allCenters _ interiorAlternateData_allCenters

/-- The alternate height on the actual signed zero-winding four-torus. -/
def interiorAlternateHeight : TorusHeight 4 :=
  FourData.height interiorAlternateData interiorAlternateData_valid

@[simp] lemma interiorAlternateHeight_apply (x : Lattice) :
    interiorAlternateHeight.1.1 x = interiorAlternateData.value (vertexMod 4 x) := rfl

/-- The even face used for the exact buffer calculation. -/
def bufferWitnessFace : Lattice := (2, 2)

lemma bufferWitnessFace_even : EvenFace bufferWitnessFace := by
  norm_num [bufferWitnessFace, EvenFace]

lemma interiorAlternateHeight_bufferWitnessFace :
    interiorAlternateHeight.1.1 bufferWitnessFace = 0 := by
  decide +kernel

lemma frozenFourHeight_bufferWitnessFace :
    frozenFourHeight.1.1 bufferWitnessFace = -4 := by
  norm_num [bufferWitnessFace, frozenFourHeight_apply,
    frozenFourFunction, triangleFour, Int.add_emod, Int.emod_eq_of_lt]

/-- The period-four instance of the exact off-orbit frozen-pinning event. -/
def pinnedFrozenFourCylinder : Finset (TorusHeight 4) :=
  exactOffOrbitHeightCylinder pinnedFrozenTarget frozenFourHeight

lemma mem_pinnedFrozenFourCylinder_self :
    frozenFourHeight ∈ pinnedFrozenFourCylinder :=
  mem_exactOffOrbitHeightCylinder_self _ _

/-- Two unequal neighbours make the period-four pinned cylinder a singleton. -/
theorem pinnedFrozenFourCylinder_eq_singleton :
    pinnedFrozenFourCylinder = {frozenFourHeight} := by
  classical
  ext g
  simp only [Finset.mem_singleton]
  constructor
  · intro hg
    have hgoff := mem_exactOffOrbitHeightCylinder.mp hg
    have hne : frozenFourHeight.1.1 (pinnedFrozenTarget + (1, 0)) ≠
        frozenFourHeight.1.1 (pinnedFrozenTarget + (0, 1)) := by
      norm_num [pinnedFrozenTarget, frozenFourHeight_apply, frozenFourFunction,
        triangleFour, Int.add_emod, Int.emod_eq_of_lt]
    have hz : g.1.1 pinnedFrozenTarget = frozenFourHeight.1.1 pinnedFrozenTarget :=
      height_eq_middle_of_two_unequal_neighbours frozenFourHeight.1.2.2 g.1.2.2
        (show Adjacent pinnedFrozenTarget (pinnedFrozenTarget + (1, 0)) from Or.inl rfl)
        (show Adjacent pinnedFrozenTarget (pinnedFrozenTarget + (0, 1)) from
          Or.inr (Or.inr (Or.inl rfl)))
        (hgoff _ (vertexMod_ne_of_adjacent frozenFourHeight (Or.inl rfl)))
        (hgoff _ (vertexMod_ne_of_adjacent frozenFourHeight
          (Or.inr (Or.inr (Or.inl rfl))))) hne
    apply Subtype.ext
    apply Subtype.ext
    funext x
    by_cases hx : vertexMod 4 x = vertexMod 4 pinnedFrozenTarget
    · calc
        g.1.1 x = g.1.1 pinnedFrozenTarget := torusHeight_apply_of_vertexMod_eq 4 hx
        _ = frozenFourHeight.1.1 pinnedFrozenTarget := hz
        _ = frozenFourHeight.1.1 x := (torusHeight_apply_of_vertexMod_eq 4 hx).symm
    · exact hgoff x hx
  · intro hg
    subst g
    exact mem_pinnedFrozenFourCylinder_self

/-- The two actual heights have the same even-spin field at every full-plane
even face, not merely at retained faces or at representatives of one buffer. -/
theorem evenSpin_interiorAlternateHeight (z : Lattice) (hz : EvenFace z) :
    evenSpin interiorAlternateHeight.1.1 z =
      evenSpin frozenFourHeight.1.1 z := by
  unfold evenSpin
  rw [interiorAlternateHeight_apply]
  generalize hvm : vertexMod 4 z = v
  have hf : frozenFourHeight.1.1 z =
      frozenFourHeight.1.1 (planeRepresentative v) :=
    torusHeight_apply_of_vertexMod_eq 4
      (hvm.trans (vertexMod_planeRepresentative v).symm)
  rw [hf]
  fin_cases v <;>
    have hp := FiniteDoubleDefect.evenFace_iff_of_vertexMod_eq hvm <;>
    norm_num at hp <;>
    simp_all +decide [frozenFourHeight_apply, frozenFourFunction,
      triangleFour, planeRepresentative]

/-- Their agreement edges agree as well.  Thus the indistinguishability also
covers the edge datum which DKKLM permits alongside the even spins. -/
theorem agreementDiagonal_interiorAlternateHeight {u v : Lattice}
    (hu : EvenFace u) (hv : EvenFace v) :
    AgreementDiagonal interiorAlternateHeight.1.1 u v ↔
      AgreementDiagonal frozenFourHeight.1.1 u v := by
  unfold AgreementDiagonal
  rw [evenSpin_interiorAlternateHeight u hu, evenSpin_interiorAlternateHeight v hv]

/-- In particular, the alternate and frozen heights cannot be distinguished
by any masked rectangle-exterior even-spin field. -/
theorem rectangleExteriorSpinField_interiorAlternateHeight
    [MeasurableSpace (TorusHeight 4)] (x : Lattice) (n : ℕ) (d : Fin 4) :
    rectangleExteriorSpinField (fun h : TorusHeight 4 => h.1.1) x n d
        interiorAlternateHeight =
      rectangleExteriorSpinField (fun h : TorusHeight 4 => h.1.1) x n d
        frozenFourHeight := by
  funext z
  unfold rectangleExteriorSpinField maskedEvenSpin
  by_cases hz : z ∈ rectangleExteriorSupport x n d
  · rw [if_pos hz, if_pos hz, evenSpin_interiorAlternateHeight z hz.1]
  · rw [if_neg hz, if_neg hz]

/-- A measurable set for a comap sigma field respects every pair of points
with the same observation. -/
theorem mem_iff_mem_of_measurableSet_comap {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] {f : Ω → β} {E : Set Ω}
    (hE : MeasurableSet[MeasurableSpace.comap f inferInstance] E)
    {s t : Ω} (hst : f s = f t) : s ∈ E ↔ t ∈ E := by
  rcases MeasurableSpace.measurableSet_comap.mp hE with ⟨B, _, rfl⟩
  change f s ∈ B ↔ f t ∈ B
  rw [hst]

/-- The corresponding invariance statement for the literal DKKLM rectangle
sigma field used by `ConditionalInput.rectangle`. -/
theorem mem_iff_mem_of_rectangleExteriorSigma {Ω : Type*} [MeasurableSpace Ω]
    {height : Ω → Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4} {E : Set Ω}
    (hE : MeasurableSet[rectangleExteriorSigma height x n d] E)
    {s t : Ω}
    (hst : rectangleExteriorSpinField height x n d s =
      rectangleExteriorSpinField height x n d t) : s ∈ E ↔ t ∈ E := by
  exact mem_iff_mem_of_measurableSet_comap hE hst

/-- The alternate height is outside the exact pinned cylinder: membership
would force its height at `(2,2)` to be `-4`, whereas it is `0`. -/
theorem interiorAlternateHeight_not_mem_pinnedFrozenFourCylinder :
    interiorAlternateHeight ∉ pinnedFrozenFourCylinder := by
  intro hg
  have hv : interiorAlternateHeight.1.1 bufferWitnessFace =
      frozenFourHeight.1.1 bufferWitnessFace :=
    mem_exactOffOrbitHeightCylinder.mp hg bufferWitnessFace (by decide)
  rw [interiorAlternateHeight_bufferWitnessFace,
    frozenFourHeight_bufferWitnessFace] at hv
  norm_num at hv

/-- The counterexample event is not measurable for the exact exterior sigma
field in `ConditionalInput.rectangle`, at this or any other rectangle. -/
theorem not_measurableSet_pinnedFrozenFourCylinder
    [MeasurableSpace (TorusHeight 4)] (x : Lattice) (n : ℕ) (d : Fin 4) :
    ¬ MeasurableSet[rectangleExteriorSigma (fun h : TorusHeight 4 => h.1.1) x n d]
      {h | h ∈ pinnedFrozenFourCylinder} := by
  intro hE
  have hiff := mem_iff_mem_of_rectangleExteriorSigma hE
    (rectangleExteriorSpinField_interiorAlternateHeight x n d)
  exact interiorAlternateHeight_not_mem_pinnedFrozenFourCylinder
    (hiff.mpr mem_pinnedFrozenFourCylinder_self)

/-- `(2,2)` is in the literal east rectangle at `x = 0`, `n = 1`. -/
theorem bufferWitnessFace_mem_crossingRectangle :
    Pick.toReal bufferWitnessFace ∈ crossingRectangle (0 : Lattice) 1 0 := by
  norm_num [bufferWitnessFace, crossingRectangle, crossingRectangleE,
    mem_translatedRectangle, Components.integerToPlane, Pick.toReal]

/-- Its `ℓ∞` distance to that rectangle is zero. -/
theorem bufferWitnessFace_infDist :
    Metric.infDist (Pick.toReal bufferWitnessFace)
      (crossingRectangle (0 : Lattice) 1 0) = 0 :=
  Metric.infDist_zero_of_mem bufferWitnessFace_mem_crossingRectangle

/-- Therefore it fails the actual `n / 5` support condition used to define
`rectangleExteriorSigma`, even though it is an even face. -/
theorem bufferWitnessFace_not_mem_rectangleExteriorSupport :
    bufferWitnessFace ∉ rectangleExteriorSupport (0 : Lattice) 1 0 := by
  intro h
  have hd := h.2
  rw [bufferWitnessFace_infDist] at hd
  norm_num at hd

end

end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FrozenDefect.NeighbourPinning.BufferFidelity
