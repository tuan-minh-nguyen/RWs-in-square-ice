/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.Bands.ActualBandMeasurability
import SquareIce.Components.Geometry.ComponentTranslation
import SquareIce.Components.Geometry.StationarySeparatorCount
import SquareIce.TorusLimit.CheckerboardDualEncounter

set_option autoImplicit false
set_option warningAsError true

/-! # Three infinite branches in the stationary odd-face graph -/

namespace SquareIce.TorusLimit

open MeasureTheory
open Components ComponentTranslation InfiniteVolume

/-- The graph of open odd-face steps determined by the arrow environment,
in the coordinates of the even diagonal lattice. -/
def arrowOddGraph (ω : Environment) : SimpleGraph Lattice :=
  checkerboardDualGraph (fun p => decide (evenSpin (normalizedHeight ω) (evenDiagonalFace p) = 1))

theorem measurableSet_arrowOddGraph_adj (v w : Lattice) :
    MeasurableSet {ω : Environment | (arrowOddGraph ω).Adj v w} := by
  unfold arrowOddGraph
  refine measurableSet_checkerboardDualGraph_adj (fun p => ?_) v w
  exact (measurable_of_countable (fun s : ℤ => decide (signPow (s / 2) = 1))).comp
    (ComponentBandBridge.measurable_normalizedHeight (evenDiagonalFace p))

theorem measurableSet_arrowOddGraph_threeInfiniteBranches (S : Set Lattice) :
    MeasurableSet {ω : Environment | Nonempty (ThreeInfiniteBranches (arrowOddGraph ω) S)} :=
  measurableSet_threeInfiniteBranches arrowOddGraph measurableSet_arrowOddGraph_adj S

private theorem oddDiagonalFace_add_evenDiagonalFace (t v : Lattice) :
    oddDiagonalFace (t + v) = oddDiagonalFace v + evenDiagonalFace t := by
  apply Prod.ext <;>
    simp only [oddDiagonalFace, evenDiagonalFace, Prod.fst_add, Prod.snd_add] <;> omega

/-- Translation by an even diagonal lattice displacement translates the
odd-face graph by that displacement in its own coordinates. -/
def arrowOddGraph_translateIso (ω : Environment) (t : Lattice) :
    arrowOddGraph (translate (evenDiagonalFace t) ω) ≃g arrowOddGraph ω where
  toEquiv := Equiv.addLeft t
  map_rel_iff' := by
    intro v w
    change DualOpenStep
      (fun p => decide (evenSpin (normalizedHeight ω) (evenDiagonalFace p) = 1))
      (t + v) (t + w) ↔ DualOpenStep
      (fun p => decide (evenSpin (normalizedHeight (translate (evenDiagonalFace t) ω))
        (evenDiagonalFace p) = 1)) v w
    rw [dualOpenStep_iff_oddOpenStep_positive, dualOpenStep_iff_oddOpenStep_positive,
      normalizedHeight_translate_as_translatedHeight,
      oddOpenStep_translatedHeight_iff (normalizedHeight_zero ω)
        (normalizedHeight_oneLipschitz ω) (evenFace_evenDiagonalFace t),
      oddDiagonalFace_add_evenDiagonalFace, oddDiagonalFace_add_evenDiagonalFace]

@[simp] theorem arrowOddGraph_translateIso_apply (ω : Environment) (t v : Lattice) :
    arrowOddGraph_translateIso ω t v = t + v := rfl

theorem arrowOddGraph_translate_preimage_threeInfiniteBranches (t : Lattice) (S : Set Lattice) :
    translate (evenDiagonalFace t) ⁻¹'
        {ω : Environment | Nonempty (ThreeInfiniteBranches (arrowOddGraph ω) S)} =
      {ω : Environment | Nonempty (ThreeInfiniteBranches (arrowOddGraph ω) (translateVertices t S))} := by
  ext ω
  let e := arrowOddGraph_translateIso ω t
  have hbij : Set.BijOn e S (translateVertices t S) := by
    refine ⟨?_, e.injective.injOn, ?_⟩
    · intro v hv
      exact ⟨v, hv, add_comm v t⟩
    · rintro v ⟨u, hu, rfl⟩
      exact ⟨u, hu, add_comm t u⟩
  exact ThreeInfiniteBranches.nonempty_iff_of_iso e hbij

/-- A fixed finite set almost surely does not separate three infinite branches
in the odd-face graph of a stationary arrow law. -/
theorem measure_arrowOddGraph_threeInfiniteBranches_eq_zero (π : Measure Environment)
    [IsProbabilityMeasure π] (hstat : ∀ z : Lattice, MeasurePreserving (translate z) π π)
    (S : Finset Lattice) :
    π {ω : Environment | Nonempty (ThreeInfiniteBranches (arrowOddGraph ω) (S : Set Lattice))} = 0 := by
  let event (z : Lattice) :=
    {ω : Environment | Nonempty (ThreeInfiniteBranches (arrowOddGraph ω)
      (translateVertices z (S : Set Lattice)))}
  have hzero : translateVertices 0 (S : Set Lattice) = S := by simp [translateVertices]
  have hmeasure (z : Lattice) : π (event z) = π (event 0) := by
    unfold event
    rw [hzero, ← arrowOddGraph_translate_preimage_threeInfiniteBranches]
    exact (hstat (evenDiagonalFace z)).measure_preimage
      (measurableSet_arrowOddGraph_threeInfiniteBranches S).nullMeasurableSet
  have hz := measure_eq_zero_of_threeInfiniteBranches π arrowOddGraph
    (fun _ _ _ hadj => by
      simpa only [abs_le] using checkerboardDualGraph_adj_coord_le hadj)
    (S : Set Lattice) (finiteCoordinateBound S.finite_toSet)
    (fun v hv => by
      have h := containedInBox_finiteCoordinateBound S.finite_toSet v hv
      exact ⟨abs_le.mp h.1, abs_le.mp h.2⟩)
    event (fun z => measurableSet_arrowOddGraph_threeInfiniteBranches (translateVertices z S))
    (fun x y => hmeasure (2 * x, 2 * y)) (fun _ _ h => h)
  simpa only [event, hzero] using hz

end SquareIce.TorusLimit
