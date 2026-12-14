import SquareIce.DCKMO.Comparison.SublevelObservation
import SquareIce.SixVertex.Cylinder.DomainProduct

/-!
# Conditioning on the observed low components in cylinder slices

The observation in DCKMO, Lemma 4.4, records the reached vertices and
their neighbours. After the observation in any collection of slices,
the conditional cylinder ensemble is exactly the ensemble with those
heights added to the fixed exterior.
-/

set_option autoImplicit false
set_option warningAsError true

open Finset
open SquareIce.Environment.Torus.SixVertexRowTrace
open scoped Classical

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- Further low-component observations fix exactly the values they record.
The remaining heights have the uniform cylinder law with those values
added to the exterior trace. -/
theorem conditionedCylinderHeights_filter_sublevelObservations {ι : Type*} {N m k : ℕ}
    (a t : ℤ) (D : Finset (Fin (N + 1) × Fin (m + 1)))
    (slices : ι → Finset (Fin (N + 1) × Fin (m + 1))) (starts : ∀ j, Set (slices j))
    {ξ η : Fin (N + 1) → Fin (m + 1) → ℤ} (hη : η ∈ conditionedCylinderHeights N m k a D ξ) :
    let observed (j : ι) := sublevelObservation (cylinderFaceGraph (slices j)) (starts j)
      (fun x => η x.1.1 x.1.2) t
    let E := D.filter (fun v => ¬ ∃ (j : ι) (x : slices j), x.1 = v ∧ x ∈ observed j)
    (conditionedCylinderHeights N m k a D ξ).filter (fun f => ∀ j,
      sublevelObservationValues (cylinderFaceGraph (slices j)) (starts j)
        (fun x => f x.1.1 x.1.2) t =
      sublevelObservationValues (cylinderFaceGraph (slices j)) (starts j)
        (fun x => η x.1.1 x.1.2) t) =
      conditionedCylinderHeights N m k a E η := by
  intro observed E
  rw [← conditionedCylinderHeights_filter_eq_of_subset a (Finset.filter_subset _ _) hη]
  apply Finset.filter_congr
  intro f hf
  constructor
  · intro h v hv
    by_cases hD : v ∈ D
    · obtain ⟨j, x, rfl, hx⟩ : ∃ (j : ι) (x : slices j), x.1 = v ∧ x ∈ observed j := by
        by_contra hno
        exact hv (Finset.mem_filter.mpr ⟨hD, hno⟩)
      exact (sublevelObservationValues_eq_iff.mp (h j)) x hx
    · have hfix := (Finset.mem_filter.mp (show f ∈ (cylinderHeightFinset N m k a).filter _ from hf)).2
      have hfixη := (Finset.mem_filter.mp (show η ∈ (cylinderHeightFinset N m k a).filter _ from hη)).2
      exact (hfix _ hD).trans (hfixη _ hD).symm
  · intro h j
    apply sublevelObservationValues_eq_iff.mpr
    intro x hx
    exact h x.1 (fun hm => (Finset.mem_filter.mp hm).2 ⟨j, x, rfl, hx⟩)

/-- Average the lower bound for the joint low crossings over the observations
that determine the ridge event, as in DCKMO (4.5). On each observed fibre,
the cylinder FKG inequality combines the individual lower bounds. -/
theorem conditionedCylinderHeights_antitone_count_lower_after_observations
    {ι κ : Type*} {N m k : ℕ} (hhalf : 2 * k = N + 1) (a t : ℤ)
    (D : Finset (Fin (N + 1) × Fin (m + 1)))
    (slices : ι → Finset (Fin (N + 1) × Fin (m + 1))) (starts : ∀ j, Set (slices j))
    (ξ : Fin (N + 1) → Fin (m + 1) → ℤ)
    (J : Finset κ) (ridge : (Fin (N + 1) → Fin (m + 1) → ℤ) → Prop)
    (fence : κ → (Fin (N + 1) → Fin (m + 1) → ℤ) → Prop) (hfence : ∀ j, Antitone (fence j))
    {q : ℝ} (hq : 0 ≤ q) :
    let C := conditionedCylinderHeights N m k a D ξ
    let observe (f : Fin (N + 1) → Fin (m + 1) → ℤ) (j : ι) :=
      sublevelObservationValues (cylinderFaceGraph (slices j)) (starts j) (fun x => f x.1.1 x.1.2) t
    (∀ η ∈ C.filter ridge, ∀ f ∈ C, observe f = observe η → ridge f) →
    (∀ η ∈ C.filter ridge, ∀ j ∈ J, let E := C.filter (fun f => observe f = observe η)
      q * (E.card : ℝ) ≤ ((E.filter (fence j)).card : ℝ)) →
    q ^ J.card * ((C.filter ridge).card : ℝ) ≤
      ((C.filter (fun f => ridge f ∧ ∀ j ∈ J, fence j f)).card : ℝ) := by
  classical
  intro C observe hridge hlocal
  let A := C.filter ridge
  let B := C.filter (fun f => ridge f ∧ ∀ j ∈ J, fence j f)
  let I := A.image observe
  have hAc := Finset.card_eq_sum_card_image observe A
  have hBc : B.card = ∑ i ∈ I, (B.filter fun f => observe f = i).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro f hf
    have hf' := Finset.mem_filter.mp hf
    exact Finset.mem_image_of_mem observe (Finset.mem_filter.mpr ⟨hf'.1, hf'.2.1⟩ : f ∈ A)
  have hbound (i) (hi : i ∈ I) :
      q ^ J.card * ((A.filter fun f => observe f = i).card : ℝ) ≤
        ((B.filter fun f => observe f = i).card : ℝ) := by
    obtain ⟨η, hηA, rfl⟩ := Finset.mem_image.mp hi
    let E := C.filter (fun f => observe f = observe η)
    have hη := Finset.mem_filter.mp hηA
    have hA : (A.filter fun f => observe f = observe η) = E := by
      ext f
      simp only [A, E, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hridge η hηA f h.1 h.2⟩, h.2⟩⟩
    have hB : (B.filter fun f => observe f = observe η) = E.filter (fun f => ∀ j ∈ J, fence j f) := by
      ext f
      simp only [B, E, Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.2⟩,
        fun h => ⟨⟨h.1.1, hridge η hηA f h.1.1 h.1.2, h.2⟩, h.1.2⟩⟩
    let D' := D.filter fun v => ¬ ∃ (j : ι) (x : slices j), x.1 = v ∧
      x ∈ sublevelObservation (cylinderFaceGraph (slices j)) (starts j) (fun x => η x.1.1 x.1.2) t
    have hE : E = conditionedCylinderHeights N m k a D' η := by
      change (C.filter fun f => observe f = observe η) = _
      rw [← conditionedCylinderHeights_filter_sublevelObservations a t D slices starts hη.1]
      exact Finset.filter_congr (fun _ _ => ⟨fun h j => congrFun h j, fun h => funext h⟩)
    have hηvalid := (Finset.mem_filter.mp (show η ∈ (cylinderHeightFinset N m k a).filter _ from hη.1)).1
    have hqE : ∀ j ∈ J, q * ((conditionedCylinderHeights N m k a D' η).card : ℝ) ≤
        (((conditionedCylinderHeights N m k a D' η).filter (fence j)).card : ℝ) := by
      rw [← hE]
      exact hlocal η hηA
    rw [hA, hB, hE]
    exact conditionedCylinderHeights_antitone_card_lower hhalf a D' hηvalid J fence hfence hq hqE
  change q ^ J.card * (A.card : ℝ) ≤ (B.card : ℝ)
  rw [hAc, hBc, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum hbound

end SquareIce.RaySpinka.DCKMOBoundaryPushing
