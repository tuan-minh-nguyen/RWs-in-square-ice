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
open SimpleGraph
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

section Superlevel

variable {N m k : ℕ}

private abbrev Face (N m : ℕ) := Fin (N + 1) × Fin (m + 1)

/-- The exact observation from the starting faces along paths with
height strictly above the cap. We also record their neighbours. -/
noncomputable def cylinderSuperlevelObservation (D : Finset (Face N m)) (starts : Set D)
    (cap : ℤ) (f : Fin (N + 1) → Fin (m + 1) → ℤ) : D → Option ℤ :=
  sublevelObservationValues (cylinderFaceGraph D) starts (fun x => -f x.1.1 x.1.2) (-cap - 1)

/-- The cylinder faces left free after observing the high paths from
the starting faces and their neighbours. -/
noncomputable def cylinderSuperlevelInterior (D : Finset (Face N m)) (starts : Set D)
    (cap : ℤ) (f : Fin (N + 1) → Fin (m + 1) → ℤ) : Finset (Face N m) :=
  D.filter (fun v => ¬ ∃ x : D, x.1 = v ∧
    x ∈ sublevelObservation (cylinderFaceGraph D) starts (fun x => -f x.1.1 x.1.2) (-cap - 1))

theorem cylinderSuperlevelInterior_subset (D : Finset (Face N m)) (starts : Set D)
    (cap : ℤ) (f : Fin (N + 1) → Fin (m + 1) → ℤ) :
    cylinderSuperlevelInterior D starts cap f ⊆ D := Finset.filter_subset _ _

private theorem mem_cylinderSuperlevelInterior_iff {D : Finset (Face N m)} {starts : Set D}
    {cap : ℤ} {f : Fin (N + 1) → Fin (m + 1) → ℤ} (x : D) :
    x.1 ∈ cylinderSuperlevelInterior D starts cap f ↔
      x ∉ sublevelObservation (cylinderFaceGraph D) starts (fun x => -f x.1.1 x.1.2) (-cap - 1) := by
  rw [cylinderSuperlevelInterior, Finset.mem_filter]
  exact ⟨fun h hx => h.2 ⟨x, rfl, hx⟩, fun h => ⟨x.2, by
    rintro ⟨y, hy, hobs⟩
    exact h (Subtype.ext hy ▸ hobs)⟩⟩

theorem not_mem_cylinderSuperlevelInterior_of_start {D : Finset (Face N m)} {starts : Set D}
    {cap : ℤ} {f : Fin (N + 1) → Fin (m + 1) → ℤ} {x : D} (hx : x ∈ starts) :
    x.1 ∉ cylinderSuperlevelInterior D starts cap f := fun h =>
  (mem_cylinderSuperlevelInterior_iff x).mp h (Or.inl (Or.inl hx))

/-- A face is reached by a path above the cap exactly when it is
observed at a height above the cap. -/
theorem cylinderSuperlevelObservation_reachable_iff {D : Finset (Face N m)} {starts : Set D}
    {cap : ℤ} {f : Fin (N + 1) → Fin (m + 1) → ℤ} (x : D) :
    SublevelReach (cylinderFaceGraph D) starts (fun x => -f x.1.1 x.1.2) (-cap - 1) x ↔
      ∃ z ≤ -cap - 1, cylinderSuperlevelObservation D starts cap f x = some z := by
  constructor
  · intro h
    exact ⟨_, h.height_le, if_pos (Or.inl (Or.inr h))⟩
  · rintro ⟨z, hz, h⟩
    unfold cylinderSuperlevelObservation sublevelObservationValues at h
    split at h
    next hx =>
      rw [Option.some.injEq] at h
      have hhigh := h.trans_le hz
      rcases hx with (hx | hx) | ⟨u, hu, hux⟩
      · exact .start hx hhigh
      · exact hx
      · exact .step hu hux hhigh
    next => cases h

/-- Raising a height preserves all connections by paths above the cap. -/
theorem cylinderSuperlevelReach_mono {D : Finset (Face N m)} {starts : Set D}
    {cap : ℤ} {f g : Fin (N + 1) → Fin (m + 1) → ℤ} (hfg : f ≤ g) {x : D}
    (h : SublevelReach (cylinderFaceGraph D) starts (fun x => -f x.1.1 x.1.2) (-cap - 1) x) :
    SublevelReach (cylinderFaceGraph D) starts (fun x => -g x.1.1 x.1.2) (-cap - 1) x := by
  induction h with
  | @start v hv hle => exact .start hv ((neg_le_neg (hfg v.1.1 v.1.2)).trans hle)
  | @step _ v _ hadj hle ih => exact .step ih hadj ((neg_le_neg (hfg v.1.1 v.1.2)).trans hle)

/-- Agreement on the observation is exactly the exterior constraint
for the remaining faces. -/
theorem conditionedCylinderHeights_filter_superlevelObservation (a : ℤ)
    (D : Finset (Face N m)) (starts : Set D) (cap : ℤ)
    {ξ η : Fin (N + 1) → Fin (m + 1) → ℤ} (hη : η ∈ conditionedCylinderHeights N m k a D ξ) :
    (conditionedCylinderHeights N m k a D ξ).filter (fun f =>
      cylinderSuperlevelObservation D starts cap f = cylinderSuperlevelObservation D starts cap η) =
      conditionedCylinderHeights N m k a (cylinderSuperlevelInterior D starts cap η) η := by
  rw [← conditionedCylinderHeights_filter_eq_of_subset a (cylinderSuperlevelInterior_subset D starts cap η) hη]
  apply Finset.filter_congr
  intro f hf
  rw [cylinderSuperlevelObservation, cylinderSuperlevelObservation, sublevelObservationValues_eq_iff]
  constructor
  · intro h v hv
    by_cases hvD : v ∈ D
    · let x : D := ⟨v, hvD⟩
      have hobs : x ∈ sublevelObservation (cylinderFaceGraph D) starts
          (fun x => -η x.1.1 x.1.2) (-cap - 1) := by
        by_contra hx
        exact hv ((mem_cylinderSuperlevelInterior_iff x).mpr hx)
      exact neg_injective (h x hobs)
    · have hfix := (Finset.mem_filter.mp (show f ∈ (cylinderHeightFinset N m k a).filter _ from hf)).2
      have hfixη := (Finset.mem_filter.mp (show η ∈ (cylinderHeightFinset N m k a).filter _ from hη)).2
      exact (hfix v hvD).trans (hfixη v hvD).symm
  · intro h x hx
    exact congrArg Neg.neg (h x.1 (fun hm => (mem_cylinderSuperlevelInterior_iff x).mp hm hx))

theorem cylinderSuperlevelInterior_eq_of_observation_eq {D : Finset (Face N m)} {starts : Set D}
    {cap : ℤ} {f g : Fin (N + 1) → Fin (m + 1) → ℤ}
    (h : cylinderSuperlevelObservation D starts cap f = cylinderSuperlevelObservation D starts cap g) :
    cylinderSuperlevelInterior D starts cap f = cylinderSuperlevelInterior D starts cap g := by
  unfold cylinderSuperlevelObservation at h
  unfold cylinderSuperlevelInterior
  rw [sublevelObservation_eq_of_agree (sublevelObservationValues_eq_iff.mp h)]

/-- An observed face sharing an edge with an unobserved face is at or
below the cap, since all neighbours of each reached high face were
also observed. -/
theorem cylinderSuperlevelInterior_neighbor_height_le {D : Finset (Face N m)} {starts : Set D}
    {cap : ℤ} {f : Fin (N + 1) → Fin (m + 1) → ℤ} {u v : D}
    (hu : u.1 ∈ cylinderSuperlevelInterior D starts cap f)
    (hv : v.1 ∉ cylinderSuperlevelInterior D starts cap f) (hvu : (cylinderFaceGraph D).Adj v u) :
    f v.1.1 v.1.2 ≤ cap := by
  by_contra! hh
  have hReach : SublevelReach (cylinderFaceGraph D) starts
      (fun x => -f x.1.1 x.1.2) (-cap - 1) v := by
    rcases not_not.mp (mt (mem_cylinderSuperlevelInterior_iff v).mpr hv) with (hv | hv) | ⟨w, hw, hwv⟩
    · exact .start hv (by omega)
    · exact hv
    · exact .step hw hwv (by omega)
  exact (mem_cylinderSuperlevelInterior_iff u).mp hu (Or.inr ⟨v, hReach, hvu⟩)

/-- A walk above the cap stays unobserved if its initial vertex cannot
be reached from the starting faces at this height. -/
theorem cylinderSuperlevelInterior_walk_of_no_reach {D : Finset (Face N m)} {starts : Set D}
    {cap : ℤ} {f : Fin (N + 1) → Fin (m + 1) → ℤ} {u v : D}
    (p : (cylinderFaceGraph D).Walk u v) (hp : ∀ x ∈ p.support, cap < f x.1.1 x.1.2)
    (hu : ¬ SublevelReach (cylinderFaceGraph D) starts (fun x => -f x.1.1 x.1.2) (-cap - 1) u) :
    ∀ x ∈ p.support, x.1 ∈ cylinderSuperlevelInterior D starts cap f := by
  intro x hx
  have hhigh (y : D) (hy : y ∈ p.support) : -f y.1.1 y.1.2 ≤ -cap - 1 := by
    have := hp y hy
    omega
  have hno : ¬ SublevelReach (cylinderFaceGraph D) starts (fun x => -f x.1.1 x.1.2) (-cap - 1) x := by
    intro h
    apply hu
    exact SublevelReach.of_walk (p.takeUntil x hx).reverse (fun y hy => hhigh y
      (p.support_takeUntil_subset_support hx (by simpa only [Walk.support_reverse, List.mem_reverse] using hy))) h
  apply (mem_cylinderSuperlevelInterior_iff x).mpr
  rintro ((h | h) | ⟨y, hy, hyx⟩)
  · exact hno (.start h (hhigh x hx))
  · exact hno h
  · exact hno (.step hy hyx (hhigh x hx))

/-- When the outer rows are recorded, every unobserved component lies
strictly between two consecutive outer rows. -/
theorem cylinderSuperlevelInterior_component_in_triple {D : Finset (Face N m)} {starts : Set D}
    {cap : ℤ} {f : Fin (N + 1) → Fin (m + 1) → ℤ} {R t : ℕ}
    (hR : 0 < R) (hm : m = t * (3 * R)) (hstarts : ∀ x : D, 3 * R ∣ x.1.2.val → x ∈ starts)
    (c : (cylinderFaceGraph (cylinderSuperlevelInterior D starts cap f)).ConnectedComponent) :
    ∃ j < t, ∀ u : c.supp, j * (3 * R) < u.1.1.2.val ∧ u.1.1.2.val < (j + 1) * (3 * R) := by
  let E := cylinderSuperlevelInterior D starts cap f
  let H := 3 * R
  let band (v : E) := v.1.2.val / H
  have hH : 0 < H := by dsimp [H]; omega
  have hnot (x : E) : ¬ H ∣ x.1.2.val := by
    let y : D := ⟨x.1, cylinderSuperlevelInterior_subset D starts cap f x.2⟩
    intro h
    exact not_mem_cylinderSuperlevelInterior_of_start (cap := cap) (f := f) (hstarts y h) x.2
  have hband (x : E) : band x * H < x.1.2.val ∧ x.1.2.val < (band x + 1) * H := by
    constructor
    · refine lt_of_le_of_ne (Nat.div_mul_le_self _ _) (fun h => hnot x ⟨band x, ?_⟩)
      rw [← h, Nat.mul_comm]
    · exact (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_self (band x))
  have hstep {x y : E} (hxy : (cylinderFaceGraph E).Adj x y) : band x = band y := by
    have hrows : x.1.2.val ≤ y.1.2.val + 1 ∧ y.1.2.val ≤ x.1.2.val + 1 := by
      rcases hxy.2 with h | ⟨_, h | h⟩
      · have hh := congrArg Fin.val h.1
        omega
      · omega
      · omega
    obtain ⟨hx₀, hx₁⟩ := hband x
    obtain ⟨hy₀, hy₁⟩ := hband y
    apply le_antisymm
    · by_contra! h
      have hh := Nat.mul_le_mul_right H (show band y + 1 ≤ band x by omega)
      omega
    · by_contra! h
      have hh := Nat.mul_le_mul_right H (show band x + 1 ≤ band y by omega)
      omega
  have hwalk {x y : E} (p : (cylinderFaceGraph E).Walk x y) : band x = band y := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hstep h).trans ih
  obtain ⟨x, hx⟩ := c.nonempty_supp
  refine ⟨band x, (Nat.div_lt_iff_lt_mul hH).mpr ?_, ?_⟩
  · have hh : x.1.2.val ≤ m := Nat.le_of_lt_succ x.1.2.isLt
    have h : x.1.2.val ≤ t * H := hh.trans (le_of_eq hm)
    exact lt_of_le_of_ne h (fun he => hnot x ⟨t, he.trans (Nat.mul_comm _ _)⟩)
  · intro u
    obtain ⟨p⟩ := c.reachable_of_mem_supp hx u.2
    rw [hwalk p]
    exact hband u.1

/-- Faces assigned to different pairs of a triple and an original
component belong to distinct components of the unobserved domain. -/
theorem cylinderSuperlevelComponents_injective_of_slice_pairs {R t : ℕ}
    (D : Finset (Face N m)) (starts : Set D) (cap : ℤ) (f : Fin (N + 1) → Fin (m + 1) → ℤ)
    (hR : 0 < R) (hm : m = t * (3 * R)) (hstarts : ∀ x : D, 3 * R ∣ x.1.2.val → x ∈ starts)
    (good : Finset (Fin t × (cylinderFaceGraph D).ConnectedComponent)) :
    let E := cylinderSuperlevelInterior D starts cap f
    let i : E → D := fun x => ⟨x.1, cylinderSuperlevelInterior_subset D starts cap f x.2⟩
    ∀ (x : good → E),
      (∀ p, p.1.1.val * (3 * R) < (x p).1.2.val ∧
        (x p).1.2.val < (p.1.1.val + 1) * (3 * R) ∧
        (cylinderFaceGraph D).connectedComponentMk (i (x p)) = p.1.2) →
      Function.Injective (fun p => (cylinderFaceGraph E).connectedComponentMk (x p)) := by
  intro E i x hx
  let G := cylinderFaceGraph E
  let H := cylinderFaceGraph D
  let j : G →g H :=
    ⟨i, fun {_ _} h => ⟨fun he => h.1 (Subtype.ext (congrArg (fun z : D => z.1) he)), h.2⟩⟩
  have hR' : 0 < 3 * R := by omega
  have hindex (y : E) (k : ℕ) (hlo : k * (3 * R) < y.1.2.val) (hhi : y.1.2.val < (k + 1) * (3 * R)) :
      y.1.2.val / (3 * R) = k :=
    le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hR').mpr hhi))
      ((Nat.le_div_iff_mul_le hR').mpr hlo.le)
  let e (p : good) := G.connectedComponentMk (x p)
  change Function.Injective e
  intro p q hpq
  obtain ⟨b, _, hb⟩ := cylinderSuperlevelInterior_component_in_triple hR hm hstarts (e p)
  obtain ⟨hp₀, hp₁, hpD⟩ := hx p
  obtain ⟨hq₀, hq₁, hqD⟩ := hx q
  obtain ⟨hbp₀, hbp₁⟩ := hb ⟨x p, rfl⟩
  obtain ⟨hbq₀, hbq₁⟩ := hb ⟨x q, hpq.symm⟩
  have hpband := (hindex (x p) _ hp₀ hp₁).symm.trans (hindex (x p) b hbp₀ hbp₁)
  have hqband := (hindex (x q) _ hq₀ hq₁).symm.trans (hindex (x q) b hbq₀ hbq₁)
  have hreach : G.Reachable (x p) (x q) := ConnectedComponent.exact hpq
  have hD : H.connectedComponentMk (i (x p)) = H.connectedComponentMk (i (x q)) :=
    ConnectedComponent.sound (hreach.map j)
  exact Subtype.ext (Prod.ext (Fin.ext (hpband.trans hqband.symm)) (hpD.symm.trans (hD.trans hqD)))

/-- If a selected pair of a triple and an original component retains
an unobserved face in that triple, distinct pairs give distinct
unobserved components. -/
theorem exists_distinct_superlevel_components {R t : ℕ}
    (D : Finset (Fin (N + 1) × Fin (m + 1))) (starts : Set D) (cap : ℤ)
    (f : Fin (N + 1) → Fin (m + 1) → ℤ)
    (hR : 0 < R) (hm : m = t * (3 * R)) (hstarts : ∀ x : D, 3 * R ∣ x.1.2.val → x ∈ starts)
    (good : Finset (Fin t × (cylinderFaceGraph D).ConnectedComponent)) :
    let E := cylinderSuperlevelInterior D starts cap f
    let i : E → D := fun x => ⟨x.1, cylinderSuperlevelInterior_subset D starts cap f x.2⟩
    (∀ p : good, ∃ x : E, p.1.1.val * (3 * R) < x.1.2.val ∧
      x.1.2.val < (p.1.1.val + 1) * (3 * R) ∧ (cylinderFaceGraph D).connectedComponentMk (i x) = p.1.2) →
    ∃ e : good ↪ (cylinderFaceGraph E).ConnectedComponent, ∀ p : good, ∃ x : E,
      (cylinderFaceGraph E).connectedComponentMk x = e p ∧
      p.1.1.val * (3 * R) < x.1.2.val ∧ x.1.2.val < (p.1.1.val + 1) * (3 * R) ∧
      (cylinderFaceGraph D).connectedComponentMk (i x) = p.1.2 := by
  intro E i hfaces
  choose x hx using hfaces
  exact ⟨⟨fun p => (cylinderFaceGraph E).connectedComponentMk (x p),
    cylinderSuperlevelComponents_injective_of_slice_pairs D starts cap f hR hm hstarts good x hx⟩,
    fun p => ⟨x p, rfl, hx p⟩⟩


end Superlevel

/-- The ridge event specified by the sublevel exploration. No low path from
a left side reaches the opposite side of its middle domain. -/
def cylinderSublevelRidge {ι : Type*} {N m : ℕ}
    (slices : ι → Finset (Fin (N + 1) × Fin (m + 1)))
    (left right : ∀ j, Set (slices j)) (K : ℤ) (f : Fin (N + 1) → Fin (m + 1) → ℤ) : Prop :=
  ∀ j x, x ∈ right j →
    ¬ SublevelReach (cylinderFaceGraph (slices j)) (left j) (fun v => f v.1.1 v.1.2) (K - 1) x

/-- Recording the left sublevel clusters and their neighbours determines
whether the ridge event occurs. -/
theorem cylinderSublevelRidge_of_observations_eq {ι : Type*} {N m : ℕ}
    (slices : ι → Finset (Fin (N + 1) × Fin (m + 1))) (left right : ∀ j, Set (slices j))
    (K : ℤ) {f g : Fin (N + 1) → Fin (m + 1) → ℤ}
    (hEq : ∀ j, sublevelObservationValues (cylinderFaceGraph (slices j)) (left j)
      (fun v => g v.1.1 v.1.2) (K - 1) =
      sublevelObservationValues (cylinderFaceGraph (slices j)) (left j)
        (fun v => f v.1.1 v.1.2) (K - 1))
    (hf : cylinderSublevelRidge slices left right K f) :
    cylinderSublevelRidge slices left right K g := by
  intro j x hx hreach
  exact hf j x hx ((sublevelReach_iff_of_agree_on_observation
    (sublevelObservationValues_eq_iff.mp (hEq j)) x).mpr hreach)

end SquareIce.RaySpinka.DCKMOBoundaryPushing
