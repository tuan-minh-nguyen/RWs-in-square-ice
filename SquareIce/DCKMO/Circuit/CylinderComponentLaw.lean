import SquareIce.SixVertex.Cylinder.ClusterSeparation
import SquareIce.DCKMO.BoundaryPushing

/-!
# The planar law of a lifted cylinder component

We include the fixed faces sharing an edge with one unrevealed component.
The resulting uniform planar height law fixes these faces at height two
and, if present, fixes the original anchor at zero. This is the
exterior-conditioned component law in the cylinder exploration of
Duminil-Copin, Karrila, Manolescu and Oulamara, Section 4.2
(doi:10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open Finset
open MeasureTheory
open SquareIce Environment InfiniteVolume
open SquareIce.Environment.Torus.SixVertexBridge
open SquareIce.Environment.Torus.SixVertexRowTrace
open SquareIce.Environment.Torus.SixVertexRowTrace.CylinderHalfEdge
open SquareIce.RaySpinka FiniteColoringModel
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.DCKMOBoundaryPushing
open SquareIce.RaySpinka.AbsoluteCrossingSelection
open SquareIce.RaySpinka.SignedCrossingSign
open SimpleGraph

namespace SquareIce.RaySpinka.DCKMOCylinderComponentLaw

noncomputable section
open scoped Classical

variable {N m k : ℕ}

private abbrev Face (N m : ℕ) := Fin (N + 1) × Fin (m + 2)

/-- The horizontal and vertical cases of nearest-neighbour adjacency. -/
theorem coloringAdjacent_iff (u v : Lattice) :
    ColoringAdjacent u v ↔
      (u.2 = v.2 ∧ (u.1 = v.1 + 1 ∨ v.1 = u.1 + 1)) ∨
      (u.1 = v.1 ∧ (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2)) := by
  simp only [ColoringAdjacent, east, north, Prod.ext_iff]
  grind

/-- An ordinary cylinder walk lifts to the covering lattice with any
chosen representative of its first column. Its lifted faces project
to faces of the original walk. -/
theorem exists_planarWalk_of_cylinderWalk {D : Finset (Face N m)} {u v : D}
    (p : (cylinderFaceGraph D).Walk u v) {x : ℤ} (hx : cylinderColumn (N + 1) x = u.1.1) :
    ∃ z : ℤ, ∃ q : latticeGraph.Walk (x, (u.1.2.val : ℤ)) (z, (v.1.2.val : ℤ)),
      cylinderColumn (N + 1) z = v.1.1 ∧
      ∀ y ∈ q.support, ∃ w ∈ p.support,
        cylinderColumn (N + 1) y.1 = w.1.1 ∧ y.2 = (w.1.2.val : ℤ) := by
  induction p generalizing x with
  | nil =>
    refine ⟨x, .nil, hx, ?_⟩
    intro y hy
    simp only [Walk.support_nil, List.mem_singleton] at hy
    subst y
    exact ⟨_, by simp, hx, rfl⟩
  | @cons a b c h p ih =>
    obtain ⟨x', hx', hadj⟩ : ∃ x' : ℤ, cylinderColumn (N + 1) x' = b.1.1 ∧
        ColoringAdjacent (x, (a.1.2.val : ℤ)) (x', (b.1.2.val : ℤ)) := by
      rcases h.2 with ⟨hrow, hcol | hcol⟩ | ⟨hcol, hrow⟩
      · refine ⟨x - 1, ?_, (coloringAdjacent_iff _ _).mpr (Or.inl ⟨by rw [hrow], Or.inl (by omega)⟩)⟩
        apply (finRotate (N + 1)).injective
        change nxt (cylinderColumn (N + 1) (x - 1)) = nxt b.1.1
        rw [← cylinderColumn_succ, sub_add_cancel, hx, hcol]
      · refine ⟨x + 1, ?_, (coloringAdjacent_iff _ _).mpr (Or.inl ⟨by rw [hrow], Or.inr rfl⟩)⟩
        rw [cylinderColumn_succ, hx, hcol]
      · refine ⟨x, hx.trans hcol, (coloringAdjacent_iff _ _).mpr (Or.inr ⟨rfl, ?_⟩)⟩
        change (a.1.2.val : ℤ) + 1 = (b.1.2.val : ℤ) ∨
          (b.1.2.val : ℤ) + 1 = (a.1.2.val : ℤ)
        exact_mod_cast hrow
    obtain ⟨z, q, hz, hq⟩ := ih hx'
    refine ⟨z, .cons (show latticeGraph.Adj _ _ from hadj) q, hz, ?_⟩
    intro y hy
    rw [Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨a, by simp, hx, rfl⟩
    · obtain ⟨w, hw, hwcol, hwrow⟩ := hq y hy
      exact ⟨w, by simp only [Walk.support_cons, List.mem_cons]; exact Or.inr hw, hwcol, hwrow⟩

/-- The fixed walks bracketing a high start lift to ordinary walks of
height one and two on the covering strip, with the ordered starts
unchanged. -/
theorem exists_planar_revealedWalks_bracketing (hhalf : 2 * k = N + 1)
    {n : ℕ} {S : Fin (2 * n) → Fin (N + 1)} {K : ℤ}
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} (hf : IsCylinderHeight f)
    (hA : HasCylinderAlternatingCrossingsAt f K n S) (hK : 2 < K)
    (i : Fin (2 * n)) (hi : i.val % 2 ≠ 0) :
    ∃ p : ℤ, cylinderColumn (N + 1) p = S i ∧ ∃ zₗ zᵣ : ℤ,
      zₗ < p ∧ p < zᵣ ∧ zᵣ < zₗ + (N + 1 : ℕ) ∧
      ∀ z ∈ ({zₗ, zᵣ} : Finset ℤ), ∃ t : ℤ, ∃ q : latticeGraph.Walk (z, 0) (t, (m + 1 : ℕ)),
        ∀ y ∈ q.support, ∃ w ∈ cylinderClosedLowerCluster f 1 (cylinderAlternatingZeroStarts S),
          cylinderColumn (N + 1) y.1 = w.1 ∧ y.2 = (w.2.val : ℤ) ∧ (f w.1 w.2 = 1 ∨ f w.1 w.2 = 2) := by
  obtain ⟨p, hp, zₗ, zᵣ, hzₗ, hzᵣ, hwidth, hpaths⟩ :=
    hA.exists_fixedLevelTwoCrossings_bracketing hhalf hf hK i hi
  refine ⟨p, hp, zₗ, zᵣ, hzₗ, hzᵣ, hwidth, ?_⟩
  intro z hz
  obtain ⟨a, b, ha, hb, ⟨q⟩⟩ := (hpaths z hz).exists_path
  have hza : cylinderColumn (N + 1) z = a.1.1 := (congrArg (fun x : Face N m => x.1) ha).symm
  have haRow : (a.1.2.val : ℤ) = 0 := congrArg (fun x : Face N m => (x.2.val : ℤ)) ha
  have hbRow : (b.1.2.val : ℤ) = (m + 1 : ℕ) := by rw [hb, Fin.val_last]
  obtain ⟨t, q', _, hq'⟩ := exists_planarWalk_of_cylinderWalk q.1 hza
  refine ⟨t, q'.copy (Prod.ext rfl haRow) (Prod.ext rfl hbRow), ?_⟩
  intro y hy
  rw [Walk.support_copy] at hy
  obtain ⟨w, _, hwcol, hwrow⟩ := hq' y hy
  obtain ⟨hw, hval⟩ := Finset.mem_filter.mp w.2
  exact ⟨w.1, hw, hwcol, hwrow, hval⟩

/-- On an even cylinder, taking the column of a lift preserves parity. -/
theorem cylinderColumn_modEq (hhalf : 2 * k = N + 1)
    (i : ℤ) (c : Fin (N + 1)) (h : cylinderColumn (N + 1) i = c) :
    i ≡ (c.val : ℤ) [ZMOD 2] := by
  have he : cylinderColumn (N + 1) i = cylinderColumn (N + 1) c.val :=
    h.trans (cylinderColumn_cast c).symm
  have hm := (ZMod.intCast_eq_intCast_iff i c.val (N + 1)).mp
    ((ZMod.finEquiv (N + 1)).symm.injective he)
  exact hm.of_dvd ⟨k, by exact_mod_cast hhalf.symm⟩

variable (f : Fin (N + 1) → Fin (m + 2) → ℤ) (R : Finset (Face N m))

private abbrev Exterior := (cylinderLowerCluster f 1 R)ᶜ
private abbrev Unrevealed := (cylinderClosedLowerCluster f 1 R)ᶜ

variable (c : (cylinderFaceGraph (Unrevealed f R)).ConnectedComponent)

private def componentFaces : Set (Face N m) := {v | ∃ u : c.supp, u.1.1 = v}

private theorem mem_faces_of_adjacent_of_unrevealed (u : c.supp) {v : Face N m}
    (hv : v ∈ Unrevealed f R) (h : CylinderFaceAdjacent u.1.1 v) :
    v ∈ componentFaces f R c := by
  let w : Unrevealed f R := ⟨v, hv⟩
  have he := cylinderFaceGraph_component_eq_of_adjacent (u := u.1) (v := w) h
  exact ⟨⟨w, he.symm.trans u.2⟩, rfl⟩

private def closedFaces : Set (Face N m) :=
  componentFaces f R c ∪ {v | ∃ u : c.supp, CylinderFaceAdjacent u.1.1 v}

private theorem closedFaces_subset_exterior {v : Face N m}
    (hv : v ∈ closedFaces f R c) : v ∈ Exterior f R := by
  apply Finset.mem_compl.mpr
  intro hlow
  rcases hv with ⟨u, rfl⟩ | ⟨u, hu⟩
  · exact (Finset.mem_compl.mp u.1.2) (cylinderLowerCluster_subset_closed _ _ _ hlow)
  · exact (Finset.mem_compl.mp u.1.2)
      (cylinderClosedLowerCluster_of_adjacent hlow (cylinderFaceAdjacent_symm hu))

private theorem closedFaces_outside_unrevealed {v : Face N m}
    (hv : v ∈ closedFaces f R c) (hvc : v ∉ componentFaces f R c) :
    v ∉ Unrevealed f R := by
  intro hvD
  rcases hv with hv | ⟨u, hu⟩
  · exact hvc hv
  · exact hvc (mem_faces_of_adjacent_of_unrevealed f R c u hvD hu)

variable (e : Exterior f R ↪ Lattice)

private def closedFaceEmbedding : closedFaces f R c ↪ Lattice where
  toFun u := e ⟨u.1, closedFaces_subset_exterior f R c u.2⟩
  inj' _ _ h := Subtype.ext
    (congrArg (fun w : Exterior f R => w.1) (e.injective h))

private abbrev PlanarDomain := Set.range (closedFaceEmbedding f R c e)

private def closedFaceEquiv : closedFaces f R c ≃ PlanarDomain f R c e :=
  Equiv.ofInjective _ (closedFaceEmbedding f R c e).injective

private def planarFace (u : c.supp) : PlanarDomain f R c e :=
  closedFaceEquiv f R c e ⟨u.1.1, Or.inl ⟨u, rfl⟩⟩

private def closedFace (v : PlanarDomain f R c e) : Face N m :=
  ((closedFaceEquiv f R c e).symm v).1

@[simp] private theorem closedFace_planarFace (u : c.supp) :
    closedFace f R c e (planarFace f R c e u) = u.1.1 := by
  simp [closedFace, planarFace]

private theorem closedFace_mem (v : PlanarDomain f R c e) :
    closedFace f R c e v ∈ closedFaces f R c := ((closedFaceEquiv f R c e).symm v).2

private theorem planarFace_eq_of_closedFace_eq (v : PlanarDomain f R c e) (u : c.supp)
    (hu : u.1.1 = closedFace f R c e v) : planarFace f R c e u = v := by
  unfold planarFace
  apply (Equiv.eq_symm_apply _).mp
  exact Subtype.ext hu

private theorem closedFace_adjacent_iff
    (he : ∀ u v : Exterior f R, CylinderFaceAdjacent u.1 v.1 ↔ ColoringAdjacent (e u) (e v))
    (x y : PlanarDomain f R c e) :
    CylinderFaceAdjacent (closedFace f R c e x) (closedFace f R c e y) ↔
      ColoringAdjacent x.1 y.1 := by
  obtain ⟨u, rfl⟩ := (closedFaceEquiv f R c e).surjective x
  obtain ⟨v, rfl⟩ := (closedFaceEquiv f R c e).surjective y
  simp only [closedFace, Equiv.symm_apply_apply]
  exact he ⟨u.1, closedFaces_subset_exterior f R c u.2⟩
    ⟨v.1, closedFaces_subset_exterior f R c v.2⟩

private def planarHeight
    (hhalf : 2 * k = N + 1)
    (helift : ∀ u : Exterior f R, cylinderColumn (N + 1) (e u).1 = u.1.1 ∧
      (e u).2 = (u.1.2.val : ℤ))
    (he : ∀ u v : Exterior f R, CylinderFaceAdjacent u.1 v.1 ↔ ColoringAdjacent (e u) (e v))
    (g : cylinderHeightFinset N (m + 1) k 0) : PlanarHeight (PlanarDomain f R c e) where
  val u := g.1 (closedFace f R c e u).1 (closedFace f R c e u).2
  property := by
    have hg := (mem_cylinderHeightFinset_iff hhalf 0).mp g.2
    refine ⟨fun {_ _} h => cylinderHeight_adjacent_unit hg.2
      ((closedFace_adjacent_iff f R c e he _ _).mpr h), ?_⟩
    intro u hu
    obtain ⟨v, rfl⟩ := (closedFaceEquiv f R c e).surjective u
    let w : Exterior f R := ⟨v.1, closedFaces_subset_exterior f R c v.2⟩
    change Even ((e w).1 + (e w).2) at hu
    simp only [closedFace, Equiv.symm_apply_apply]
    have hx := cylinderColumn_modEq hhalf _ _ (helift w).1
    have hgpar := unit_height_parity hg.2 v.1.1 v.1.2
    rw [hg.1, zero_add] at hgpar
    rw [(helift w).2] at hu
    change Even ((e w).1 + (v.1.2.val : ℤ)) at hu
    change (e w).1 ≡ (v.1.1.val : ℤ) [ZMOD 2] at hx
    rw [Int.even_iff] at hu ⊢
    simp only [Int.ModEq] at hx hgpar
    omega

private def boundary : NonnegativeExactBoundary (PlanarDomain f R c e) where
  B := {v | closedFace f R c e v ∉ componentFaces f R c ∨ closedFace f R c e v = (0, 0)}
  ξ v := if closedFace f R c e v = (0, 0) then 0 else 2
  nonneg v _ := by split <;> norm_num

private theorem boundary_value
    (hhalf : 2 * k = N + 1) (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    (v : PlanarDomain f R c e) (hv : v ∈ (boundary f R c e).B) :
    f (closedFace f R c e v).1 (closedFace f R c e v).2 = (boundary f R c e).ξ v := by
  have hvalid := (mem_cylinderHeightFinset_iff hhalf 0).mp hf
  by_cases hroot : closedFace f R c e v = (0, 0)
  · simp only [boundary, hroot, if_true]
    exact hvalid.1
  · change (closedFace f R c e v ∉ componentFaces f R c ∨
      closedFace f R c e v = (0, 0)) at hv
    have hvC := hv.resolve_right hroot
    rcases closedFace_mem f R c e v with hv' | ⟨u, huv⟩
    · exact (hvC hv').elim
    · have hvD := closedFaces_outside_unrevealed f R c (closedFace_mem f R c e v) hvC
      simp only [boundary, if_neg hroot]
      exact cylinderClosedLowerCluster_exterior_height hvalid.2 1 R
        (by simpa only [Unrevealed, Finset.mem_compl, not_not] using hvD)
        (Finset.mem_compl.mp u.1.2) (cylinderFaceAdjacent_symm huv)

private theorem componentHeight_extension
    (g : cylinderComponentHeights N (m + 1) k 0 (Unrevealed f R) f c) :
    ∃ H ∈ conditionedCylinderHeights N (m + 1) k 0 (Unrevealed f R) f,
      (fun u : c.supp => H u.1.1.1 u.1.1.2) = g.1 := by
  simpa only [cylinderComponentHeights, Finset.mem_image] using g.2

private def extendToPlanar
    (hhalf : 2 * k = N + 1) (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    (helift : ∀ u : Exterior f R, cylinderColumn (N + 1) (e u).1 = u.1.1 ∧
      (e u).2 = (u.1.2.val : ℤ))
    (he : ∀ u v : Exterior f R, CylinderFaceAdjacent u.1 v.1 ↔ ColoringAdjacent (e u) (e v))
    (g : cylinderComponentHeights N (m + 1) k 0 (Unrevealed f R) f c) :
    SignedHom (boundary f R c e).data := by
  let H := (componentHeight_extension f R c g).choose
  have hH : H ∈ conditionedCylinderHeights N (m + 1) k 0 (Unrevealed f R) f :=
    (componentHeight_extension f R c g).choose_spec.1
  unfold conditionedCylinderHeights at hH
  have hvalid := (Finset.mem_filter.mp hH).1
  have hfix := (Finset.mem_filter.mp hH).2
  refine ⟨planarHeight f R c e hhalf helift he ⟨H, hvalid⟩, ?_⟩
  apply ((boundary f R c e).signedCondition_data_iff _).mpr
  intro v hv
  rw [← boundary_value f R c e hhalf hf v hv]
  change H (closedFace f R c e v).1 (closedFace f R c e v).2 = _
  rcases hv with hv | hv
  · exact hfix _ (closedFaces_outside_unrevealed f R c (closedFace_mem f R c e v) hv)
  · rw [hv]
    exact ((mem_cylinderHeightFinset_iff hhalf 0).mp hvalid).1.trans
      ((mem_cylinderHeightFinset_iff hhalf 0).mp hf).1.symm

private theorem extendToPlanar_apply
    (hhalf : 2 * k = N + 1) (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    (helift : ∀ u : Exterior f R, cylinderColumn (N + 1) (e u).1 = u.1.1 ∧
      (e u).2 = (u.1.2.val : ℤ))
    (he : ∀ u v : Exterior f R, CylinderFaceAdjacent u.1 v.1 ↔ ColoringAdjacent (e u) (e v))
    (g : cylinderComponentHeights N (m + 1) k 0 (Unrevealed f R) f c) (u : c.supp) :
    (extendToPlanar f R c e hhalf hf helift he g).1.1 (planarFace f R c e u) = g.1 u := by
  change (componentHeight_extension f R c g).choose
    (closedFace f R c e (planarFace f R c e u)).1
    (closedFace f R c e (planarFace f R c e u)).2 = _
  rw [closedFace_planarFace]
  exact congrFun (componentHeight_extension f R c g).choose_spec.2 u

private def restrictFromPlanar
    (hhalf : 2 * k = N + 1) (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    (he : ∀ u v : Exterior f R, CylinderFaceAdjacent u.1 v.1 ↔ ColoringAdjacent (e u) (e v))
    (g : SignedHom (boundary f R c e).data) :
    cylinderComponentHeights N (m + 1) k 0 (Unrevealed f R) f c := by
  let h (u : c.supp) := g.1.1 (planarFace f R c e u)
  refine ⟨h, (mem_cylinderComponentHeights_iff hhalf 0 (Unrevealed f R) hf c h).mpr
    ⟨?_, ?_, ?_⟩⟩
  · intro u v huv
    apply g.1.2.1
    apply (closedFace_adjacent_iff f R c e he _ _).mp
    simpa only [closedFace_planarFace] using huv
  · intro u v hv huv
    let w := closedFaceEquiv f R c e ⟨v, Or.inr ⟨u, huv⟩⟩
    have hw : closedFace f R c e w = v := by simp [closedFace, w]
    have hB : w ∈ (boundary f R c e).B := by
      apply Or.inl
      rw [hw]
      rintro ⟨x, rfl⟩
      exact hv x.1.2
    have hg := ((boundary f R c e).signedCondition_data_iff _).mp g.2 w hB
    have hvalue := boundary_value f R c e hhalf hf w hB
    rw [hw] at hvalue
    rw [hvalue, ← hg]
    apply g.1.2.1
    apply (closedFace_adjacent_iff f R c e he _ _).mp
    simpa only [closedFace_planarFace, hw] using huv
  · intro u hu
    have hB : planarFace f R c e u ∈ (boundary f R c e).B := by
      apply Or.inr
      rwa [closedFace_planarFace]
    have hg := ((boundary f R c e).signedCondition_data_iff _).mp g.2 _ hB
    simpa only [h, boundary, closedFace_planarFace, if_pos hu] using hg

private def componentEquiv
    (hhalf : 2 * k = N + 1) (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    (helift : ∀ u : Exterior f R, cylinderColumn (N + 1) (e u).1 = u.1.1 ∧
      (e u).2 = (u.1.2.val : ℤ))
    (he : ∀ u v : Exterior f R, CylinderFaceAdjacent u.1 v.1 ↔ ColoringAdjacent (e u) (e v)) :
    cylinderComponentHeights N (m + 1) k 0 (Unrevealed f R) f c ≃
      SignedHom (boundary f R c e).data where
  toFun := extendToPlanar f R c e hhalf hf helift he
  invFun := restrictFromPlanar f R c e hhalf hf he
  left_inv g := by
    apply Subtype.ext
    funext u
    exact extendToPlanar_apply f R c e hhalf hf helift he g u
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    by_cases hv : closedFace f R c e v ∈ componentFaces f R c
    · obtain ⟨u, hu⟩ := hv
      have hv := planarFace_eq_of_closedFace_eq f R c e v u hu
      rw [← hv]
      exact extendToPlanar_apply f R c e hhalf hf helift he _ u
    · have hB : v ∈ (boundary f R c e).B := Or.inl hv
      exact (((boundary f R c e).signedCondition_data_iff _).mp
        (extendToPlanar f R c e hhalf hf helift he
          (restrictFromPlanar f R c e hhalf hf he g)).2 _ hB).trans
        (((boundary f R c e).signedCondition_data_iff _).mp g.2 _ hB).symm

private theorem signedMeasure_real_equiv_count {α : Type*} [Finite α]
    {D : Set Lattice} [Fintype D] (X : NonnegativeExactBoundary D) [Admissible X.data]
    (φ : α ≃ SignedHom X.data) (A : Set (SignedHom X.data)) :
    (planarSignedUniformMeasure X.data).real A =
      (Nat.card {g : α // φ g ∈ A} : ℝ) / (Nat.card α : ℝ) := by
  let _ : Fintype A := Fintype.ofFinite _
  rw [planarSignedUniformMeasure_real, Fintype.card_eq_nat_card, ← Nat.card_congr φ]
  congr 1
  have hcard := Nat.card_congr (φ.subtypeEquivOfSubtype (p := (· ∈ A)))
  rw [hcard, Nat.card_eq_fintype_card]
  simp only [eventIndicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Fintype.card_subtype]

private theorem exists_component_corner_face (hhalf : 2 * k = N + 1)
    (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    (g : cylinderComponentHeights N (m + 1) k 0 (Unrevealed f R) f c)
    {u v : c.supp} (hu : 3 < g.1 u) (huv : meetAtVertex u.1.1 v.1.1) :
    ∃ p : c.supp, p.1.1 = (v.1.1.1, u.1.1.2) ∧ g.1 u - 1 ≤ g.1 p ∧
      (u.1.1 = p.1.1 ∨ CylinderFaceAdjacent u.1.1 p.1.1) ∧
      (p.1.1 = v.1.1 ∨ CylinderFaceAdjacent p.1.1 v.1.1) := by
  obtain ⟨H, hH, he⟩ := componentHeight_extension f R c g
  simp only [conditionedCylinderHeights, Finset.mem_filter] at hH
  have hvalid := ((mem_cylinderHeightFinset_iff hhalf 0).mp hH.1).2
  have hbound (w : Face N m) (hw : w ∉ Unrevealed f R) : H w.1 w.2 ≤ 2 := by
    rw [hH.2 w hw]
    exact cylinderClosedLowerCluster_height_le ((mem_cylinderHeightFinset_iff hhalf 0).mp hf).2 1 R
      (by simpa only [Unrevealed, Finset.mem_compl, not_not] using hw)
  have hhigh : 3 < H u.1.1.1 u.1.1.2 := by rwa [congrFun he u]
  obtain ⟨w, hw, huw, hwv⟩ := exists_intermediate_unrevealed_face hvalid hbound hhigh huv
  have hwc : (cylinderFaceGraph (Unrevealed f R)).connectedComponentMk w = c := by
    rcases huw with huw | huw
    · have h : u.1 = w := Subtype.ext huw
      exact h ▸ u.2
    · exact (cylinderFaceGraph_component_eq_of_adjacent (u := u.1) (v := w) huw).symm.trans u.2
  let p : c.supp := ⟨w, hwc⟩
  refine ⟨p, hw, ?_, huw, hwv⟩
  rw [← congrFun he u, ← congrFun he p]
  change H u.1.1.1 u.1.1.2 - 1 ≤ H w.1.1 w.1.2
  rcases huw with h | h
  · rw [h]
    omega
  · have hstep := cylinderHeight_adjacent_unit hvalid h
    have hle := le_abs_self (H u.1.1.1 u.1.1.2 - H w.1.1 w.1.2)
    rw [hstep] at hle
    omega

private theorem lifted_corner_step_le_one (hhalf : 2 * k = N + 1)
    (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    {D : Set Lattice} (ι : c.supp ↪ D)
    (hrow : ∀ w : c.supp, (ι w).1.2 = (w.1.1.2.val : ℤ))
    (hadj : ∀ x y : c.supp, CylinderFaceAdjacent x.1.1 y.1.1 →
      ColoringAdjacent (ι x).1 (ι y).1)
    (g : cylinderComponentHeights N (m + 1) k 0 (Unrevealed f R) f c)
    {u v : c.supp} (hu : 3 < g.1 u) (huv : meetAtVertex u.1.1 v.1.1) :
    |(ι u).1.1 - (ι v).1.1| ≤ 1 ∧ |(ι u).1.2 - (ι v).1.2| ≤ 1 := by
  obtain ⟨p, hp, _, huw, hwv⟩ := exists_component_corner_face f R c hhalf hf g hu huv
  have hhor : |(ι u).1.1 - (ι p).1.1| ≤ 1 := by
    rcases huw with huw | huw
    · rw [show u = p from Subtype.ext (Subtype.ext huw), sub_self, abs_zero]
      norm_num
    · have hs := (coloringAdjacent_iff _ _).mp (hadj u p huw)
      rcases hs with ⟨_, hs | hs⟩ | ⟨hs, _⟩ <;> exact abs_le.mpr (by omega)
  have hver : (ι p).1.1 = (ι v).1.1 := by
    by_cases hr : (ι p).1.2 = (ι v).1.2
    · rw [hrow p, hrow v] at hr
      have hx : p.1.1.1 = v.1.1.1 := by rw [hp]
      have hv : p.1.1 = v.1.1 := Prod.ext hx (Fin.ext (by exact_mod_cast hr))
      rw [show p = v from Subtype.ext (Subtype.ext hv)]
    · rcases hwv with hwv | hwv
      · rw [show p = v from Subtype.ext (Subtype.ext hwv)]
      · exact ((coloringAdjacent_iff _ _).mp (hadj p v hwv)).elim
          (fun h => (hr h.1).elim) And.left
  refine ⟨hver ▸ hhor, ?_⟩
  rw [hrow u, hrow v]
  obtain ⟨_, hr, hr'⟩ := huv
  exact abs_le.mpr (by omega)

private theorem exists_planar_ordinary_path_of_level_chain (hhalf : 2 * k = N + 1)
    (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    {D : Set Lattice} (ι : c.supp ↪ D)
    (hadj : ∀ u v : c.supp, CylinderFaceAdjacent u.1.1 v.1.1 →
      ColoringAdjacent (ι u).1 (ι v).1)
    (g : cylinderComponentHeights N (m + 1) k 0 (Unrevealed f R) f c)
    {L : ℤ} (hL : 3 < L) {a b : Fin (m + 2)} {l : ℕ} (v : Fin (l + 1) → c.supp)
    (hval : ∀ i, a ≤ (v i).1.1.2 ∧ (v i).1.1.2 ≤ b ∧ g.1 (v i) = L)
    (hstep : ∀ i : Fin l, meetAtVertex (v i.castSucc).1.1 (v i.succ).1.1) :
    ∃ p : (planarGraph D).Path (ι (v 0)) (ι (v (Fin.last l))),
      ∀ x ∈ (p : (planarGraph D).Walk (ι (v 0)) (ι (v (Fin.last l)))).support,
        ∃ z : c.supp, ι z = x ∧ a ≤ z.1.1.2 ∧ z.1.1.2 ≤ b ∧ L - 1 ≤ g.1 z := by
  let E : Set D := {x | ∃ z : c.supp, ι z = x ∧
    a ≤ z.1.1.2 ∧ z.1.1.2 ≤ b ∧ L - 1 ≤ g.1 z}
  let G := (planarGraph D).induce E
  let w (i : Fin (l + 1)) : E :=
    ⟨ι (v i), v i, rfl, (hval i).1, (hval i).2.1, by rw [(hval i).2.2]; omega⟩
  have hnext (i : Fin l) : G.Reachable (w i.castSucc) (w i.succ) := by
    let u := v i.castSucc
    let v' := v i.succ
    have hu : g.1 u = L := (hval i.castSucc).2.2
    obtain ⟨p, hp, hheight, hleft, hright⟩ :=
      exists_component_corner_face f R c hhalf hf g (u := u) (v := v') (hu ▸ hL) (hstep i)
    have hrow : p.1.1.2 = u.1.1.2 := by
      have he := congrArg (fun x : Face N m => x.2) hp
      exact he
    let z : E := ⟨ι p, p, rfl, hrow.symm ▸ (hval i.castSucc).1,
      hrow.symm ▸ (hval i.castSucc).2.1, hu ▸ hheight⟩
    have hleft' : G.Reachable (w i.castSucc) z := by
      rcases hleft with h | h
      · have he : u = p := Subtype.ext (Subtype.ext h)
        rw [show w i.castSucc = z from Subtype.ext (congrArg ι he)]
      · exact (show G.Adj (w i.castSucc) z from hadj u p h).reachable
    have hright' : G.Reachable z (w i.succ) := by
      rcases hright with h | h
      · have he : p = v' := Subtype.ext (Subtype.ext h)
        rw [show z = w i.succ from Subtype.ext (congrArg ι he)]
      · exact (show G.Adj z (w i.succ) from hadj p v' h).reachable
    exact hleft'.trans hright'
  obtain ⟨p⟩ := Fin.induction (motive := fun i => G.Reachable (w 0) (w i))
    (Reachable.refl (w 0)) (fun i h => h.trans (hnext i)) (Fin.last l)
  let j : G →g planarGraph D := ⟨Subtype.val, fun h => h⟩
  let q := p.map j
  refine ⟨q.toPath, fun x hx => ?_⟩
  have hx' := q.support_toPath_subset_support hx
  rw [Walk.support_map, List.mem_map] at hx'
  obtain ⟨y, _, rfl⟩ := hx'
  exact y.2

/-- A high cylinder crossing yields an ordinary planar path across each
interval of rows. The path stays in the lifted unrevealed component,
and every face has height at least one below the original level. -/
theorem exists_planar_ordinary_crossing_slice (hhalf : 2 * k = N + 1)
    (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    {D : Set Lattice} (ι : c.supp ↪ D)
    (hadj : ∀ u v : c.supp, CylinderFaceAdjacent u.1.1 v.1.1 →
      ColoringAdjacent (ι u).1 (ι v).1)
    (g : cylinderComponentHeights N (m + 1) k 0 (Unrevealed f R) f c)
    {r : Fin (N + 1)} {L : ℤ} (hL : 3 < L)
    (hc : HasComponentVerticalLevelCrossing c g.1 r L) {a b : Fin (m + 2)} (hab : a ≤ b) :
    ∃ u v : c.supp, u.1.1.2 = a ∧ v.1.1.2 = b ∧ g.1 u = L ∧ g.1 v = L ∧
      ∃ p : (planarGraph D).Path (ι u) (ι v),
        ∀ x ∈ (p : (planarGraph D).Walk (ι u) (ι v)).support,
          ∃ z : c.supp, ι z = x ∧ a ≤ z.1.1.2 ∧ z.1.1.2 ≤ b ∧ L - 1 ≤ g.1 z := by
  obtain ⟨l, v, hstart, hend, hval, hstep⟩ := hc.exists_slice hab
  obtain ⟨p, hp⟩ := exists_planar_ordinary_path_of_level_chain f R c hhalf hf ι hadj g hL v hval hstep
  exact ⟨v 0, v (Fin.last l), hstart, hend, (hval 0).2.2, (hval (Fin.last l)).2.2, p, hp⟩

/-- The ordinary path associated with a rooted high crossing keeps
the prescribed starting face and reaches the top row. -/
theorem exists_planar_rooted_ordinary_crossing (hhalf : 2 * k = N + 1)
    (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    {D : Set Lattice} (ι : c.supp ↪ D)
    (hadj : ∀ u v : c.supp, CylinderFaceAdjacent u.1.1 v.1.1 →
      ColoringAdjacent (ι u).1 (ι v).1)
    (g : cylinderComponentHeights N (m + 1) k 0 (Unrevealed f R) f c)
    {r : Fin (N + 1)} {L : ℤ} (hL : 3 < L)
    (hc : HasComponentVerticalLevelCrossing c g.1 r L) :
    ∃ u v : c.supp, u.1.1 = (r, 0) ∧ v.1.1.2 = Fin.last (m + 1) ∧
      ∃ p : (planarGraph D).Path (ι u) (ι v),
        ∀ x ∈ (p : (planarGraph D).Walk (ι u) (ι v)).support,
          ∃ z : c.supp, ι z = x ∧ L - 1 ≤ g.1 z := by
  obtain ⟨l, v, hu, hv, hval, hstep⟩ := hc
  obtain ⟨p, hp⟩ := exists_planar_ordinary_path_of_level_chain f R c hhalf hf ι hadj g hL v
    (fun i => ⟨Fin.zero_le _, Fin.le_last _, hval i⟩) hstep
  refine ⟨v 0, v (Fin.last l), hu, hv, p, fun x hx => ?_⟩
  obtain ⟨z, hz, _, _, hheight⟩ := hp x hx
  exact ⟨z, hz, hheight⟩

private theorem diagonal_or_eq_of_equal_height {D : Set Lattice} (g : PlanarHeight D)
    {u v : D} (he : g.1 u = g.1 v)
    (hx : |u.1.1 - v.1.1| ≤ 1) (hy : |u.1.2 - v.1.2| ≤ 1) :
    u = v ∨ DiagonalAdjacent u.1 v.1 := by
  have hnot : ¬ ColoringAdjacent u.1 v.1 := by
    intro h
    have hs := g.2.1 (v := u) (w := v) h
    rw [he, sub_self, abs_zero] at hs
    norm_num at hs
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  by_cases hcol : u.1.1 = v.1.1 <;> by_cases hrow : u.1.2 = v.1.2
  · exact Or.inl (Subtype.ext (Prod.ext hcol hrow))
  · exact (hnot ((coloringAdjacent_iff _ _).mpr (Or.inr ⟨hcol, by omega⟩))).elim
  · exact (hnot ((coloringAdjacent_iff _ _).mpr (Or.inl ⟨hrow, by omega⟩))).elim
  · right
    simp only [DiagonalAdjacent, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub]
    omega

/-- After a realized alternating crossing event, each component of the
unrevealed cylinder has the exact uniform law of a finite planar height
domain with fixed values. The embedding preserves rows and nearest-neighbor
edges. The boundary consists of the added exterior faces and the original
anchor if present. The equivalence preserves heights and probabilities.
High level crossings contain planar diagonal crossings of each interval
of rows, allowing repeated successive faces. -/
theorem exists_planar_component_laws (hhalf : 2 * k = N + 1)
    {n : ℕ} (hn : 0 < n) {S : Fin (2 * n) → Fin (N + 1)} {K : ℤ} (hK : 2 < K)
    (hf : f ∈ cylinderHeightFinset N (m + 1) k 0) (hA : HasCylinderAlternatingCrossingsAt f K n S) :
    let R := cylinderAlternatingZeroStarts S
    let U := (cylinderClosedLowerCluster f 1 R)ᶜ
    ∀ c : (cylinderFaceGraph U).ConnectedComponent, ∃ D : Set Lattice, ∃ hD : D.Finite,
      ∃ X : NonnegativeExactBoundary D, ∃ hX : Admissible X.data,
      ∃ ι : c.supp ↪ D, ∃ φ : cylinderComponentHeights N (m + 1) k 0 U f c ≃ SignedHom X.data,
        (∀ u : c.supp, cylinderColumn (N + 1) (ι u).1.1 = u.1.1.1 ∧
          (ι u).1.2 = (u.1.1.2.val : ℤ)) ∧
        (∀ u v : c.supp, CylinderFaceAdjacent u.1.1 v.1.1 ↔
          ColoringAdjacent (ι u).1 (ι v).1) ∧
        (∀ g u, (φ g).1.1 (ι u) = g.1 u) ∧
        (∀ g r (L : ℤ), 3 < L → HasComponentVerticalLevelCrossing c g.1 r L →
          ∀ a b : Fin (m + 2), a ≤ b →
            ∃ (l : ℕ) (v : Fin (l + 1) → D), (v 0).1.2 = (a.val : ℤ) ∧
              (v (Fin.last l)).1.2 = (b.val : ℤ) ∧
              (∀ i, (a.val : ℤ) ≤ (v i).1.2 ∧ (v i).1.2 ≤ (b.val : ℤ) ∧ (φ g).1.1 (v i) = L) ∧
              ∀ i : Fin l, v i.castSucc = v i.succ ∨ DiagonalAdjacent (v i.castSucc).1 (v i.succ).1) ∧
        (∀ v : D, v ∈ X.B ↔ v ∉ Set.range ι ∨ ∃ u : c.supp, u.1.1 = (0, 0) ∧ ι u = v) ∧
        (∀ v ∈ X.B, X.ξ v =
          if ∃ u : c.supp, u.1.1 = (0, 0) ∧ ι u = v then 0 else 2) ∧
        let _ : Fintype D := hD.fintype
        let _ : Admissible X.data := hX
        ∀ A : Set (SignedHom X.data), (planarSignedUniformMeasure X.data).real A =
          (Nat.card {g : cylinderComponentHeights N (m + 1) k 0 U f c // φ g ∈ A} : ℝ) /
            ((cylinderComponentHeights N (m + 1) k 0 U f c).card : ℝ) := by
  let R := cylinderAlternatingZeroStarts (m := m) S
  dsimp only
  intro c
  obtain ⟨e, he, hedges⟩ := exists_planarEmbedding_alternatingExterior hhalf hn hK hf hA
  have hadj (u v : Exterior f R) :
      CylinderFaceAdjacent u.1 v.1 ↔ ColoringAdjacent (e u) (e v) :=
    (hedges u v).trans (coloringAdjacent_iff _ _).symm
  let D := PlanarDomain f R c e
  let X := boundary f R c e
  let φ := componentEquiv f R c e hhalf hf he hadj
  let ι : c.supp ↪ D := ⟨planarFace f R c e, fun u v h => Subtype.ext (Subtype.ext (by
    simpa only [closedFace_planarFace] using (congrArg (closedFace f R c e) h)))⟩
  let _ : Finite D := Finite.of_equiv _ (closedFaceEquiv f R c e)
  have hD : D.Finite := Set.toFinite D
  have hX : Admissible X.data := by
    obtain ⟨g, hg⟩ := cylinderComponentHeights_nonempty 0 _ hf c
    exact ⟨Finite.of_equiv _ φ, ⟨φ ⟨g, hg⟩⟩⟩
  have hroot (v : D) :
      closedFace f R c e v = (0, 0) ↔ ∃ u : c.supp, u.1.1 = (0, 0) ∧ ι u = v := by
    constructor
    · intro hv
      have hvC : closedFace f R c e v ∈ componentFaces f R c := by
        by_contra hnot
        have hvD := closedFaces_outside_unrevealed f R c (closedFace_mem f R c e v) hnot
        rcases closedFace_mem f R c e v with hv' | ⟨u, huv⟩
        · exact hnot hv'
        · have hvalid := (mem_cylinderHeightFinset_iff hhalf 0).mp hf
          have h := cylinderClosedLowerCluster_exterior_height hvalid.2 1 R
            (by simpa only [Unrevealed, Finset.mem_compl, not_not] using hvD)
            (Finset.mem_compl.mp u.1.2) (cylinderFaceAdjacent_symm huv)
          rw [hv, hvalid.1] at h
          norm_num at h
      obtain ⟨u, hu⟩ := hvC
      exact ⟨u, hu.trans hv, planarFace_eq_of_closedFace_eq f R c e v u hu⟩
    · rintro ⟨u, hu, rfl⟩
      exact (closedFace_planarFace f R c e u).trans hu
  have hι (u : c.supp) : cylinderColumn (N + 1) (ι u).1.1 = u.1.1.1 ∧
      (ι u).1.2 = (u.1.1.2.val : ℤ) :=
    he ⟨u.1.1, closedFaces_subset_exterior f R c (Or.inl ⟨u, rfl⟩)⟩
  have hιedge (u v : c.supp) : CylinderFaceAdjacent u.1.1 v.1.1 ↔
      ColoringAdjacent (ι u).1 (ι v).1 := by
    change CylinderFaceAdjacent u.1.1 v.1.1 ↔
      ColoringAdjacent (planarFace f R c e u).1 (planarFace f R c e v).1
    simpa only [closedFace_planarFace] using
      closedFace_adjacent_iff f R c e hadj (planarFace f R c e u) (planarFace f R c e v)
  have hφ (g) (u : c.supp) : (φ g).1.1 (ι u) = g.1 u :=
    extendToPlanar_apply f R c e hhalf hf he hadj g u
  refine ⟨D, hD, X, hX, ι, φ, hι, hιedge, hφ, ?_, ?_, ?_, ?_⟩
  · intro g r L hL hc a b hab
    obtain ⟨l, v, hstart, hend, hval, hstep⟩ := hc.exists_slice hab
    refine ⟨l, ι ∘ v, (hι (v 0)).2.trans (congrArg (fun j => (j.val : ℤ)) hstart),
      (hι (v (Fin.last l))).2.trans (congrArg (fun j => (j.val : ℤ)) hend), ?_, ?_⟩
    · intro i
      change (a.val : ℤ) ≤ (ι (v i)).1.2 ∧ (ι (v i)).1.2 ≤ (b.val : ℤ) ∧
        (φ g).1.1 (ι (v i)) = L
      rw [(hι (v i)).2, hφ g (v i)]
      exact ⟨by exact_mod_cast (hval i).1, by exact_mod_cast (hval i).2.1, (hval i).2.2⟩
    · intro i
      have h := lifted_corner_step_le_one f R c hhalf hf ι (fun w => (hι w).2)
        (fun u v => (hιedge u v).mp) g (by rwa [(hval i.castSucc).2.2]) (hstep i)
      apply diagonal_or_eq_of_equal_height (φ g).1 _ h.1 h.2
      rw [hφ, hφ, (hval i.castSucc).2.2, (hval i.succ).2.2]
  · intro v
    have hi : closedFace f R c e v ∈ componentFaces f R c ↔ v ∈ Set.range ι := by
      constructor
      · rintro ⟨u, hu⟩
        exact ⟨u, planarFace_eq_of_closedFace_eq f R c e v u hu⟩
      · rintro ⟨u, rfl⟩
        exact ⟨u, (closedFace_planarFace f R c e u).symm⟩
    change (closedFace f R c e v ∉ componentFaces f R c ∨
      closedFace f R c e v = (0, 0)) ↔ _
    rw [hi, hroot]
  · intro v _
    change (if closedFace f R c e v = (0, 0) then 0 else 2) = _
    by_cases h : closedFace f R c e v = (0, 0)
    · rw [if_pos h, if_pos ((hroot v).mp h)]
    · rw [if_neg h, if_neg (fun h' => h ((hroot v).mpr h'))]
  · let _ : Fintype D := hD.fintype
    let _ : Admissible X.data := hX
    intro A
    simp only [signedMeasure_real_equiv_count X φ A, Nat.card_eq_fintype_card, Fintype.card_coe]
    rfl


/-- A row interval in the planar lift has at most as many faces as that
row of the cylinder component. Projection is injective on the interval
because the lift assigns a unique face to each cylinder face. -/
theorem lifted_row_interval_card_le {N m : ℕ}
    {D : Finset (Fin (N + 1) × Fin (m + 2))} (c : (cylinderFaceGraph D).ConnectedComponent)
    (j : Fin (m + 2)) (e : c.supp → Lattice)
    (he : ∀ u, (e u).2 = (u.1.1.2.val : ℤ))
    {a b : ℤ} (hI : ∀ x ∈ Finset.Icc a b, ∃ u : c.supp, e u = (x, (j.val : ℤ))) :
    (b + 1 - a).toNat ≤ (cylinderComponentRow c j).card := by
  let I := Finset.Icc a b
  have h (x : I) := hI x.1 x.2
  choose u hu using h
  have hr (x : I) : (u x).1.1.2 = j := by
    have hh := he (u x)
    rw [hu x] at hh
    dsimp only at hh
    apply Fin.ext
    exact_mod_cast hh.symm
  let f (x : I) : cylinderComponentRow c j := ⟨(u x).1.1.1, by
    simp only [cylinderComponentRow, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨u x, Prod.ext rfl (hr x)⟩⟩
  have hinj : Function.Injective f := by
    intro x y heq
    have hc : (u x).1.1.1 = (u y).1.1.1 := congrArg (fun z : cylinderComponentRow c j => z.1) heq
    have huv : u x = u y := Subtype.ext (Subtype.ext (Prod.ext hc ((hr x).trans (hr y).symm)))
    apply Subtype.ext
    exact congrArg Prod.fst ((hu x).symm.trans ((congrArg e huv).trans (hu y)))
  simpa only [I, Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc] using
    Nat.card_le_card_of_injective f hinj

/-- The narrow-row count puts any contiguous lifted entrance into the
slit width used in (4.8), with allowance for two incident end faces. -/
theorem exists_even_shift_of_narrow_row {N m R s : ℕ} (hR : 39168 ≤ R) (hs : 0 < s)
    (hN : N + 1 = s * (4 * (R / 39168)))
    {D : Finset (Fin (N + 1) × Fin (m + 2))} (c : (cylinderFaceGraph D).ConnectedComponent)
    (j : Fin (m + 2)) (e : c.supp → Lattice)
    (he : ∀ u, (e u).2 = (u.1.1.2.val : ℤ))
    (hnarrow : s * (cylinderComponentRow c j).card ≤ 12 * (N + 1))
    {a b : ℤ} (hab : a ≤ b) (hI : ∀ x ∈ Finset.Icc a b, ∃ u : c.supp, e u = (x, (j.val : ℤ))) :
    ∃ left : ℤ, Even left ∧ ∀ x ∈ Set.Icc (a - 1) (b + 1),
      x - left ∈ Set.Icc 0 (2 * ((R : ℤ) / 408)) := by
  have hsN : s * (cylinderComponentRow c j).card ≤ s * (48 * (R / 39168)) := by
    refine hnarrow.trans_eq ?_
    rw [hN]
    ring
  have hcard := (lifted_row_interval_card_le c j e he hI).trans (Nat.le_of_mul_le_mul_left hsN hs)
  have hlen : b + 1 - a ≤ 48 * ((R : ℤ) / 39168) := by
    have hlen' : ((b + 1 - a).toNat : ℤ) ≤ 48 * ((R : ℤ) / 39168) := by exact_mod_cast hcard
    rwa [Int.toNat_of_nonneg (by omega)] at hlen'
  have hdiv : 1 ≤ (R : ℤ) / 39168 := by omega
  have hwidth : 96 * ((R : ℤ) / 39168) ≤ (R : ℤ) / 408 := by omega
  let left := 2 * ((a - 1) / 2)
  refine ⟨left, ⟨(a - 1) / 2, by dsimp [left]; omega⟩, ?_⟩
  intro x hx
  obtain ⟨hxl, hxr⟩ := hx
  exact ⟨by dsimp [left]; omega, by dsimp [left]; omega⟩

end

end SquareIce.RaySpinka.DCKMOCylinderComponentLaw
