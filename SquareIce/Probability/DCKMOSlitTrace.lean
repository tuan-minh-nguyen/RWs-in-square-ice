import SquareIce.Probability.DCKMOSlitBoundary
import SquareIce.Probability.DCKMODomainChange

/-!
# Boundary traces for enlargements of the slit domain

We raise the height between the two low paths to the two-valued
checkerboard floor. The result can be pasted to the flat height on
either enlargement. Its trace is the least admissible nonnegative
trace agreeing with the enlarged domain on the common boundary.
This supplies the boundary data of DCKMO Corollary 2.7 in the proof of
Lemma 3.5 (DOI 10.4171/JEMS/1436), in the height normalization with
floor zero.
-/

set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory SimpleGraph
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOQuadParity
open SquareIce.RaySpinkaPlanarFKG

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

private theorem zeroFloor_le_at {D : Set Lattice} (hD : OddParityPropagating D)
    (h : PlanarHeight D) {u : D} (hu : 0 ≤ h.1 u) : levelFloorValue 0 u ≤ h.1 u := by
  by_cases hv : EvenVertex u.1
  · simpa [levelFloorValue, hv] using hu
  · have ho := odd_height_value_of_oddParityPropagating hD h u hv
    obtain ⟨j, hj⟩ := ho
    simp [levelFloorValue, hv]
    omega

private theorem le_zeroFloor_at_of_le_one {D : Set Lattice} (h : PlanarHeight D)
    {u : D} (hu : h.1 u ≤ 1) : h.1 u ≤ levelFloorValue 0 u := by
  by_cases hv : EvenVertex u.1
  · obtain ⟨j, hj⟩ := h.2.2 u hv
    simp [levelFloorValue, hv]
    omega
  · simpa [levelFloorValue, hv] using hu

private theorem exists_boundary_walk {V : Set Lattice} [Fintype (generatedFaceDomain V)]
    (u : generatedFaceDomain V) :
    ∃ v ∈ generatedFaceBoundary V, Nonempty ((planarGraph (generatedFaceDomain V)).Walk u v) := by
  classical
  let D := generatedFaceDomain V
  let S : Finset D := Finset.univ.filter ((planarGraph D).Reachable u)
  have hS : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.rfl⟩⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image S (fun v : D => v.1.1) hS
  have hreach := (Finset.mem_filter.mp hv).2
  have hout : east v.1 ∉ D := by
    intro he
    let w : D := ⟨east v.1, he⟩
    have hadj : (planarGraph D).Adj v w := Or.inl rfl
    have hw : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach.trans hadj.reachable⟩
    have hle := hmax w hw
    change v.1.1 + 1 ≤ v.1.1 at hle
    omega
  exact ⟨v, mem_generatedFaceBoundary_of_adjacent_outside v hout (Or.inl rfl), hreach⟩

private theorem abs_sub_le_walk_length {D : Set Lattice} (h : PlanarHeight D)
    {u v : D} (w : (planarGraph D).Walk u v) :
    |h.1 u - h.1 v| ≤ (w.length : ℤ) := by
  induction w with
  | nil => simp
  | @cons x y z hxy q ih =>
    have hu := h.2.1 hxy
    have hle := (abs_sub_le (h.1 x) (h.1 y) (h.1 z)).trans (add_le_add hu.le ih)
    rw [Walk.length_cons, Nat.cast_succ, add_comm]
    exact hle

/-- A realised nonnegative trace on a finite generated domain is
admissible. Each face has a walk to a prescribed face and therefore
has only finitely many possible heights. -/
theorem generatedFace_exactBoundary_admissible {V : Set Lattice}
    [Fintype (generatedFaceDomain V)] (h : PlanarHeight (generatedFaceDomain V))
    (h₀ : ∀ x ∈ generatedFaceBoundary V, 0 ≤ h.1 x) :
    Admissible (⟨generatedFaceBoundary V, h.1, h₀⟩ :
      NonnegativeExactBoundary (generatedFaceDomain V)).data := by
  classical
  let D := generatedFaceDomain V
  let X : NonnegativeExactBoundary D := ⟨generatedFaceBoundary V, h.1, h₀⟩
  choose v hv hw using (fun u : D => exists_boundary_walk u)
  let p (u : D) := (hw u).some
  let M (u : D) : ℤ := |h.1 (v u)| + (p u).length
  let F (u : D) := Set.Icc (-(M u)) (M u)
  let _ : ∀ u : D, Finite (F u) := fun _ => Set.finite_Icc _ _
  have hbox (g : SignedHom X.data) (u : D) : g.1.1 u ∈ F u := by
    have he := (X.signedCondition_data_iff g.1).mp g.2 _ (hv u)
    have hd := abs_sub_le_walk_length g.1 (p u)
    change g.1.1 (v u) = h.1 (v u) at he
    have hM : |g.1.1 u| ≤ M u := by
      calc
        |g.1.1 u| = |(g.1.1 u - g.1.1 (v u)) + g.1.1 (v u)| := by rw [sub_add_cancel]
        _ ≤ |g.1.1 u - g.1.1 (v u)| + |g.1.1 (v u)| := abs_add_le _ _
        _ ≤ ((p u).length : ℤ) + |h.1 (v u)| := add_le_add hd (by rw [he])
        _ = M u := by simp only [M, add_comm]
    exact abs_le.mp hM
  refine ⟨?_, ⟨⟨h, (X.signedCondition_data_iff h).mpr (fun _ _ => rfl)⟩⟩⟩
  exact Finite.of_injective (fun g : SignedHom X.data => fun u : D => (⟨g.1.1 u, hbox g u⟩ : F u))
    (fun g g' he => Subtype.ext (Subtype.ext (funext fun u => congrArg Subtype.val (congrFun he u))))

private theorem mem_paths_of_boundary_off_rows {a b c d : Lattice}
    (L : latticeGraph.Walk a b) (R : latticeGraph.Walk c d)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2)
    (hγ : (stripBetweenCycle L R hac hbd ha hb).IsCycle)
    (x : generatedFaceDomain (latticeCycleInterior (stripBetweenCycle L R hac hbd ha hb)))
    (hx : x ∈ generatedFaceBoundary (latticeCycleInterior (stripBetweenCycle L R hac hbd ha hb)))
    (h₀ : x.1.2 ≠ a.2) (h₁ : x.1.2 ≠ b.2) :
    x.1 ∈ L.support ∨ x.1 ∈ R.support := by
  let γ := stripBetweenCycle L R hac hbd ha hb
  let _ : Fintype (latticeCycleInterior γ) := (latticeCycleInterior_finite γ).fintype
  have hs := (mem_generatedFaceBoundary_latticeCycleInterior_iff γ hγ x).mp hx
  simp only [γ, stripBetweenCycle, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hs
  rcases hs with (h | h) | h | h
  · exact Or.inl h
  · exact (h₁ ((mem_stripRowPath_support hbd hb x.1).mp h).2).elim
  · exact Or.inr h
  · exact (h₀ ((mem_stripRowPath_support hac ha x.1).mp h).2).elim

/-- Raise and paste the traces required for the enlargement step. The
inner height is in the normalization with low paths at height at most
one. The nonnegative comparison law on the outer domain agrees with
the raised trace on the common boundary, and has the flat height on
faces outside the inner domain. -/
theorem exists_slit_raised_exactBoundaries {a b c d : Lattice}
    (L : latticeGraph.Walk a b) (R : latticeGraph.Walk c d)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2)
    (hγ : (stripBetweenCycle L R hac hbd ha hb).IsCycle)
    {V W : Set Lattice} (hV : V = latticeCycleInterior (stripBetweenCycle L R hac hbd ha hb))
    (hVW : V ⊆ W)
    [Fintype (generatedFaceDomain V)] [Fintype (generatedFaceDomain W)]
    (hrowsV : ∀ x ∈ generatedFaceDomain V, a.2 ≤ x.2 ∧ x.2 ≤ b.2)
    (hrowsW : ∀ x ∈ generatedFaceDomain W, a.2 ≤ x.2 ∧ x.2 ≤ b.2)
    (g : PlanarHeight (generatedFaceDomain V))
    (hlo : ∀ x : generatedFaceDomain V, x.1 ∈ L.support ∨ x.1 ∈ R.support → g.1 x ≤ 1)
    {K : ℤ} (hK : 1 ≤ K) (hhi : ∀ x ∈ generatedFaceBoundary V, g.1 x ≤ K) :
    let D := generatedFaceDomain V
    let E := generatedFaceDomain W
    let i := generatedFaceDomain_mono hVW
    ∃ (X : NonnegativeExactBoundary E) (Y : NonnegativeExactBoundary D),
      Admissible X.data ∧ Admissible Y.data ∧
      X.B = generatedFaceBoundary W ∧ Y.B = generatedFaceBoundary V ∧
      (∀ x ∈ X.B, X.ξ x ≤ K) ∧
      (∀ x : E, x.1 ∉ D → X.ξ x = levelFloorValue 0 x) ∧
      (∀ x : D, Y.ξ x = max (g.1 x) (levelFloorValue 0 x)) ∧
      X.IsMinimalRestrictedBoundary i Y := by
  classical
  subst V
  intro D E i
  let V := latticeCycleInterior (stripBetweenCycle L R hac hbd ha hb)
  let Z := g ⊔ levelFloor 0
  let B : Set D := {u | g.1 u ≤ levelFloorValue 0 u}
  have hsep (u : D) (v : E) (hv : v.1 ∉ D) (hadj : ColoringAdjacent u.1 v.1) : u ∈ B :=
    le_zeroFloor_at_of_le_one g (hlo u (mem_stripBetween_paths_of_adjacent_outside L R
      hac hbd ha hb hγ rfl hrowsV u.2 hv (hrowsW _ v.2) hadj))
  have hmatch (u : D) (hu : u ∈ B) : Z.1 u = (levelFloor (D := E) 0).1 (Set.inclusion i u) :=
    max_eq_right hu
  let H := planarHeightPaste i B hsep (levelFloor 0) Z hmatch
  have hIn (u : D) : H.1 (Set.inclusion i u) = Z.1 u :=
    planarHeightPaste_apply_inside i B hsep (levelFloor 0) Z hmatch u
  have hOut (v : E) (hv : v.1 ∉ D) : H.1 v = levelFloorValue 0 v :=
    planarHeightPaste_apply_outside i B hsep (levelFloor 0) Z hmatch v hv
  have hZ (x : D) : 0 ≤ Z.1 x := (le_levelFloorValue 0 x).trans (le_max_right _ _)
  have hH (x : E) : 0 ≤ H.1 x := by
    by_cases hx : x.1 ∈ D
    · change 0 ≤ H.1 (Set.inclusion i (⟨x.1, hx⟩ : D))
      rw [hIn]
      exact hZ _
    · rw [hOut x hx]
      exact le_levelFloor _ _
  let X : NonnegativeExactBoundary E := ⟨generatedFaceBoundary W, H.1, fun x _ => hH x⟩
  let Y : NonnegativeExactBoundary D := ⟨generatedFaceBoundary V, Z.1, fun x _ => hZ x⟩
  refine ⟨X, Y, generatedFace_exactBoundary_admissible H (fun x _ => hH x),
    generatedFace_exactBoundary_admissible Z (fun x _ => hZ x), rfl, rfl, ?_, ?_, fun _ => rfl, ?_⟩
  · intro x hx
    change x ∈ generatedFaceBoundary W at hx
    change H.1 x ≤ K
    by_cases hxD : x.1 ∈ D
    · let u : D := ⟨x.1, hxD⟩
      have hu := mem_generatedFaceBoundary_of_outer_boundary hVW u hx
      change H.1 (Set.inclusion i u) ≤ K
      rw [hIn]
      exact max_le (hhi u hu) ((levelFloorValue_le_add_one 0 u).trans (by simpa using hK))
    · rw [hOut x hxD]
      exact (levelFloor_le_add_one 0 x).trans (by simpa using hK)
  · intro x hx
    exact hOut x hx
  · constructor
    · intro u _ _
      exact (hIn u).symm
    · intro f hf hshared u hu
      by_cases hs : Set.inclusion i u ∈ X.B
      · rw [hshared u hu hs]
        exact (hIn u).symm.le
      · have h₀ : u.1.2 ≠ a.2 := fun h =>
          hs (mem_generatedFaceBoundary_of_extremal_row hrowsW (Set.inclusion i u) (Or.inl h))
        have h₁ : u.1.2 ≠ b.2 := fun h =>
          hs (mem_generatedFaceBoundary_of_extremal_row hrowsW (Set.inclusion i u) (Or.inr h))
        have hlow := hlo u (mem_paths_of_boundary_off_rows L R hac hbd ha hb hγ u hu h₀ h₁)
        change max (g.1 u) (levelFloorValue 0 u) ≤ f.1 u
        rw [max_eq_right (le_zeroFloor_at_of_le_one g hlow)]
        exact zeroFloor_le_at (oddParityPropagating_generatedFaceDomain V) f (hf u hu)

end SquareIce.RaySpinka.DCKMOBoundaryPushing
