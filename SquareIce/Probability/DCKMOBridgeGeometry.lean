import SquareIce.Probability.DCKMOSlitBoundary
import SquareIce.Probability.DCKMOQuadCrossings

/-!
# The quad between the two crossings

The two crossings and the row segments between their endpoints form
the boundary of the generated domain. If there is no high crossing
between the rows, there is a low crossing between the two paths.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinka.HeightRSW SquareIce.DCKMOQuadParity

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

private theorem generatedFaceQuad_low_ordinary_crossing_of_ambient
    {V : Set Lattice} [Fintype V] {a b c d : Lattice}
    (ab : latticeGraph.Walk a b) (bc : latticeGraph.Walk b c)
    (cd : latticeGraph.Walk c d) (da : latticeGraph.Walk d a)
    (had : a ≠ d) (hcb : c ≠ b)
    (hγ : (ab.append (bc.append (cd.append da))).IsCycle)
    (hE : (ab.append (bc.append (cd.append da))).edges.toFinset = ambientGeneratedFaceBoundaryEdges V)
    (h : generatedFaceDomain V → ℤ) (t : ℤ)
    (hstep : ∀ x y, (generatedFaceGraph V).Adj x y → |h x - h y| = 1)
    (hhigh : ¬ Crossing Set.univ {x | x.1 ∈ ab.support} {x | x.1 ∈ cd.support}
      (generatedFaceGraph V).Adj (fun x => t ≤ h x)) :
    Crossing Set.univ {x | x.1 ∈ bc.support} {x | x.1 ∈ da.support}
      (generatedFaceGraph V).Adj (fun x => h x ≤ t) := by
  classical
  let γ := ab.append (bc.append (cd.append da))
  have he (e : Sym2 Lattice) (he : e ∈ γ.edges) : e ∈ ambientGeneratedFaceBoundaryEdges V :=
    hE ▸ List.mem_toFinset.mpr he
  have lift {x y : Lattice} (p : latticeGraph.Walk x y) (hep : p.edges ⊆ γ.edges)
      (hsp : p.support ⊆ γ.support) :
      ∃ q : (generatedFaceGraph V).Walk
        ⟨x, by
          obtain ⟨e, he', he''⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hγ.not_nil).mp
            (hsp p.start_mem_support)
          exact mem_generatedFaceDomain_of_ambient_boundary (he e he') he''⟩
        ⟨y, by
          obtain ⟨e, he', he''⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hγ.not_nil).mp
            (hsp p.end_mem_support)
          exact mem_generatedFaceDomain_of_ambient_boundary (he e he') he''⟩,
        q.map (generatedFaceGraphInclusion V) = p := by
    have hD (z : Lattice) (hz : z ∈ p.support) : z ∈ generatedFaceDomain V := by
      obtain ⟨e, he', he''⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hγ.not_nil).mp (hsp hz)
      exact mem_generatedFaceDomain_of_ambient_boundary (he e he') he''
    exact exists_lift_generatedFaceBoundaryWalk p hD (fun e h => he e (hep h))
  obtain ⟨AB, hAB⟩ := lift ab
    (fun e h => by simp only [γ, Walk.edges_append, List.mem_append]; exact Or.inl h)
    (fun x h => by simp only [γ, Walk.mem_support_append_iff]; exact Or.inl h)
  obtain ⟨BC, hBC⟩ := lift bc
    (fun e h => by simp only [γ, Walk.edges_append, List.mem_append]; exact Or.inr (Or.inl h))
    (fun x h => by simp only [γ, Walk.mem_support_append_iff]; exact Or.inr (Or.inl h))
  obtain ⟨CD, hCD⟩ := lift cd
    (fun e h => by simp only [γ, Walk.edges_append, List.mem_append]; exact Or.inr (Or.inr (Or.inl h)))
    (fun x h => by simp only [γ, Walk.mem_support_append_iff]; exact Or.inr (Or.inr (Or.inl h)))
  obtain ⟨DA, hDA⟩ := lift da
    (fun e h => by simp only [γ, Walk.edges_append, List.mem_append]; exact Or.inr (Or.inr (Or.inr h)))
    (fun x h => by simp only [γ, Walk.mem_support_append_iff]; exact Or.inr (Or.inr (Or.inr h)))
  let Γ := AB.append (BC.append (CD.append DA))
  have hm : Γ.map (generatedFaceGraphInclusion V) = γ := by
    simp only [Γ, γ, Walk.map_append, hAB, hBC, hCD, hDA]
    rfl
  have hΓ : Γ.IsCycle := Walk.IsCycle.of_map (hm.symm ▸ (show γ.IsCycle from hγ))
  have hΓE := edges_toFinset_eq_generatedFaceBoundaryEdges_of_map Γ
    ((congrArg (fun p : latticeGraph.Walk a a => p.edges.toFinset) hm).trans hE)
  have hs {x y : generatedFaceDomain V} {p : (generatedFaceGraph V).Walk x y}
      {w : latticeGraph.Walk x.1 y.1} (he : p.map (generatedFaceGraphInclusion V) = w) :
      {z | z ∈ p.support} = {z : generatedFaceDomain V | z.1 ∈ w.support} := by
    ext z
    change z ∈ p.support ↔ z.1 ∈ w.support
    have hmap : p.support.map Subtype.val = w.support :=
      (Walk.support_map (generatedFaceGraphInclusion V) p).symm.trans (congrArg Walk.support he)
    rw [← hmap, List.mem_map]
    exact ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨w, hw, hwz⟩ => Subtype.ext hwz ▸ hw⟩
  have hl := generatedFaceQuad_low_ordinary_crossing AB BC CD DA
    (fun h => had (congrArg Subtype.val h)) (fun h => hcb (congrArg Subtype.val h))
    hΓ hΓE h t hstep (by simpa only [hs hAB, hs hCD] using hhigh)
  simpa only [hs hBC, hs hDA] using hl

/-- The low crossing of the quad between two disjoint paths joins
the paths when there is no high crossing between the two rows. -/
theorem stripBetween_low_bridge_of_no_high_crossing {a b c d : Lattice}
    (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2) (hab : a.2 < b.2)
    (hγ : (stripBetweenCycle p q hac hbd ha hb).IsCycle) :
    let V := latticeCycleInterior (stripBetweenCycle p q hac hbd ha hb)
    ∀ (h : generatedFaceDomain V → ℤ) (t : ℤ),
      (∀ x y, (generatedFaceGraph V).Adj x y → |h x - h y| = 1) →
      (¬ Crossing Set.univ {x | x.1 ∈ (stripRowPath hac ha).support}
        {x | x.1 ∈ (stripRowPath hbd hb).support} (generatedFaceGraph V).Adj (fun x => t ≤ h x)) →
      Crossing Set.univ {x | x.1 ∈ q.support} {x | x.1 ∈ p.support}
        (generatedFaceGraph V).Adj (fun x => h x ≤ t) := by
  classical
  intro V h t hstep hhigh
  let γ := stripBetweenCycle p q hac hbd ha hb
  let U := stripRowPath hac ha
  let W := stripRowPath hbd hb
  let _ : Fintype V := (latticeCycleInterior_finite γ).fintype
  have hrev : U.append (q.append (W.reverse.append p.reverse)) = γ.reverse := by
    simp only [γ, stripBetweenCycle, Walk.reverse_append, Walk.reverse_reverse, Walk.append_assoc, U, W]
  have hE : (U.append (q.append (W.reverse.append p.reverse))).edges.toFinset =
      ambientGeneratedFaceBoundaryEdges V := by
    rw [hrev, Walk.edges_reverse, List.toFinset_reverse]
    exact (ambientGeneratedFaceBoundaryEdges_latticeCycleInterior γ hγ.isTrail).symm
  have hl := generatedFaceQuad_low_ordinary_crossing_of_ambient U q W.reverse p.reverse
    (fun he => (ne_of_lt hab) (congrArg Prod.snd he))
    (fun he => (ne_of_lt (show c.2 < d.2 by omega)).symm (congrArg Prod.snd he))
    (hrev.symm ▸ hγ.reverse) hE h t hstep
    (by simpa only [U, W, Walk.support_reverse, List.mem_reverse] using hhigh)
  simpa only [Walk.support_reverse, List.mem_reverse] using hl

/-- All boundary faces between the two crossings lie on a path or
between the endpoints of the two paths on one of the rows. -/
theorem stripBetween_boundary_cases {a b c d : Lattice}
    (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2)
    (hγ : (stripBetweenCycle p q hac hbd ha hb).IsCycle) :
    let V := latticeCycleInterior (stripBetweenCycle p q hac hbd ha hb)
    ∀ x : generatedFaceDomain V, x ∈ generatedFaceBoundary V →
      (x.1 ∈ p.support ∨ x.1 ∈ q.support) ∨
        (x.1.1 ∈ Set.Icc a.1 c.1 ∧ x.1.2 = a.2) ∨ (x.1.1 ∈ Set.Icc b.1 d.1 ∧ x.1.2 = b.2) := by
  intro V x hx
  let γ := stripBetweenCycle p q hac hbd ha hb
  let _ : Fintype V := (latticeCycleInterior_finite γ).fintype
  have hs := (mem_generatedFaceBoundary_latticeCycleInterior_iff γ hγ x).mp hx
  simp only [γ, stripBetweenCycle, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hs
  rcases hs with (h | h) | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inr ((mem_stripRowPath_support hbd hb x.1).mp h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl ((mem_stripRowPath_support hac ha x.1).mp h))

/-- The two paths belong to the boundary of their generated quad. -/
theorem stripBetween_path_mem_boundary {a b c d : Lattice}
    (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2)
    (hγ : (stripBetweenCycle p q hac hbd ha hb).IsCycle)
    (x : Lattice) (hx : x ∈ p.support ∨ x ∈ q.support) :
    let V := latticeCycleInterior (stripBetweenCycle p q hac hbd ha hb)
    ∃ z : generatedFaceDomain V, z.1 = x ∧ z ∈ generatedFaceBoundary V := by
  classical
  intro V
  let γ := stripBetweenCycle p q hac hbd ha hb
  let _ : Fintype V := (latticeCycleInterior_finite γ).fintype
  have hs : x ∈ γ.support := by
    simp only [γ, stripBetweenCycle, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse]
    exact hx.elim (fun hx => Or.inl (Or.inl hx)) (fun hx => Or.inr (Or.inl hx))
  obtain ⟨e, he, hex⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hγ.not_nil).mp hs
  have hE : e ∈ ambientGeneratedFaceBoundaryEdges V :=
    (ambientGeneratedFaceBoundaryEdges_latticeCycleInterior γ hγ.isTrail).symm ▸ List.mem_toFinset.mpr he
  let z : generatedFaceDomain V := ⟨x, mem_generatedFaceDomain_of_ambient_boundary hE hex⟩
  exact ⟨z, rfl, (mem_generatedFaceBoundary_latticeCycleInterior_iff γ hγ z).mpr hs⟩

end SquareIce.RaySpinka.DCKMOBoundaryPushing
