import SquareIce.Probability.DCKMOCycleInterior
import SquareIce.Probability.RaySpinkaHeightRSWMechanisms

set_option warningAsError true

/-!
# The complementary crossing on a generated square-cell quad

We apply the finite parity argument to the source edges and the four ordered
boundary walks. We obtain the low diagonal crossing in the absence of the
ordinary high crossing, and turn it into the ordinary low crossing used in
DCKMO Lemma 3.3 by inserting the intermediate face of each diagonal step.
-/

open SquareIce Environment InfiniteVolume
open SimpleGraph
open SquareIce.RaySpinka.HeightRSW SquareIce.RaySpinkaGeneralHeight

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- The list formulation of a crossing is equivalent to a graph walk
whose vertices satisfy the crossing predicate. -/
theorem crossing_iff_walk {X : Type*} (G : SimpleGraph X) (A B : List X) (P : X → Prop) :
    Crossing Set.univ {u | u ∈ A} {v | v ∈ B} G.Adj P ↔
      ∃ u ∈ A, ∃ v ∈ B, ∃ w : G.Walk u v, ∀ x ∈ w.support, P x := by
  constructor
  · rintro ⟨l, hn, hu, hv, hl, hc⟩
    refine ⟨l.head hn, hu, l.getLast hn, hv, Walk.ofSupport l hn hc, ?_⟩
    rw [Walk.support_ofSupport]
    exact fun x hx => (hl x hx).2
  · rintro ⟨u, hu, v, hv, w, hw⟩
    refine ⟨w.support, Walk.support_ne_nil w, ?_, ?_,
      fun x hx => ⟨Set.mem_univ x, hw x hx⟩, w.isChain_adj_support⟩
    · simpa only [Walk.head_support, Set.mem_ofPred_eq] using hu
    · simpa only [Walk.getLast_support, Set.mem_ofPred_eq] using hv

private theorem exists_low_ordinary_walk {V : Set Lattice}
    (h : generatedFaceDomain V → ℤ) (k : ℤ)
    (hstep : ∀ x y, (generatedFaceGraph V).Adj x y → |h x - h y| = 1)
    {u v : generatedFaceDomain V} (p : (generatedFaceDiagonalGraph V).Walk u v)
    (hp : ∀ x ∈ p.support, h x < k) :
    ∃ w : (generatedFaceGraph V).Walk u v, ∀ x ∈ w.support, h x ≤ k := by
  induction p with
  | nil =>
    exact ⟨.nil, fun x hx => (hp x hx).le⟩
  | @cons u v w huv p ih =>
    obtain ⟨q, hq⟩ := ih (fun x hx => hp x (by simp [hx]))
    have hu := hp u (by simp)
    obtain ⟨_, z, huz, hzv⟩ := huv
    refine ⟨.cons huz (.cons hzv q), ?_⟩
    intro x hx
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with hxu | hxz | hx
    · rw [hxu]
      exact hu.le
    · rw [hxz]
      have hd := (abs_le.mp (hstep u z huz).le).1
      omega
    · exact hq x hx

section

variable {V : Set Lattice} [Fintype V]
variable {a b c d : generatedFaceDomain V}
variable (ab : (generatedFaceGraph V).Walk a b) (bc : (generatedFaceGraph V).Walk b c)
variable (cd : (generatedFaceGraph V).Walk c d) (da : (generatedFaceGraph V).Walk d a)

/-- The existence direction of DCKMO Remark 3.2 on the generated graph.
The four walks form the simple boundary of the quad. -/
theorem generatedFaceQuad_low_diagonal_crossing (had : a ≠ d) (hcb : c ≠ b)
    (hcycle : (ab.append (bc.append (cd.append da))).IsCycle)
    (hboundary : (ab.append (bc.append (cd.append da))).edges.toFinset =
      generatedFaceBoundaryEdges V)
    (h : generatedFaceDomain V → ℤ) (k : ℤ)
    (hstep : ∀ x y, (generatedFaceGraph V).Adj x y → |h x - h y| = 1)
    (hhigh : ¬ Crossing Set.univ {x | x ∈ ab.support} {x | x ∈ cd.support}
      (generatedFaceGraph V).Adj (fun x => k ≤ h x)) :
    Crossing Set.univ {x | x ∈ bc.support} {x | x ∈ da.support}
      (generatedFaceDiagonalGraph V).Adj (fun x => h x < k) := by
  classical
  rw [crossing_iff_walk] at hhigh ⊢
  apply SquareIce.DCKMOQuadParity.exists_low_crossing_of_no_high_crossing
    ab bc cd da had hcb hcycle Finset.univ (generatedFaceCell V) (fun p _ => generatedFaceCell_isTrail V p)
    ((oddIncidenceEdges_generatedFaceCell V).trans hboundary.symm) h k hstep _ hhigh
  exact fun p _ _ hx _ hy hp => generatedFaceCell_sameParity V p h hstep hx hy hp

/-- Absence of the high crossing forces an ordinary crossing at heights at
most `k`. This is the implication used for DCKMO's half-probability bound. -/
theorem generatedFaceQuad_low_ordinary_crossing (had : a ≠ d) (hcb : c ≠ b)
    (hcycle : (ab.append (bc.append (cd.append da))).IsCycle)
    (hboundary : (ab.append (bc.append (cd.append da))).edges.toFinset =
      generatedFaceBoundaryEdges V)
    (h : generatedFaceDomain V → ℤ) (k : ℤ)
    (hstep : ∀ x y, (generatedFaceGraph V).Adj x y → |h x - h y| = 1)
    (hhigh : ¬ Crossing Set.univ {x | x ∈ ab.support} {x | x ∈ cd.support}
      (generatedFaceGraph V).Adj (fun x => k ≤ h x)) :
    Crossing Set.univ {x | x ∈ bc.support} {x | x ∈ da.support}
      (generatedFaceGraph V).Adj (fun x => h x ≤ k) := by
  have hlow := generatedFaceQuad_low_diagonal_crossing ab bc cd da had hcb hcycle hboundary h k hstep hhigh
  rw [crossing_iff_walk] at hlow ⊢
  obtain ⟨u, hu, v, hv, p, hp⟩ := hlow
  exact ⟨u, hu, v, hv, exists_low_ordinary_walk h k hstep p hp⟩

end

/-- The rectangle or quad boundary arcs may be given as ambient lattice walks. -/
theorem generatedFaceQuad_low_ordinary_crossing_of_ambient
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

end SquareIce.RaySpinka.DCKMOBoundaryPushing

