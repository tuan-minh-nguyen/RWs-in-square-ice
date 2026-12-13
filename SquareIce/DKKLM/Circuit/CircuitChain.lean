import SquareIce.Components.Annuli.ContinuousSquareAnnulus
import SquareIce.TorusLimit.FilledPlanarRegion
import SquareIce.TorusLimit.PartialCircuitBlocking
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Combinatorics.SimpleGraph.Paths

set_option autoImplicit false
set_option warningAsError true

/-!
# Connecting successive square-annulus circuits

We use the geometry of Duminil-Copin, Kozlowski, Lammers and Manolescu,
Remark 16.2 and Lemma 19.1, arXiv:2603.06268v1. Consecutive circuits in
squares of outer radius twice their inner radius have a common even face
when the centre separation equals the outer radius. Circuits of a common
sign then give a path using their vertices.
-/

open Set SquareIce InfiniteVolume TorusLimit
open SquareIce.RaySpinka.PlanarDuality

namespace SquareIce.DKKLMCircuitChain

open PartialCircuitBlocking

private theorem interior_of_mem_preconnected {P : Pick.LatticePolygon} {T : Set (ℝ × ℝ)}
    (hT : IsPreconnected T) (hTP : T ⊆ P.boundaryᶜ) {x y : ℝ × ℝ}
    (hx : x ∈ T) (hxI : x ∈ boundedComplementInterior P) (hy : y ∈ T) :
    y ∈ boundedComplementInterior P :=
  ⟨hTP hy, connectedComponentIn_eq (hT.subset_connectedComponentIn hx hTP hy) ▸ hxI.2⟩

/-- The interior of a circuit around the centre contains the closed inner
square. -/
theorem closedBall_subset_interior
    {h : Lattice → ℤ} {s : ℤ} {γ : List Lattice} (C : SignedAgreementCircuit h s γ)
    {x : ℝ × ℝ} {r R : ℝ} (hr : 0 ≤ r)
    (hC : (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r R)
    (hx : x ∈ boundedComplementInterior (agreementCircuitPolygon C)) :
    Metric.closedBall x r ⊆ boundedComplementInterior (agreementCircuitPolygon C) := by
  intro y hy
  refine interior_of_mem_preconnected (convex_closedBall x r).isPreconnected ?_
    (Metric.mem_closedBall_self hr) hx hy
  intro z hz hzB
  have hrz := (hC hzB).1
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hz
  exact (not_lt_of_ge hz) hrz

/-- The outer closed square containing the boundary bounds the bounded
interior by the corresponding open square. -/
theorem interior_subset_ball {P : Pick.LatticePolygon}
    {x : ℝ × ℝ} {R : ℝ} (hB : P.boundary ⊆ Metric.closedBall x R) :
    boundedComplementInterior P ⊆ Metric.ball x R := by
  have hclosed : boundedComplementInterior P ⊆ Metric.closedBall x R := fun _ hz =>
    connectedComponentIn_subset_closedBall_of_isBounded hB hz.2 (mem_connectedComponentIn hz.1)
  have hopen : IsOpen (boundedComplementInterior P) := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hcomponent := (Pick.boundary_isClosed P).isOpen_compl.connectedComponentIn (x := z)
    apply Filter.mem_of_superset (hcomponent.mem_nhds (mem_connectedComponentIn hz.1))
    intro p hp
    exact ⟨connectedComponentIn_subset _ _ hp, connectedComponentIn_eq hp ▸ hz.2⟩
  rw [← interior_closedBall' x R]
  exact interior_maximal hclosed hopen

/-- A path that reaches the closed inner square and also leaves the outer
square must meet the annular circuit at an even face. -/
theorem exists_common_vertex_of_inner_square_and_exterior
    {h : Lattice → ℤ} {s t : ℤ} {γ δ : List Lattice}
    (C : SignedAgreementCircuit h s γ) (P : SignedAgreementPath h t δ)
    {x p q : ℝ × ℝ} {r R : ℝ}
    (hC : (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r R)
    (hx : x ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hp : p ∈ PathTrace δ) (hq : q ∈ PathTrace δ)
    (hpIn : p ∈ Metric.closedBall x r) (hqOut : q ∉ Metric.closedBall x R) :
    ∃ z : Lattice, z ∈ γ ∧ z ∈ δ := by
  have outer : (agreementCircuitPolygon C).boundary ⊆ Metric.closedBall x R := fun z hz =>
    show dist z x ≤ R by simpa only [Prod.dist_eq, Real.dist_eq] using (hC hz).2
  have hsimple := agreementCircuitPolygon_isSimple C
  have hpI : p ∈ boundedComplementInterior (agreementCircuitPolygon C) :=
    closedBall_subset_interior C (dist_nonneg.trans hpIn) hC hx hpIn
  have hqWind : (agreementCircuitPolygon C).winding q = 0 := by
    by_contra hqWind
    have hqI := (mem_boundedComplementInterior_iff_winding _ hsimple q).mpr
      ⟨fun h => hqOut (outer h), hqWind⟩
    exact hqOut (Metric.ball_subset_closedBall (interior_subset_ball outer hqI))
  apply exists_common_vertex_of_signedAgreementCircuit_of_winding_ne C P hp hq
  rw [hqWind]
  exact ((mem_boundedComplementInterior_iff_winding _ hsimple p).mp hpI).2

/-- Two circuit interiors sharing a point in the closed inner square of the
first circuit must have intersecting boundaries if the two centres lie
outside each other's interiors. The circuits have a common even face. -/
theorem exists_common_vertex_of_intersecting_inner_squares
    {h : Lattice → ℤ} {s t : ℤ} {γ δ : List Lattice}
    (C : SignedAgreementCircuit h s γ) (D : SignedAgreementCircuit h t δ)
    {x y : ℝ × ℝ} {r₁ R₁ r₂ R₂ : ℝ} {p : ℝ × ℝ}
    (hC : (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r₁ R₁)
    (hD : (agreementCircuitPolygon D).boundary ⊆ realSquareAnnulus y r₂ R₂)
    (hx : x ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hy : y ∈ boundedComplementInterior (agreementCircuitPolygon D))
    (hpx : p ∈ Metric.closedBall x r₁) (hpy : p ∈ Metric.closedBall y r₂)
    (hd₁ : R₁ ≤ dist y x) (hd₂ : R₂ ≤ dist x y) :
    ∃ z : Lattice, z ∈ γ ∧ z ∈ δ := by
  have hinnerC := closedBall_subset_interior C (dist_nonneg.trans hpx) hC hx
  have hinnerD := closedBall_subset_interior D (dist_nonneg.trans hpy) hD hy
  have houterC := interior_subset_ball (P := agreementCircuitPolygon C) (fun z hz =>
    show dist z x ≤ R₁ by simpa only [Prod.dist_eq, Real.dist_eq] using (hC hz).2)
  have houterD := interior_subset_ball (P := agreementCircuitPolygon D) (fun z hz =>
    show dist z y ≤ R₂ by simpa only [Prod.dist_eq, Real.dist_eq] using (hD hz).2)
  have hDout : x ∉ boundedComplementInterior (agreementCircuitPolygon D) :=
    fun hz => (not_lt_of_ge hd₂) (houterD hz)
  have hoverlap :
      ∃ q ∈ Metric.closedBall x r₁, q ∈ (agreementCircuitPolygon D).boundary := by
    by_contra! h
    exact hDout (interior_of_mem_preconnected (convex_closedBall x r₁).isPreconnected
      (fun q hq => h q hq) hpx (hinnerD hpy)
      (Metric.mem_closedBall_self (dist_nonneg.trans hpx)))
  obtain ⟨q, hqball, hqD⟩ := hoverlap
  by_contra hn
  have hdis : Disjoint (PathTrace γ) (PathTrace δ) := by
    apply disjoint_left.mpr
    intro u huγ huδ
    exact hn (exists_common_vertex_of_signedAgreementPath_trace_intersection C.path D.path ⟨huγ, huδ⟩)
  have hqδ := agreementCircuitPolygon_boundary_subset_pathTrace D hqD
  have hoff : PathTrace δ ⊆ (agreementCircuitPolygon C).boundaryᶜ := fun u hu hBu =>
    disjoint_left.mp hdis (agreementCircuitPolygon_boundary_subset_pathTrace C hBu) hu
  have hinside : PathTrace δ ⊆ boundedComplementInterior (agreementCircuitPolygon C) :=
    fun _ hz => interior_of_mem_preconnected (isPreconnected_pathTrace δ) hoff hqδ (hinnerC hqball) hz
  have hDbound : (agreementCircuitPolygon D).boundary ⊆ Metric.closedBall x R₁ :=
    (agreementCircuitPolygon_boundary_subset_pathTrace D).trans
      (hinside.trans (houterC.trans Metric.ball_subset_closedBall))
  exact (not_lt_of_ge hd₁) (interior_subset_ball hDbound hy)

/-- Adjacent annular circuits in a row whose centre separation is the
outer radius have a common vertex. -/
theorem exists_common_vertex_of_spacing
    {h : Lattice → ℤ} {s t : ℤ} {γ δ : List Lattice}
    (C : SignedAgreementCircuit h s γ) (D : SignedAgreementCircuit h t δ)
    {x y : ℝ × ℝ} {r : ℝ}
    (hC : (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r (2 * r))
    (hD : (agreementCircuitPolygon D).boundary ⊆ realSquareAnnulus y r (2 * r))
    (hx : x ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hy : y ∈ boundedComplementInterior (agreementCircuitPolygon D))
    (hspace : dist x y = 2 * r) :
    ∃ z : Lattice, z ∈ γ ∧ z ∈ δ := by
  have hleft : midpoint ℝ x y ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_midpoint_left, hspace]
    (norm_num; linarith)
  have hright : midpoint ℝ x y ∈ Metric.closedBall y r := by
    rw [Metric.mem_closedBall, dist_midpoint_right, hspace]
    (norm_num; linarith)
  exact exists_common_vertex_of_intersecting_inner_squares C D hC hD hx hy
    hleft hright (by rw [dist_comm, hspace]) hspace.ge

private abbrev agreementGraph (h : Lattice → ℤ) : SimpleGraph Lattice :=
  SimpleGraph.fromRel (AgreementDiagonal h)

private theorem agreementGraph_adj {h : Lattice → ℤ} {u v : Lattice} :
    (agreementGraph h).Adj u v ↔ AgreementDiagonal h u v := by
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun hu => hu.2.elim id agreementDiagonal_symm, fun hu => ⟨?_, Or.inl hu⟩⟩
  rintro rfl
  rcases diagonalAdjacent_iff_coords.mp hu.1 with h | h | h | h <;> omega

private theorem exists_walk_of_mem_signedAgreementPath
    {h : Lattice → ℤ} {s : ℤ} {γ : List Lattice} (hγ : SignedAgreementPath h s γ)
    {a b : Lattice} (ha : a ∈ γ) (hb : b ∈ γ) :
    ∃ w : (agreementGraph h).Walk a b, w.support ⊆ γ := by
  have hne : γ ≠ [] := List.ne_nil_of_mem ha
  have hchain : γ.IsChain (agreementGraph h).Adj :=
    hγ.2.imp fun _ _ huv => agreementGraph_adj.mpr huv
  let w : (agreementGraph h).Walk (γ.head hne) (γ.getLast hne) :=
    SimpleGraph.Walk.ofSupport γ hne hchain
  have hsupp : w.support = γ := SimpleGraph.Walk.support_ofSupport hne hchain
  have ha' : a ∈ w.support := by simpa only [hsupp] using ha
  have hb' : b ∈ w.support := by simpa only [hsupp] using hb
  refine ⟨(w.takeUntil a ha').reverse.append (w.takeUntil b hb'), ?_⟩
  intro v hv
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hv with hv | hv
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
    rw [← hsupp]
    exact w.support_takeUntil_subset_support ha' hv
  · rw [← hsupp]
    exact w.support_takeUntil_subset_support hb' hv

/-- Same-sign circuits in the consecutive annuli give a self-avoiding path
between any specified vertex of the first and any specified vertex of the
last. Its vertices all belong to the given circuits. -/
theorem exists_signedAgreementPath_of_spaced_circuits
    {h : Lattice → ℤ} {s : ℤ} {m : ℕ} {r : ℝ}
    (x : ℕ → ℝ × ℝ) (γ : ℕ → List Lattice)
    (C : ∀ j ≤ m, SignedAgreementCircuit h s (γ j))
    (hAnn : ∀ j (hj : j ≤ m),
      (agreementCircuitPolygon (C j hj)).boundary ⊆ realSquareAnnulus (x j) r (2 * r))
    (hcentre : ∀ j (hj : j ≤ m),
      x j ∈ boundedComplementInterior (agreementCircuitPolygon (C j hj)))
    (hspace : ∀ j < m, dist (x j) (x (j + 1)) = 2 * r)
    {a b : Lattice} (ha : a ∈ γ 0) (hb : b ∈ γ m) :
    ∃ δ : List Lattice, δ.head? = some a ∧ δ.getLast? = some b ∧ δ.Nodup ∧
      SignedAgreementPath h s δ ∧ ∀ u ∈ δ, ∃ j ≤ m, u ∈ γ j := by
  classical
  have hchain (j : ℕ) (hj : j ≤ m) (z : Lattice) (hz : z ∈ γ j) :
      ∃ w : (agreementGraph h).Walk a z, ∀ u ∈ w.support, ∃ k ≤ j, u ∈ γ k := by
    induction j generalizing z with
    | zero =>
      obtain ⟨w, hw⟩ := exists_walk_of_mem_signedAgreementPath (C 0 hj).path ha hz
      exact ⟨w, fun u hu => ⟨0, le_rfl, hw hu⟩⟩
    | succ j ih =>
      have hlt : j < m := by omega
      have hj' := Nat.le_of_lt hlt
      obtain ⟨v, hv, hv'⟩ := exists_common_vertex_of_spacing (C j hj') (C (j + 1) hj)
        (hAnn j hj') (hAnn _ hj) (hcentre j hj') (hcentre _ hj) (hspace j hlt)
      obtain ⟨p, hp⟩ := ih hj' v hv
      obtain ⟨q, hq⟩ := exists_walk_of_mem_signedAgreementPath (C (j + 1) hj).path hv' hz
      refine ⟨p.append q, fun u hu => ?_⟩
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hu with hu | hu
      · obtain ⟨k, hk, huk⟩ := hp u hu
        exact ⟨k, hk.trans (Nat.le_succ j), huk⟩
      · exact ⟨j + 1, le_rfl, hq hu⟩
  obtain ⟨w, hw⟩ := hchain m le_rfl b hb
  let p := w.toPath
  have hne : p.val.support ≠ [] := SimpleGraph.Walk.support_ne_nil _
  have hsub (u : Lattice) (hu : u ∈ p.val.support) : ∃ j ≤ m, u ∈ γ j :=
    hw u (SimpleGraph.Walk.support_toPath_subset_support w hu)
  refine ⟨p.val.support, ?_, ?_, (SimpleGraph.Walk.isPath_def _).mp p.property,
    ⟨List.forall_iff_forall_mem.mpr ?_, p.val.isChain_adj_support.imp
      (fun _ _ hu => agreementGraph_adj.mp hu)⟩, hsub⟩
  · rw [List.head?_eq_some_head hne, SimpleGraph.Walk.head_support]
  · rw [List.getLast?_eq_some_getLast hne, SimpleGraph.Walk.getLast_support]
  · intro u hu
    obtain ⟨j, hj, huv⟩ := hsub u hu
    exact List.forall_iff_forall_mem.mp (C j hj).path.1 u huv

end SquareIce.DKKLMCircuitChain
