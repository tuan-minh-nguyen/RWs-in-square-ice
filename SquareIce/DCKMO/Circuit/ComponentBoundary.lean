import SquareIce.DCKMO.Circuit.CylinderComponentLaw
import SquareIce.DCKMO.Circuit.SliceDomains
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Simple boundaries of unrevealed cylinder components

In the exploration of Duminil-Copin, Karrila, Manolescu and Oulamara
(doi:10.4171/JEMS/1436, §4.2), each revealed face connects to a revealed
start on the bottom row. In the covering lattice we follow such a
path out of any putative hole in a lifted unrevealed component.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph SquareIce Environment InfiniteVolume
open SquareIce.Environment.Torus.SixVertexBridge
open SquareIce.Environment.Torus.SixVertexRowTrace
open SquareIce.Environment.Torus.SixVertexRowTrace.CylinderHalfEdge
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOQuadParity
open SquareIce.RaySpinka.DCKMOBoundaryPushing

namespace SquareIce.RaySpinka.DCKMOCylinderComponentLaw

noncomputable section
open scoped Classical

private abbrev Face (N m : ℕ) := Fin (N + 1) × Fin (m + 2)

variable {N m : ℕ} {f : Fin (N + 1) → Fin (m + 2) → ℤ} {t : ℤ} {R : Finset (Face N m)}

private theorem closedLowerCluster_reachable_start
    (v : cylinderClosedLowerCluster f t R) :
    ∃ r : cylinderClosedLowerCluster f t R, r.1 ∈ R ∧
      (cylinderFaceGraph (cylinderClosedLowerCluster f t R)).Reachable r v := by
  let X := cylinderClosedLowerCluster f t R
  let G := cylinderFaceGraph X
  let j : cylinderLowerCluster f t R → X :=
    fun u => ⟨u.1, cylinderLowerCluster_subset_closed f t R u.2⟩
  have step (u v : X) (h : CylinderFaceAdjacent u.1 v.1) : G.Reachable u v := by
    by_cases he : u = v
    · subst v
      exact .refl _
    · exact (show G.Adj u v from ⟨he, h⟩).reachable
  have low (u : cylinderLowerCluster f t R) : ∃ r : X, r.1 ∈ R ∧ G.Reachable r (j u) := by
    obtain ⟨hv, r, hr, hp⟩ := Finset.mem_filter.mp u.2 |>.2
    let Below : Face N m → Face N m → Prop := fun a b =>
      CylinderFaceAdjacent a b ∧ f a.1 a.2 ≤ t ∧ f b.1 b.2 ≤ t
    change Relation.ReflTransGen Below r u.1 at hp
    have route {z : Face N m} (p : Relation.ReflTransGen Below r z) (hz : f z.1 z.2 ≤ t) :
        ∀ u : cylinderLowerCluster f t R, u.1 = z →
          ∃ r' : X, r'.1 ∈ R ∧ G.Reachable r' (j u) := by
      induction p with
      | refl =>
        intro u hu
        exact ⟨j u, hu ▸ hr, .refl _⟩
      | @tail a b p hab ih =>
        intro u hu
        have ha : a ∈ cylinderLowerCluster f t R :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.2.1, r, hr, p⟩
        obtain ⟨r', hr', hreach⟩ := ih hab.2.1 ⟨a, ha⟩ rfl
        exact ⟨r', hr', hreach.trans (step (j ⟨a, ha⟩) (j u) (hu ▸ hab.1))⟩
    exact route hp hv u rfl
  rcases (Finset.mem_filter.mp v.2).2 with hv | ⟨u, hu, huv⟩
  · exact low ⟨v.1, hv⟩
  · obtain ⟨r, hr, hreach⟩ := low ⟨u, hu⟩
    exact ⟨r, hr, hreach.trans (step (j ⟨u, hu⟩) v huv)⟩

/-- A cylinder projection on a specified row of the covering lattice. -/
def cylinderFaceAtLift (z : Lattice) (hz : 0 ≤ z.2 ∧ z.2 ≤ (m + 1 : ℕ)) : Face N m :=
  (cylinderColumn (N + 1) z.1, ⟨z.2.toNat, by omega⟩)

private theorem cylinderFaceAtLift_row (z : Lattice) (hz : 0 ≤ z.2 ∧ z.2 ≤ (m + 1 : ℕ)) :
    ((cylinderFaceAtLift (N := N) z hz).2.val : ℤ) = z.2 :=
  Int.toNat_of_nonneg hz.1

private theorem cylinderFaceAtLift_adjacent {u z : Lattice}
    {hu : 0 ≤ u.2 ∧ u.2 ≤ (m + 1 : ℕ)} {hz : 0 ≤ z.2 ∧ z.2 ≤ (m + 1 : ℕ)}
    (h : ColoringAdjacent u z) :
    CylinderFaceAdjacent (cylinderFaceAtLift (N := N) u hu) (cylinderFaceAtLift (N := N) z hz) := by
  have hu' := cylinderFaceAtLift_row (N := N) u hu
  have hz' := cylinderFaceAtLift_row (N := N) z hz
  rcases (coloringAdjacent_iff u z).mp h with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · refine Or.inl ⟨Fin.ext (by omega), Or.inl ?_⟩
    change cylinderColumn (N + 1) u.1 = nxt (cylinderColumn (N + 1) z.1)
    rw [hx, cylinderColumn_succ]
  · refine Or.inl ⟨Fin.ext (by omega), Or.inr ?_⟩
    change cylinderColumn (N + 1) z.1 = nxt (cylinderColumn (N + 1) u.1)
    rw [hx, cylinderColumn_succ]
  · exact Or.inr ⟨congrArg (cylinderColumn (N + 1)) hx, Or.inl (by omega)⟩
  · exact Or.inr ⟨congrArg (cylinderColumn (N + 1)) hx, Or.inr (by omega)⟩

private theorem eq_of_same_cylinderFace_of_adjacent (hN : 2 < N + 1)
    {u v z : Lattice} (hv : ColoringAdjacent u v) (hz : ColoringAdjacent u z)
    (hcol : cylinderColumn (N + 1) v.1 = cylinderColumn (N + 1) z.1)
    (hrow : v.2 = z.2) : v = z := by
  have hclose : -2 ≤ z.1 - v.1 ∧ z.1 - v.1 ≤ 2 := by
    rcases (coloringAdjacent_iff u v).mp hv with ⟨_, hx | hx⟩ | ⟨hx, _⟩ <;>
      rcases (coloringAdjacent_iff u z).mp hz with ⟨_, hy | hy⟩ | ⟨hy, _⟩ <;> omega
  have hdvd : ((N + 1 : ℕ) : ℤ) ∣ z.1 - v.1 :=
    Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ (N + 1)).mp
      ((ZMod.finEquiv (N + 1)).symm.injective hcol))
  refine Prod.ext ?_ hrow
  by_contra hne
  have hh := Int.natAbs_le_of_dvd_ne_zero hdvd (sub_ne_zero.mpr (Ne.symm hne))
  rw [Int.natAbs_natCast] at hh
  omega

private theorem lift_row_bounds
    {c : (cylinderFaceGraph (cylinderClosedLowerCluster f t R)ᶜ).ConnectedComponent}
    {e : c.supp ↪ Lattice} (hrow : ∀ v : c.supp, (e v).2 = (v.1.1.2.val : ℤ))
    {z : Lattice} (hz : z ∈ range e) : 0 ≤ z.2 ∧ z.2 ≤ (m + 1 : ℕ) := by
  obtain ⟨u, rfl⟩ := hz
  have h := u.1.1.2.isLt
  rw [hrow u]
  omega

private theorem cylinderFaceAtLift_mem_closedLower_of_adjacent
    (hN : 2 < N + 1)
    {c : (cylinderFaceGraph (cylinderClosedLowerCluster f t R)ᶜ).ConnectedComponent}
    {e : c.supp ↪ Lattice}
    (hproj : ∀ v : c.supp, cylinderColumn (N + 1) (e v).1 = v.1.1.1 ∧
      (e v).2 = (v.1.1.2.val : ℤ))
    (hadj : ∀ u v : c.supp, CylinderFaceAdjacent u.1.1 v.1.1 → ColoringAdjacent (e u) (e v))
    {x y : Lattice} (hx : x ∈ range e) (hy : y ∉ range e)
    (hxy : ColoringAdjacent x y) (hyrow : 0 ≤ y.2 ∧ y.2 ≤ (m + 1 : ℕ)) :
    cylinderFaceAtLift y hyrow ∈ cylinderClosedLowerCluster f t R := by
  obtain ⟨u, rfl⟩ := hx
  have hurow := lift_row_bounds (fun v => (hproj v).2) (mem_range_self u)
  have hu : cylinderFaceAtLift (N := N) (e u) hurow = u.1.1 := by
    refine Prod.ext (hproj u).1 (Fin.ext ?_)
    exact_mod_cast (cylinderFaceAtLift_row (N := N) (e u) hurow).trans (hproj u).2
  let v := cylinderFaceAtLift (N := N) y hyrow
  have huv : CylinderFaceAdjacent u.1.1 v := hu ▸ cylinderFaceAtLift_adjacent hxy
  by_contra hv
  let v' : ((cylinderClosedLowerCluster f t R)ᶜ : Finset (Face N m)) :=
    ⟨v, Finset.mem_compl.mpr hv⟩
  have hvc := (cylinderFaceGraph_component_eq_of_adjacent (u := u.1) (v := v') huv).symm.trans u.2
  let w : c.supp := ⟨v', hvc⟩
  exact hy ⟨w, eq_of_same_cylinderFace_of_adjacent hN (hadj u w huv) hxy (hproj w).1
    ((hproj w).2.trans (cylinderFaceAtLift_row (N := N) y hyrow))⟩

private theorem exists_lifted_revealed_walk_to_bottom
    (hR : ∀ r ∈ R, (r : Face N m).2 = 0)
    {c : (cylinderFaceGraph (cylinderClosedLowerCluster f t R)ᶜ).ConnectedComponent}
    {e : c.supp ↪ Lattice}
    (hproj : ∀ v : c.supp, cylinderColumn (N + 1) (e v).1 = v.1.1.1 ∧
      (e v).2 = (v.1.1.2.val : ℤ))
    {z : Lattice} (hz : 0 ≤ z.2 ∧ z.2 ≤ (m + 1 : ℕ))
    (hclosed : cylinderFaceAtLift z hz ∈ cylinderClosedLowerCluster f t R) :
    ∃ (b : ℤ) (p : latticeGraph.Walk z (b, 0)), ∀ y ∈ p.support,
      y ∉ range e ∧ 0 ≤ y.2 ∧ y.2 ≤ (m + 1 : ℕ) := by
  let z' : cylinderClosedLowerCluster f t R := ⟨cylinderFaceAtLift z hz, hclosed⟩
  obtain ⟨r, hr, ⟨q⟩⟩ := closedLowerCluster_reachable_start z'
  obtain ⟨b, p, _, hp⟩ := exists_planarWalk_of_cylinderWalk q.reverse (x := z.1) rfl
  have hzrow : (z'.1.2.val : ℤ) = z.2 := cylinderFaceAtLift_row (N := N) z hz
  have hrrow : (r.1.2.val : ℤ) = 0 := by rw [hR r.1 hr]; rfl
  refine ⟨b, p.copy (Prod.ext rfl hzrow) (Prod.ext rfl hrrow), ?_⟩
  intro y hy
  rw [Walk.support_copy] at hy
  obtain ⟨v, _, hcol, hrow⟩ := hp y hy
  refine ⟨?_, by rw [hrow]; positivity, ?_⟩
  · rintro ⟨w, rfl⟩
    have he₁ := (hproj w).1
    have he₂ := (hproj w).2
    have he : w.1.1 = v.1 :=
      Prod.ext (he₁.symm.trans hcol) (Fin.ext (by exact_mod_cast he₂.symm.trans hrow))
    exact (Finset.mem_compl.mp w.1.2) (he.symm ▸ v.2)
  · rw [hrow]
    have := v.1.2.isLt
    omega

private theorem lifted_component_preconnected
    {c : (cylinderFaceGraph (cylinderClosedLowerCluster f t R)ᶜ).ConnectedComponent}
    (e : c.supp ↪ Lattice)
    (hadj : ∀ u v : c.supp, CylinderFaceAdjacent u.1.1 v.1.1 → ColoringAdjacent (e u) (e v)) :
    (latticeGraph.induce (range e)).Preconnected := by
  let j : c.toSimpleGraph →g latticeGraph.induce (range e) :=
    ⟨fun u => ⟨e u, ⟨u, rfl⟩⟩, fun {u v} h => hadj u v h.2⟩
  apply c.connected_toSimpleGraph.preconnected.map j
  rintro ⟨_, ⟨u, rfl⟩⟩
  exact ⟨u, rfl⟩

private theorem mem_cycleInterior_of_walk_outside
    {A B : Set Lattice} [Fintype A] [Fintype B]
    (hB : ambientGeneratedFaceBoundaryEdges B ⊆ ambientGeneratedFaceBoundaryEdges A)
    {u v : Lattice} (p : latticeGraph.Walk u v) (hp : ∀ z ∈ p.support, z ∉ A) :
    u ∈ B → v ∈ B := by
  have heast (z : Lattice) (hz : z ∉ A) (he : east z ∉ A) : z ∈ B ↔ east z ∈ B := by
    have h := fun h => (ambient_boundary_rightSide_iff z).mp
      (hB ((ambient_boundary_rightSide_iff z).mpr h))
    tauto
  have hnorth (z : Lattice) (hz : z ∉ A) (he : north z ∉ A) : z ∈ B ↔ north z ∈ B := by
    have h := fun h => (ambient_boundary_upperSide_iff z).mp
      (hB ((ambient_boundary_upperSide_iff z).mpr h))
    tauto
  induction p with
  | nil => exact id
  | @cons a b c h q ih =>
    have hq : ∀ z ∈ q.support, z ∉ A := fun z hz => hp z (by simp [Walk.support_cons, hz])
    have ha := hp a (Walk.start_mem_support _)
    have hb := hq b q.start_mem_support
    have hab : a ∈ B ↔ b ∈ B := by
      change ColoringAdjacent a b at h
      rcases h with h | h | h | h
      · exact h.symm ▸ heast a ha (h ▸ hb)
      · exact h ▸ (heast b hb (h.symm ▸ ha)).symm
      · exact h.symm ▸ hnorth a ha (h ▸ hb)
      · exact h ▸ (hnorth b hb (h.symm ▸ ha)).symm
    exact fun hb => ih hq (hab.mp hb)

/-- The lift of any component left unrevealed by a lower-cluster
exploration from the bottom row is exactly the interior of a simple cycle. -/
theorem exists_cycle_liftedCylinderComponent
    (hN : 2 < N + 1) (hR : ∀ r ∈ R, (r : Face N m).2 = 0)
    (c : (cylinderFaceGraph (cylinderClosedLowerCluster f t R)ᶜ).ConnectedComponent)
    (e : c.supp ↪ Lattice)
    (hproj : ∀ v : c.supp, cylinderColumn (N + 1) (e v).1 = v.1.1.1 ∧
      (e v).2 = (v.1.1.2.val : ℤ))
    (hadj : ∀ u v : c.supp, CylinderFaceAdjacent u.1.1 v.1.1 → ColoringAdjacent (e u) (e v)) :
    ∃ a : Lattice, ∃ γ : latticeGraph.Walk a a, γ.IsCycle ∧ latticeCycleInterior γ = range e := by
  let W := range e
  let _ : Fintype W := Set.fintypeRange e
  have hrow (z : Lattice) (hz : z ∈ W) : 0 ≤ z.2 ∧ z.2 ≤ (m + 1 : ℕ) :=
    lift_row_bounds (fun u => (hproj u).2) hz
  have hWconn : (latticeGraph.induce W).Preconnected := lifted_component_preconnected e hadj
  obtain ⟨u, hu⟩ := c.nonempty_supp
  let x := e ⟨u, hu⟩
  have hx : x ∈ W := ⟨⟨u, hu⟩, rfl⟩
  obtain ⟨a, γ, hγ, hxB, hγE⟩ := exists_boundary_cycle hx
  let B := latticeCycleInterior γ
  let _ : Fintype B := (latticeCycleInterior_finite γ).fintype
  have hBW : ambientGeneratedFaceBoundaryEdges B ⊆ ambientGeneratedFaceBoundaryEdges W := by
    rw [ambientGeneratedFaceBoundaryEdges_latticeCycleInterior γ hγ.isTrail]
    exact fun _ he => hγE _ (List.mem_toFinset.mp he)
  have hWB : W ⊆ B :=
    subset_of_preconnected_of_ambient_boundary_subset Subset.rfl hWconn ⟨x, hx, hxB⟩ hBW
  let L := ∑ z ∈ γ.support.toFinset, z.1.natAbs
  have hγrow (z : Lattice) (hz : z ∈ γ.support) :
      z ∈ Icc (-(L : ℤ)) L ×ˢ Icc (-1 : ℤ) (m + 1 : ℕ) := by
    obtain ⟨d, hd, hzd⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hγ.not_nil).mp hz
    obtain ⟨w, hw, hwW⟩ := mem_generatedFaceDomain_of_ambient_boundary (hγE d hd) hzd
    have hw' := hrow w hwW
    have hz' : z.1.natAbs ≤ L := Finset.single_le_sum (f := fun w : Lattice => w.1.natAbs)
      (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr hz)
    simp only [faceCorners, Set.mem_insert_iff, Set.mem_singleton_iff, east, north, Prod.ext_iff] at hw
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have hBrow (z : Lattice) (hz : z ∈ B) : -1 < z.2 ∧ z.2 ≤ (m + 1 : ℕ) :=
    (latticeCycleInterior_subset_rectangle γ hγrow hz).2
  have hnext (u v : B) (hu : u.1 ∈ W) (huv : (latticeGraph.induce B).Adj u v) :
      v.1 ∈ W := by
    by_contra hv
    obtain ⟨hlo, hhi⟩ := hBrow v.1 v.2
    have hv' : 0 ≤ v.1.2 ∧ v.1.2 ≤ (m + 1 : ℕ) := ⟨by omega, hhi⟩
    obtain ⟨b, p, hp⟩ := exists_lifted_revealed_walk_to_bottom hR hproj hv'
      (cylinderFaceAtLift_mem_closedLower_of_adjacent hN hproj hadj hu hv huv hv')
    have hbB : (b, (0 : ℤ)) ∈ B :=
      mem_cycleInterior_of_walk_outside hBW p (fun y hy => (hp y hy).1) v.2
    have hbW := (hp (b, 0) p.end_mem_support).1
    have hdW : (b, (-1 : ℤ)) ∉ W := fun h => by have := hrow _ h; norm_num at this
    have hdown : ColoringAdjacent (b, (0 : ℤ)) (b, (-1 : ℤ)) :=
      (coloringAdjacent_iff _ _).mpr (Or.inr ⟨rfl, Or.inr (by norm_num)⟩)
    let down : latticeGraph.Walk (b, 0) (b, -1) := .cons hdown .nil
    have hdownW (z : Lattice) (hz : z ∈ down.support) : z ∉ W := by
      change z ∈ [(b, (0 : ℤ)), (b, (-1 : ℤ))] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hbW
      · exact hdW
    have hdB := mem_cycleInterior_of_walk_outside hBW down hdownW hbB
    exact (lt_irrefl (-1 : ℤ)) (hBrow _ hdB).1
  refine ⟨a, γ, hγ, Subset.antisymm (fun y hy => ?_) hWB⟩
  obtain ⟨p⟩ := latticeCycleInterior_preconnected γ hγ ⟨x, hxB⟩ ⟨y, hy⟩
  have traverse {u v : B} (p : (latticeGraph.induce B).Walk u v) : u.1 ∈ W → v.1 ∈ W := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (hnext _ _ hu h)
  exact traverse p hx


/-- The top faces of a lifted unrevealed component form an interval.
An omitted face adjacent to the component would connect through the
revelation to the bottom row and separate two of its top faces. -/
theorem liftedCylinderComponent_top_interval
    (hN : 2 < N + 1) (hR : ∀ r ∈ R, (r : Face N m).2 = 0)
    {c : (cylinderFaceGraph (cylinderClosedLowerCluster f t R)ᶜ).ConnectedComponent}
    (e : c.supp ↪ Lattice)
    (hproj : ∀ v : c.supp, cylinderColumn (N + 1) (e v).1 = v.1.1.1 ∧
      (e v).2 = (v.1.1.2.val : ℤ))
    (hadj : ∀ u v : c.supp, CylinderFaceAdjacent u.1.1 v.1.1 → ColoringAdjacent (e u) (e v))
    {l r x : ℤ} (hl : (l, ((m + 1 : ℕ) : ℤ)) ∈ range e)
    (hr : (r, ((m + 1 : ℕ) : ℤ)) ∈ range e) (hx : x ∈ Icc l r) :
    (x, ((m + 1 : ℕ) : ℤ)) ∈ range e := by
  let W := range e
  let M : ℤ := (m + 1 : ℕ)
  have hM : 0 < M := by dsimp only [M]; positivity
  change (x, M) ∈ W
  by_contra hxW
  let J : Set ℤ := {j | j ∈ Icc l x ∧ (j, M) ∈ W}
  obtain ⟨j, hj, hmax⟩ := Set.exists_max_image J id
    ((finite_Icc l x).subset fun _ hz => hz.1) ⟨l, ⟨le_rfl, hx.1⟩, hl⟩
  have hjx : j < x := lt_of_le_of_ne hj.1.2 (fun he => hxW (he ▸ hj.2))
  have hzW : (j + 1, M) ∉ W := by
    intro he
    have hle := hmax (j + 1) ⟨⟨by have := hj.1.1; omega, by omega⟩, he⟩
    change j + 1 ≤ j at hle
    omega
  have hzlt : j + 1 < r :=
    lt_of_le_of_ne (by have := hx.2; omega) (fun h => hzW (h.symm ▸ hr))
  have hzrow : 0 ≤ ((j + 1, M) : Lattice).2 ∧ ((j + 1, M) : Lattice).2 ≤ (m + 1 : ℕ) :=
    ⟨hM.le, le_rfl⟩
  have hz := cylinderFaceAtLift_mem_closedLower_of_adjacent hN hproj hadj hj.2 hzW
    (show ColoringAdjacent (j, M) (j + 1, M) from Or.inl rfl) hzrow
  obtain ⟨b, p, hp⟩ := exists_lifted_revealed_walk_to_bottom hR hproj hzrow hz
  obtain ⟨q⟩ := lifted_component_preconnected e hadj ⟨(l, M), hl⟩ ⟨(r, M), hr⟩
  let F : latticeGraph.induce W →g latticeGraph := ⟨Subtype.val, fun h => h⟩
  have hq (y : Lattice) (hy : y ∈ (q.map F).support) : y ∈ W := by
    rw [Walk.support_map] at hy
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    exact z.2
  obtain ⟨y, hyp, hyq⟩ := stripCrossing_intersects_topWalk_of_rows p hM
    (fun y hy => (hp y hy).2.2) (q.map F) rfl rfl
    (show l < j + 1 ∧ j + 1 < r from ⟨by have := hj.1.1; omega, hzlt⟩)
    (fun y hy => lift_row_bounds (fun u => (hproj u).2) (hq y hy))
  exact (hp y hyp).1 (hq y hyq)

private theorem exists_outside_face_of_boundary_edge {W : Set Lattice} [Fintype W]
    {d : Sym2 Lattice} (hd : d ∈ ambientGeneratedFaceBoundaryEdges W) {z : Lattice}
    (hz : z ∈ d) : ∃ x ∈ W, ∃ y ∉ W, ColoringAdjacent x y ∧
      z.1 ≤ y.1 ∧ y.1 ≤ z.1 + 1 ∧ z.2 ≤ y.2 ∧ y.2 ≤ z.2 + 1 := by
  rcases latticeEdge_eq_right_or_upper (ambient_boundary_subset_edgeSet hd) with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · have loc (y : Lattice) (hy : y = p ∨ y = east p) :
        z.1 ≤ y.1 ∧ y.1 ≤ z.1 + 1 ∧ z.2 ≤ y.2 ∧ y.2 ≤ z.2 + 1 := by
      change z ∈ s((p.1, p.2 - 1), p) at hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [east]
    rcases (ambient_boundary_rightSide_iff p).mp hd with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨p, hx, east p, hy, Or.inl rfl, loc _ (Or.inr rfl)⟩
    · exact ⟨east p, hx, p, hy, Or.inr (Or.inl rfl), loc _ (Or.inl rfl)⟩
  · have loc (y : Lattice) (hy : y = p ∨ y = north p) :
        z.1 ≤ y.1 ∧ y.1 ≤ z.1 + 1 ∧ z.2 ≤ y.2 ∧ y.2 ≤ z.2 + 1 := by
      change z ∈ s((p.1 - 1, p.2), p) at hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [north]
    rcases (ambient_boundary_upperSide_iff p).mp hd with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨p, hx, north p, hy, Or.inr (Or.inr (Or.inl rfl)), loc _ (Or.inr rfl)⟩
    · exact ⟨north p, hx, p, hy, Or.inr (Or.inr (Or.inr rfl)), loc _ (Or.inl rfl)⟩

/-- At every circuit vertex strictly below the top row and on or above
the bottom row, the height is at most the exploration threshold plus
three in every compatible filling. -/
theorem liftedCylinderComponent_boundary_height_le
    (hN : 2 < N + 1) (hf : IsCylinderHeight f)
    {c : (cylinderFaceGraph (cylinderClosedLowerCluster f t R)ᶜ).ConnectedComponent}
    {e : c.supp ↪ Lattice}
    (hproj : ∀ v : c.supp, cylinderColumn (N + 1) (e v).1 = v.1.1.1 ∧
      (e v).2 = (v.1.1.2.val : ℤ))
    (hadj : ∀ u v : c.supp, CylinderFaceAdjacent u.1.1 v.1.1 → ColoringAdjacent (e u) (e v))
    {a : Lattice} (γ : latticeGraph.Walk a a) (hγ : γ.IsCycle)
    (hγW : latticeCycleInterior γ = range e)
    {g : Fin (N + 1) → Fin (m + 2) → ℤ} (hg : IsCylinderHeight g)
    (hfix : ∀ v ∈ cylinderClosedLowerCluster f t R, g v.1 v.2 = f v.1 v.2)
    {z : Lattice} (hz : z ∈ γ.support) (hz₀ : 0 ≤ z.2) (hz₁ : z.2 < (m + 1 : ℕ)) :
    let v := cylinderFaceAtLift (N := N) z ⟨hz₀, hz₁.le⟩
    g v.1 v.2 ≤ t + 3 := by
  dsimp only
  let W := range e
  let _ : Fintype W := Set.fintypeRange e
  obtain ⟨d, hd, hzd⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hγ.not_nil).mp hz
  let _ : Fintype (latticeCycleInterior γ) := (latticeCycleInterior_finite γ).fintype
  have hdW : d ∈ ambientGeneratedFaceBoundaryEdges W := by
    rw [← ambientGeneratedFaceBoundaryEdges_congr hγW,
      ambientGeneratedFaceBoundaryEdges_latticeCycleInterior γ hγ.isTrail]
    exact List.mem_toFinset.mpr hd
  obtain ⟨x, hx, y, hy, hxy, hx₀, hx₁, hy₀, hy₁⟩ := exists_outside_face_of_boundary_edge hdW hzd
  have hyr : 0 ≤ y.2 ∧ y.2 ≤ (m + 1 : ℕ) := ⟨by omega, by omega⟩
  let v := cylinderFaceAtLift (N := N) y hyr
  have hv := cylinderFaceAtLift_mem_closedLower_of_adjacent hN hproj hadj hx hy hxy hyr
  have hval : g v.1 v.2 ≤ t + 1 := (hfix v hv).trans_le (cylinderClosedLowerCluster_height_le hf t R hv)
  let w : Lattice := (y.1, z.2)
  have hwr : 0 ≤ w.2 ∧ w.2 ≤ (m + 1 : ℕ) := ⟨hz₀, hz₁.le⟩
  have step {p q : Lattice} (hp : 0 ≤ p.2 ∧ p.2 ≤ (m + 1 : ℕ))
      (hq : 0 ≤ q.2 ∧ q.2 ≤ (m + 1 : ℕ)) (h : p = q ∨ ColoringAdjacent p q) :
      g (cylinderFaceAtLift p hp).1 (cylinderFaceAtLift (N := N) p hp).2 ≤
        g (cylinderFaceAtLift q hq).1 (cylinderFaceAtLift (N := N) q hq).2 + 1 := by
    rcases h with rfl | he
    · omega
    · have hunit := cylinderHeight_adjacent_unit hg (cylinderFaceAtLift_adjacent (hu := hp) (hz := hq) he)
      have hle := (le_abs_self _).trans hunit.le
      omega
  have hzw : z = w ∨ ColoringAdjacent z w := by
    by_cases he : z.1 = y.1
    · exact Or.inl (Prod.ext he rfl)
    · exact Or.inr ((coloringAdjacent_iff _ _).mpr (Or.inl ⟨rfl, Or.inr (by
        change y.1 = z.1 + 1
        omega)⟩))
  have hwy : w = y ∨ ColoringAdjacent w y := by
    by_cases he : z.2 = y.2
    · exact Or.inl (Prod.ext rfl he)
    · exact Or.inr ((coloringAdjacent_iff _ _).mpr (Or.inr ⟨rfl, Or.inl (by
        change z.2 + 1 = y.2
        omega)⟩))
  have hzheight := step ⟨hz₀, hz₁.le⟩ hwr hzw
  have hwheight := step hwr hyr hwy
  change g (cylinderFaceAtLift w hwr).1 (cylinderFaceAtLift (N := N) w hwr).2 ≤ g v.1 v.2 + 1 at hwheight
  omega

/-- The component lift obtained by restricting an embedding of the open
exterior of the sublevel exploration. -/
def cylinderComponentExteriorLift
    (base : ((cylinderLowerCluster f t R)ᶜ : Finset (Face N m)) ↪ Lattice)
    (c : (cylinderFaceGraph (cylinderClosedLowerCluster f t R)ᶜ).ConnectedComponent) :
    c.supp ↪ Lattice :=
  ⟨fun u => base ⟨u.1.1, Finset.mem_compl.mpr
    (fun h => (Finset.mem_compl.mp u.1.2) (cylinderLowerCluster_subset_closed f t R h))⟩,
    fun {_ _} h => Subtype.ext (Subtype.ext (congrArg
      (fun v : ((cylinderLowerCluster f t R)ᶜ : Finset (Face N m)) => v.1) (base.injective h)))⟩

/-- A lifted unrevealed component has a simple boundary with a uniform
height bound in the conditioned ensemble. The bound concerns vertices
on or above the bottom row and strictly below the top row. -/
def HasLiftedComponentBoundary
    {D : Finset (Face N m)} {c : (cylinderFaceGraph D).ConnectedComponent}
    (e : c.supp ↪ Lattice) (C : Finset (Fin (N + 1) → Fin (m + 2) → ℤ)) (cap : ℤ) : Prop :=
  ∃ (a : Lattice) (γ : latticeGraph.Walk a a), γ.IsCycle ∧ latticeCycleInterior γ = range e ∧
    ∀ g ∈ C, ∀ z ∈ γ.support, ∀ (hz₀ : 0 ≤ z.2) (hz₁ : z.2 < (m + 1 : ℕ)),
      let v := cylinderFaceAtLift (N := N) z ⟨hz₀, hz₁.le⟩
      g v.1 v.2 ≤ cap

/-- Each rectangular clip inherits the height bound at the vertices of
its boundary strictly inside the clipping rectangle. -/
theorem HasLiftedComponentBoundary.exists_clipped_cycles
    {D : Finset (Face N m)} {c : (cylinderFaceGraph D).ConnectedComponent} {e : c.supp ↪ Lattice}
    {C : Finset (Fin (N + 1) → Fin (m + 2) → ℤ)} {cap : ℤ} (h : HasLiftedComponentBoundary e C cap) :
    ∃ (a : Lattice) (γ : latticeGraph.Walk a a), γ.IsCycle ∧ latticeCycleInterior γ = range e ∧
      ∀ (l r s t : ℤ)
        (d : (latticeGraph.induce (latticeCycleInterior γ ∩ rectangularPrimalCells l r s t)).ConnectedComponent),
        ∃ (b : Lattice) (δ : latticeGraph.Walk b b), δ.IsCycle ∧
          latticeCycleInterior δ = Subtype.val '' d.supp ∧
          ∀ g ∈ C, ∀ z ∈ δ.support, z ∈ Ioo l r ×ˢ Ioo s t →
            ∀ (hz₀ : 0 ≤ z.2) (hz₁ : z.2 < (m + 1 : ℕ)),
              let v := cylinderFaceAtLift (N := N) z ⟨hz₀, hz₁.le⟩
              g v.1 v.2 ≤ cap := by
  obtain ⟨a, γ, hγ, hγW, hcap⟩ := h
  refine ⟨a, γ, hγ, hγW, fun l r s t d => ?_⟩
  obtain ⟨b, δ, hδ, hδW, hδedge⟩ := exists_clipped_component_cycle γ hγ l r s t d
  exact ⟨b, δ, hδ, hδW, fun g hg z hz hin hz₀ hz₁ =>
    hcap g hg z (clipped_boundary_support_mem_original γ δ hδ hδedge hin hz) hz₀ hz₁⟩

/-- The lift used for a fixed alternating revelation has exact simple
boundaries for all its unrevealed components. The boundary vertices
inside the cylinder have height at most four in every filling. -/
theorem hasLiftedComponentBoundary_of_alternatingRevelation {k n : ℕ}
    (hhalf : 2 * k = N + 1) (hN : 2 < N + 1) {S : Fin (2 * n) → Fin (N + 1)}
    (hf : f ∈ cylinderHeightFinset N (m + 1) k 0) :
    let R := cylinderAlternatingZeroStarts (m := m) S
    let D := (cylinderClosedLowerCluster f 1 R)ᶜ
    ∀ (base : ((cylinderLowerCluster f 1 R)ᶜ : Finset (Face N m)) ↪ Lattice)
      (_ : ∀ u : ((cylinderLowerCluster f 1 R)ᶜ : Finset (Face N m)),
        cylinderColumn (N + 1) (base u).1 = u.1.1 ∧ (base u).2 = (u.1.2.val : ℤ))
      (_ : ∀ u v : ((cylinderLowerCluster f 1 R)ᶜ : Finset (Face N m)),
        CylinderFaceAdjacent u.1 v.1 → ColoringAdjacent (base u) (base v))
      (c : (cylinderFaceGraph D).ConnectedComponent),
      HasLiftedComponentBoundary (cylinderComponentExteriorLift base c)
        (conditionedCylinderHeights N (m + 1) k 0 D f) 4 := by
  intro R D base hproj hadj c
  let e := cylinderComponentExteriorLift base c
  have hR (r : Face N m) (hr : r ∈ R) : r.2 = 0 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    rfl
  have hproj' (u : c.supp) : cylinderColumn (N + 1) (e u).1 = u.1.1.1 ∧
      (e u).2 = (u.1.1.2.val : ℤ) := hproj _
  have hadj' (u v : c.supp) (h : CylinderFaceAdjacent u.1.1 v.1.1) :
      ColoringAdjacent (e u) (e v) := hadj _ _ h
  obtain ⟨a, γ, hγ, hγW⟩ := exists_cycle_liftedCylinderComponent hN hR c e hproj' hadj'
  refine ⟨a, γ, hγ, hγW, ?_⟩
  intro g hg z hz hz₀ hz₁
  obtain ⟨hgFin, hfix⟩ := Finset.mem_filter.mp hg
  have hfix' (v : Face N m) (hv : v ∈ cylinderClosedLowerCluster f 1 R) : g v.1 v.2 = f v.1 v.2 :=
    hfix v (fun h => (Finset.mem_compl.mp h) hv)
  exact liftedCylinderComponent_boundary_height_le hN
    ((mem_cylinderHeightFinset_iff hhalf 0).mp hf).2 hproj' hadj' γ hγ hγW
    ((mem_cylinderHeightFinset_iff hhalf 0).mp hgFin).2 hfix' hz hz₀ hz₁

end
end SquareIce.RaySpinka.DCKMOCylinderComponentLaw
