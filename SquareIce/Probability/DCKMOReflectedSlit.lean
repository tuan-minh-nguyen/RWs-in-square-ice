import SquareIce.Probability.DCKMOSlitComparison
import SquareIce.Probability.DCKMOStripExtremal
import SquareIce.Probability.DCKMORectangleWalkSeparation

/-!
# The reflected domain at the first hit of the comparison line

For the excursion case of DCKMO Lemma 3.5 (DOI 10.4171/JEMS/1436),
we close the stopped path with its reflection and the two bottom
segments. We verify that the arcs form a simple cycle and that
reflection preserves the enclosed primal cells.
-/

set_option autoImplicit false
set_option warningAsError true

open SquareIce Environment InfiniteVolume SimpleGraph
open SquareIce.DCKMOStripBoundary SquareIce.DCKMOQuadParity SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinkaGeneralHeight

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

private theorem verticalFaceReflection_fixed {m : ℤ} {b : Lattice} (hb : b.1 = m) :
    verticalFaceReflection m b = b :=
  Prod.ext (by change 2 * m - b.1 = b.1; omega) rfl

private def reflectSlitPath {a b : Lattice} {m : ℤ}
    (p : latticeGraph.Walk a b) (hb : b.1 = m) : latticeGraph.Walk (verticalFaceReflection m a) b :=
  (p.map (latticeGraphVerticalReflection m).toHom).copy rfl (verticalFaceReflection_fixed hb)

private theorem mem_reflectSlitPath_support {a b : Lattice} {m : ℤ}
    (p : latticeGraph.Walk a b) (hb : b.1 = m) (x : Lattice) :
    x ∈ (reflectSlitPath p hb).support ↔ verticalFaceReflection m x ∈ p.support := by
  let f := (latticeGraphVerticalReflection m).toHom
  have hs : (reflectSlitPath p hb).support = (p.map f).support :=
    Walk.support_copy (p.map f) (show f a = verticalFaceReflection m a from rfl)
      (show f b = b from verticalFaceReflection_fixed hb)
  exact hs.symm ▸ mem_walk_map_verticalReflection_support p m x

private theorem mem_reflectSlitPath_edges {a b : Lattice} {m : ℤ}
    (p : latticeGraph.Walk a b) (hb : b.1 = m) (e : Sym2 Lattice) :
    e ∈ (reflectSlitPath p hb).edges ↔ Sym2.map (verticalFaceReflection m) e ∈ p.edges := by
  let f := (latticeGraphVerticalReflection m).toHom
  have he : (reflectSlitPath p hb).edges = (p.map f).edges :=
    Walk.edges_copy (p.map f) (show f a = verticalFaceReflection m a from rfl)
      (show f b = b from verticalFaceReflection_fixed hb)
  exact he.symm ▸ mem_walk_map_verticalReflection_edges p m e

private theorem reflectSlitPath_isPath {a b : Lattice} {m : ℤ} {p : latticeGraph.Walk a b}
    (hp : p.IsPath) (hb : b.1 = m) : (reflectSlitPath p hb).IsPath := by
  let R := latticeGraphVerticalReflection m
  exact (Walk.isPath_copy (p.map R.toHom)
    (show R.toHom a = verticalFaceReflection m a from rfl)
    (show R.toHom b = b from verticalFaceReflection_fixed hb)).mpr (hp.map R.injective)

private def slitBottomPath {a : Lattice} {m : ℤ} (ha : a.1 ≤ m) :
    latticeGraph.Walk a (m, a.2) :=
  stripRowPath ha rfl

/-- The boundary of the reflected domain in Figure 8, starting at the
bottom of the original path. -/
def reflectedSlitCycle {a b : Lattice} {m : ℤ}
    (p : latticeGraph.Walk a b) (ha : a.1 ≤ m) (hb : b.1 = m) : latticeGraph.Walk a a :=
  let B := slitBottomPath ha
  p.append ((reflectSlitPath p hb).reverse.append ((reflectSlitPath B rfl).append B.reverse))

/-- A simple path which touches its bottom row only at the start and
the comparison column only at the end gives a simple reflected
boundary. The path may visit rows above its endpoint. -/
theorem reflectedSlitCycle_isCycle {a b : Lattice} {m : ℤ}
    (p : latticeGraph.Walk a b) (ha : a.1 < m) (hb : b.1 = m) (hp : p.IsPath)
    (hbot : ∀ x ∈ p.support, x.2 = a.2 → x = a)
    (hleft : ∀ x ∈ p.support, x ≠ b → x.1 < m) :
    (reflectedSlitCycle p ha.le hb).IsCycle := by
  let B := slitBottomPath ha.le
  let P := reflectSlitPath p hb
  let C := reflectSlitPath B rfl
  let U := p.append P.reverse
  let V := C.append B.reverse
  have hP : P.IsPath := reflectSlitPath_isPath hp hb
  have hB : B.IsPath := stripRowPath_isPath (a := a) (b := (m, a.2)) ha.le rfl
  have hC : C.IsPath := reflectSlitPath_isPath hB rfl
  have hxP (x : Lattice) (hx : x ∈ P.reverse.support) :
      verticalFaceReflection m x ∈ p.support := by
    rw [Walk.support_reverse, List.mem_reverse] at hx
    exact (mem_reflectSlitPath_support p hb x).mp hx
  have hU : U.IsPath := by
    apply latticeWalk_isPath_append_of_support_intersection p P.reverse hp
      ((Walk.isPath_reverse_iff P).mpr hP)
    intro x hx hx'
    by_contra hne
    have hne' : verticalFaceReflection m x ≠ b := by
      intro he
      exact hne ((latticeGraphVerticalReflection m).injective (he.trans (verticalFaceReflection_fixed hb).symm))
    have hl := hleft x hx hne
    have hr := hleft _ (hxP x hx') hne'
    change 2 * m - x.1 < m at hr
    omega
  have hxB (x : Lattice) (hx : x ∈ B.reverse.support) : x.1 ≤ m ∧ x.2 = a.2 := by
    rw [Walk.support_reverse, List.mem_reverse] at hx
    obtain ⟨⟨_, hhi⟩, hy⟩ := (mem_stripRowPath_support (a := a) (b := (m, a.2)) ha.le rfl x).mp hx
    exact ⟨hhi, hy⟩
  have hxC (x : Lattice) (hx : x ∈ C.support) : m ≤ x.1 ∧ x.2 = a.2 := by
    have hx' := (mem_reflectSlitPath_support B rfl x).mp hx
    obtain ⟨⟨_, hhi⟩, hy⟩ := (mem_stripRowPath_support (a := a) (b := (m, a.2)) ha.le rfl _).mp hx'
    change 2 * m - x.1 ≤ m at hhi
    exact ⟨by omega, hy⟩
  have hV : V.IsPath := by
    apply latticeWalk_isPath_append_of_support_intersection C B.reverse hC
      ((Walk.isPath_reverse_iff B).mpr hB)
    intro x hx hx'
    exact Prod.ext (le_antisymm (hxB x hx').1 (hxC x hx).1) (hxC x hx).2
  have hdisj : U.support.tail.Disjoint V.support.tail := by
    rw [List.disjoint_left]
    intro x hx hx'
    have hV' : x ∈ C.support ∨ x ∈ B.reverse.support :=
      (Walk.mem_support_append_iff C B.reverse).mp (List.mem_of_mem_tail hx')
    have hrow := hV'.elim (fun h => (hxC x h).2) (fun h => (hxB x h).2)
    rcases (Walk.mem_support_append_iff p P.reverse).mp (List.mem_of_mem_tail hx) with h | h
    · exact latticeWalk_start_notMem_tail_of_path U hU (hbot x h hrow ▸ hx)
    · have he := hbot _ (hxP x h) hrow
      have he' : x = verticalFaceReflection m a := by
        simpa only [verticalFaceReflection_involutive] using congrArg (verticalFaceReflection m) he
      exact latticeWalk_start_notMem_tail_of_path V hV (he' ▸ hx')
  have hab : a ≠ b := by
    intro he
    have hx := congrArg Prod.fst he
    omega
  have hba : b ≠ verticalFaceReflection m a := by
    intro he
    have hx := congrArg Prod.fst he
    change b.1 = 2 * m - a.1 at hx
    omega
  have hlen : 1 < U.length := by
    have h₁ : 0 < p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hab)
    have h₂ : 0 < P.reverse.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hba)
    change 1 < (p.append P.reverse).length
    rw [Walk.length_append]
    omega
  have hcycle := hU.isCycle_append hV hdisj (Or.inl hlen)
  simpa only [U, V, P, C, B, reflectedSlitCycle, Walk.append_assoc] using hcycle

/-- Reflection preserves the cells of the domain enclosed by the
stopped path and its reflected path. -/
theorem latticeCycleInterior_reflectedSlitCycle_invariant {a b : Lattice} {m : ℤ}
    (p : latticeGraph.Walk a b) (ha : a.1 ≤ m) (hb : b.1 = m)
    (hγ : (reflectedSlitCycle p ha hb).IsTrail) (v : Lattice) :
    verticalPrimalReflection m v ∈ latticeCycleInterior (reflectedSlitCycle p ha hb) ↔
      v ∈ latticeCycleInterior (reflectedSlitCycle p ha hb) := by
  apply latticeCycleInterior_verticalReflection _ hγ m _ v
  intro e
  simp only [reflectedSlitCycle, Walk.edges_append, Walk.edges_reverse, List.mem_append,
    List.mem_reverse, mem_reflectSlitPath_edges, verticalFaceReflection_map_edge_involutive]
  tauto

private theorem mem_lifted_support_iff {V : Set Lattice} {a b : generatedFaceDomain V}
    (p : (generatedFaceGraph V).Walk a b) (q : latticeGraph.Walk a.1 b.1)
    (hmap : p.map (generatedFaceGraphInclusion V) = q) (x : generatedFaceDomain V) :
    x ∈ p.support ↔ x.1 ∈ q.support := by
  have hs : p.support.map Subtype.val = q.support :=
    (Walk.support_map (generatedFaceGraphInclusion V) p).symm.trans (congrArg Walk.support hmap)
  rw [← hs, List.mem_map]
  constructor
  · exact fun hx => ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, he⟩
    exact Subtype.ext he ▸ hy

/-- The symmetric quad comparison applies to ambient arcs that bound
a generated domain. We lift the four arcs without changing their
vertices or their order along the boundary. -/
theorem generatedFaceQuad_one_half_le_low_crossing_of_ambient
    {V : Set Lattice} [Fintype V] {a b c d : Lattice}
    (ab : latticeGraph.Walk a b) (bc : latticeGraph.Walk b c)
    (cd : latticeGraph.Walk c d) (da : latticeGraph.Walk d a)
    (had : a ≠ d) (hcb : c ≠ b)
    (hγ : (ab.append (bc.append (cd.append da))).IsCycle)
    (hE : (ab.append (bc.append (cd.append da))).edges.toFinset = ambientGeneratedFaceBoundaryEdges V)
    (R : generatedFaceGraph V ≃g generatedFaceGraph V)
    (hab : ∀ x, (R x).1 ∈ bc.support ↔ x.1 ∈ ab.support)
    (hcd : ∀ x, (R x).1 ∈ da.support ↔ x.1 ∈ cd.support)
    (hparity : ∀ x, ((R x).1.1 + (R x).1.2) % 2 = (x.1.1 + x.1.2) % 2)
    (hboundary : ∀ x, R x ∈ generatedFaceBoundary V ↔ x ∈ generatedFaceBoundary V)
    (ξ : generatedFaceDomain V → ℤ) (t : ℤ)
    (hξ : ∀ x ∈ generatedFaceBoundary V, ξ x + ξ (R x) ≤ 2 * t)
    [Finite (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) ξ)]
    [Nonempty (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) ξ)] :
    (1 / 2 : ℝ) ≤ finiteUniformMass
      (fun h : ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
        (generatedFaceBoundary V) ξ =>
        Crossing Set.univ {x | x.1 ∈ ab.support} {x | x.1 ∈ cd.support}
          (generatedFaceGraph V).Adj (fun x => h.1 x ≤ t)) := by
  classical
  let γ := ab.append (bc.append (cd.append da))
  have he (e : Sym2 Lattice) (he : e ∈ γ.edges) : e ∈ ambientGeneratedFaceBoundaryEdges V :=
    hE ▸ List.mem_toFinset.mpr he
  have hD (x : Lattice) (hx : x ∈ γ.support) : x ∈ generatedFaceDomain V := by
    obtain ⟨e, h, h'⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hγ.not_nil).mp hx
    exact mem_generatedFaceDomain_of_ambient_boundary (he e h) h'
  have hAB (x : Lattice) (hx : x ∈ ab.support) : x ∈ generatedFaceDomain V :=
    hD x ((Walk.mem_support_append_iff ab _).mpr (Or.inl hx))
  have hBC (x : Lattice) (hx : x ∈ bc.support) : x ∈ generatedFaceDomain V :=
    hD x ((Walk.mem_support_append_iff ab _).mpr (Or.inr ((Walk.mem_support_append_iff bc _).mpr (Or.inl hx))))
  have hCD (x : Lattice) (hx : x ∈ cd.support) : x ∈ generatedFaceDomain V :=
    hD x (by
      simp only [γ, Walk.mem_support_append_iff]
      exact Or.inr (Or.inr (Or.inl hx)))
  have hDA (x : Lattice) (hx : x ∈ da.support) : x ∈ generatedFaceDomain V :=
    hD x (by
      simp only [γ, Walk.mem_support_append_iff]
      exact Or.inr (Or.inr (Or.inr hx)))
  have he' (e : Sym2 Lattice) :
      e ∈ γ.edges ↔ e ∈ ab.edges ∨ e ∈ bc.edges ∨ e ∈ cd.edges ∨ e ∈ da.edges := by
    simp only [γ, Walk.edges_append, List.mem_append]
  obtain ⟨AB, hABmap⟩ := exists_lift_generatedFaceBoundaryWalk ab hAB
    (fun e h => he e ((he' e).mpr (Or.inl h)))
  obtain ⟨BC, hBCmap⟩ := exists_lift_generatedFaceBoundaryWalk bc hBC
    (fun e h => he e ((he' e).mpr (Or.inr (Or.inl h))))
  obtain ⟨CD, hCDmap⟩ := exists_lift_generatedFaceBoundaryWalk cd hCD
    (fun e h => he e ((he' e).mpr (Or.inr (Or.inr (Or.inl h)))))
  obtain ⟨DA, hDAmap⟩ := exists_lift_generatedFaceBoundaryWalk da hDA
    (fun e h => he e ((he' e).mpr (Or.inr (Or.inr (Or.inr h)))))
  let Γ := AB.append (BC.append (CD.append DA))
  have hm : Γ.map (generatedFaceGraphInclusion V) = γ := by
    simp only [Γ, γ, Walk.map_append, hABmap, hBCmap, hCDmap, hDAmap]
    rfl
  have hΓ : Γ.IsCycle :=
    Walk.IsCycle.of_map (show (Γ.map (generatedFaceGraphInclusion V)).IsCycle from
      hm.symm ▸ (show γ.IsCycle from hγ))
  have hΓE := edges_toFinset_eq_generatedFaceBoundaryEdges_of_map Γ
    ((congrArg (fun w : latticeGraph.Walk a a => w.edges.toFinset) hm).trans hE)
  have hRAB (x : generatedFaceDomain V) : R x ∈ BC.support ↔ x ∈ AB.support :=
    (mem_lifted_support_iff BC bc hBCmap (R x)).trans
      ((hab x).trans (mem_lifted_support_iff AB ab hABmap x).symm)
  have hRCD (x : generatedFaceDomain V) : R x ∈ DA.support ↔ x ∈ CD.support :=
    (mem_lifted_support_iff DA da hDAmap (R x)).trans
      ((hcd x).trans (mem_lifted_support_iff CD cd hCDmap x).symm)
  have hA : {x | x ∈ AB.support} = {x | x.1 ∈ ab.support} :=
    Set.ext (mem_lifted_support_iff AB ab hABmap)
  have hC : {x | x ∈ CD.support} = {x | x.1 ∈ cd.support} :=
    Set.ext (mem_lifted_support_iff CD cd hCDmap)
  have h := generatedFaceQuad_one_half_le_low_crossing AB BC CD DA
    (fun heq => had (congrArg Subtype.val heq)) (fun heq => hcb (congrArg Subtype.val heq))
    hΓ hΓE R hRAB hRCD (generatedFaceBoundary V) ξ (fun x => x.1.1 + x.1.2)
    hparity hboundary t hξ
  rwa [hA, hC] at h

private theorem mem_reflectedSlitBottom_support {a : Lattice} {m : ℤ} (ha : a.1 ≤ m) (x : Lattice) :
    x ∈ (reflectSlitPath (slitBottomPath ha) rfl).support ↔
      x.2 = a.2 ∧ m ≤ x.1 ∧ x.1 ≤ 2 * m - a.1 := by
  rw [mem_reflectSlitPath_support, slitBottomPath,
    mem_stripRowPath_support (a := a) (b := (m, a.2))]
  change ((a.1 ≤ 2 * m - x.1 ∧ 2 * m - x.1 ≤ m) ∧ x.2 = a.2) ↔ _
  omega

/-- Every face of the opposite bottom segment belongs to the reflected
boundary walk. -/
theorem mem_reflectedSlitCycle_support_of_bottom {a b x : Lattice} {m : ℤ}
    (p : latticeGraph.Walk a b) (ha : a.1 ≤ m) (hb : b.1 = m)
    (hx : x.2 = a.2 ∧ m ≤ x.1 ∧ x.1 ≤ 2 * m - a.1) :
    x ∈ (reflectedSlitCycle p ha hb).support := by
  simp only [reflectedSlitCycle, Walk.mem_support_append_iff]
  exact Or.inr (Or.inr (Or.inl ((mem_reflectedSlitBottom_support ha x).mpr hx)))

/-- The reflected domain lies between the same rows as the stopped
path, with its two sides contained in the reflected width bounds. -/
theorem generatedFaceDomain_reflectedSlitCycle_subset_rectangle {a b : Lattice} {l m s t : ℤ}
    (p : latticeGraph.Walk a b) (ha : a.1 ≤ m) (hb : b.1 = m)
    (hP : ∀ x ∈ p.support, x ∈ Set.Icc l m ×ˢ Set.Icc s t) :
    generatedFaceDomain (latticeCycleInterior (reflectedSlitCycle p ha hb)) ⊆
      Set.Icc l (2 * m - l) ×ˢ Set.Icc s t := by
  apply generatedFaceDomain_latticeCycleInterior_subset_rectangle
  intro x hx
  simp only [reflectedSlitCycle, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
    mem_reflectSlitPath_support] at hx
  have ha' := hP a p.start_mem_support
  rcases hx with hx | hx | hx | hx
  · obtain ⟨⟨hlo, hhi⟩, hy⟩ := hP x hx
    exact ⟨⟨hlo, by have := ha'.1.1; omega⟩, hy⟩
  · obtain ⟨⟨hlo, hhi⟩, hy⟩ := hP _ hx
    change l ≤ 2 * m - x.1 at hlo
    change 2 * m - x.1 ≤ m at hhi
    exact ⟨⟨by have := ha'.1.1; omega, by omega⟩, hy⟩
  · obtain ⟨⟨hlo, hhi⟩, hy⟩ := (mem_stripRowPath_support (a := a) (b := (m, a.2)) ha rfl _).mp hx
    change a.1 ≤ 2 * m - x.1 at hlo
    change 2 * m - x.1 ≤ m at hhi
    exact ⟨⟨by have := ha'.1.1; omega, by have := ha'.1.1; omega⟩, hy.symm ▸ ha'.2⟩
  · obtain ⟨⟨hlo, hhi⟩, hy⟩ := (mem_stripRowPath_support (a := a) (b := (m, a.2)) ha rfl _).mp hx
    exact ⟨⟨ha'.1.1.trans hlo, by have := ha'.1.1; omega⟩, hy.symm ▸ ha'.2⟩

/-- The low crossing in the reflected domain excludes a high strip
crossing starting between the original path and the comparison line.
The stopped path and the low crossing form a walk between two bottom
faces lying on opposite sides of the high crossing. -/
theorem not_high_stripCrossing_of_low_reflectedSlit_crossing
    {a b u v : Lattice} {l m lo hi : ℤ} (hlt : lo < hi) (huv : u.2 < v.2)
    (p : latticeGraph.Walk a b) (ha : a.1 ≤ m) (hb : b.1 = m) (ha₀ : a.2 = u.2)
    (hstart : a.1 < u.1 ∧ u.1 < m)
    (hP : ∀ x ∈ p.support, x ∈ Set.Icc l m ×ˢ Set.Icc u.2 v.2)
    (q : latticeGraph.Walk u v) (hq : q.IsPath)
    (hQ : ∀ x ∈ q.support, u.2 ≤ x.2)
    (hcontact : ∀ x ∈ q.support, x.2 = u.2 → x = u)
    (h : Lattice → ℤ) (hpLow : ∀ x ∈ p.support, h x ≤ lo)
    (hpCross :
      let V := latticeCycleInterior (reflectedSlitCycle p ha hb)
      Crossing Set.univ {x | x.1 ∈ p.support}
        {x | x.1.2 = a.2 ∧ m ≤ x.1.1 ∧ x.1.1 ≤ 2 * m - a.1}
        (generatedFaceGraph V).Adj (fun x => h x.1 ≤ lo)) :
    ¬ ∀ x ∈ q.support, hi ≤ h x := by
  intro hqHigh
  let V := latticeCycleInterior (reflectedSlitCycle p ha hb)
  obtain ⟨faces, hne, hx, hy, hfaces, hchain⟩ := hpCross
  let w : (generatedFaceGraph V).Walk (faces.head hne) (faces.getLast hne) :=
    Walk.ofSupport faces hne hchain
  have hw (x : generatedFaceDomain V) (hx : x ∈ w.support) : h x.1 ≤ lo := by
    change x ∈ (Walk.ofSupport faces hne hchain).support at hx
    rw [Walk.support_ofSupport] at hx
    exact (hfaces x hx).2
  let f := generatedFaceGraphInclusion V
  let w₀ := p.takeUntil (faces.head hne).1 hx
  let r := w₀.append (w.map f)
  have hDr := generatedFaceDomain_reflectedSlitCycle_subset_rectangle p ha hb hP
  have hs (z : Lattice) (hz : z ∈ r.support) :
      (u.2 ≤ z.2 ∧ z.2 ≤ v.2) ∧ h z ≤ lo := by
    rcases (Walk.mem_support_append_iff w₀ (w.map f)).mp hz with hz | hz
    · have hz' := p.support_takeUntil_subset_support hx hz
      exact ⟨(hP z hz').2, hpLow z hz'⟩
    · have hmap : z ∈ w.support.map Subtype.val := Walk.support_map f w ▸ hz
      obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hmap
      exact ⟨(hDr z'.2).2, hw z' hz'⟩
  obtain ⟨z, hz, hz'⟩ := stripCrossing_intersects_bottomWalk q hq huv hQ hcontact
    r ha₀ (hy.1.trans ha₀) ⟨hstart.1, hstart.2.trans_le hy.2.1⟩ (fun z hz => (hs z hz).1)
  exact (not_le_of_gt hlt) ((hqHigh z hz).trans (hs z hz').2)

/-- The reflected domain has a low crossing with probability at
least one half when the trace is bounded by `k`, the two indicated
arcs are bounded by `s`, and `k + s ≤ 2 * t`. -/
theorem reflectedSlit_one_half_le_low_crossing_of_bounds {a b : Lattice} {m k s t : ℤ}
    (p : latticeGraph.Walk a b) (ha : a.1 < m) (hb : b.1 = m) (hp : p.IsPath)
    (hbot : ∀ x ∈ p.support, x.2 = a.2 → x = a)
    (hleft : ∀ x ∈ p.support, x ≠ b → x.1 < m) (hks : k + s ≤ 2 * t)
    [Fintype (latticeCycleInterior (reflectedSlitCycle p ha.le hb))]
    (ξ : generatedFaceDomain (latticeCycleInterior (reflectedSlitCycle p ha.le hb)) → ℤ)
    (hmax : ∀ x ∈ generatedFaceBoundary (latticeCycleInterior (reflectedSlitCycle p ha.le hb)), ξ x ≤ k)
    (hsmall : ∀ x, (x.1 ∈ p.support ∨ x.1.2 = a.2 ∧ m ≤ x.1.1 ∧ x.1.1 ≤ 2 * m - a.1) →
      ξ x ≤ s) :
    let V := latticeCycleInterior (reflectedSlitCycle p ha.le hb)
    ∀ [Finite (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
        (generatedFaceBoundary V) ξ)]
      [Nonempty (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
        (generatedFaceBoundary V) ξ)],
      (1 / 2 : ℝ) ≤ finiteUniformMass
        (fun h : ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
          (generatedFaceBoundary V) ξ =>
          Crossing Set.univ {x | x.1 ∈ p.support}
            {x | x.1.2 = a.2 ∧ m ≤ x.1.1 ∧ x.1.1 ≤ 2 * m - a.1}
            (generatedFaceGraph V).Adj (fun x => h.1 x ≤ t)) := by
  classical
  intro V _ _
  let B := slitBottomPath ha.le
  let C := reflectSlitPath B rfl
  let P := (reflectSlitPath p hb).reverse
  let γ := reflectedSlitCycle p ha.le hb
  have hγ := reflectedSlitCycle_isCycle p ha hb hp hbot hleft
  have hV := latticeCycleInterior_reflectedSlitCycle_invariant p ha.le hb hγ.isTrail
  let R := generatedFaceVerticalReflection m hV
  have hR (x : generatedFaceDomain V) : (R x).1 = verticalFaceReflection m x.1 := rfl
  have hpR (x : Lattice) : verticalFaceReflection m x ∈ P.support ↔ x ∈ p.support := by
    simp only [P, Walk.support_reverse, List.mem_reverse, mem_reflectSlitPath_support,
      verticalFaceReflection_involutive]
  have hcR (x : Lattice) : verticalFaceReflection m x ∈ B.reverse.support ↔ x ∈ C.support := by
    simp only [C, Walk.support_reverse, List.mem_reverse, mem_reflectSlitPath_support]
  have hξ (x : generatedFaceDomain V) (hx : x ∈ generatedFaceBoundary V) :
      ξ x + ξ (R x) ≤ 2 * (t) := by
    have hs := (mem_generatedFaceBoundary_latticeCycleInterior_iff γ hγ x).mp hx
    simp only [γ, reflectedSlitCycle, Walk.mem_support_append_iff] at hs
    change x.1 ∈ p.support ∨ x.1 ∈ P.support ∨ x.1 ∈ C.support ∨ x.1 ∈ B.reverse.support at hs
    have small_C (y : generatedFaceDomain V) (hy : y.1 ∈ C.support) : ξ y ≤ s :=
      hsmall y (Or.inr ((mem_reflectedSlitBottom_support ha.le y.1).mp hy))
    have small : ξ x ≤ s ∨ ξ (R x) ≤ s := by
      rcases hs with h | h | h | h
      · exact Or.inl (hsmall x (Or.inl h))
      · apply Or.inr
        apply hsmall (R x)
        apply Or.inl
        rw [hR]
        exact (hpR (verticalFaceReflection m x.1)).mp (by simpa only [verticalFaceReflection_involutive] using h)
      · exact Or.inl (small_C x h)
      · apply Or.inr
        apply small_C (R x)
        rw [hR]
        exact (hcR (verticalFaceReflection m x.1)).mp (by simpa only [verticalFaceReflection_involutive] using h)
    have hxr := hmax (R x) ((generatedFaceVerticalReflection_boundary m hV x).mpr hx)
    rcases small with h | h
    · have hxx := hmax x hx
      omega
    · have hxx := hmax x hx
      omega
  have had : a ≠ (m, a.2) := by
    intro he
    have hx := congrArg Prod.fst he
    change a.1 = m at hx
    omega
  have hcb : verticalFaceReflection m a ≠ b := by
    intro he
    have hx := congrArg Prod.fst he
    change 2 * m - a.1 = b.1 at hx
    omega
  have hE := (ambientGeneratedFaceBoundaryEdges_latticeCycleInterior γ hγ.isTrail).symm
  have h := generatedFaceQuad_one_half_le_low_crossing_of_ambient p P C B.reverse had hcb
    hγ hE R (fun x => hpR x.1) (fun x => hcR x.1)
    (generatedFaceVerticalReflection_parity m hV) (generatedFaceVerticalReflection_boundary m hV) ξ t hξ
  have hC : {x : generatedFaceDomain V | x.1 ∈ C.support} =
      {x | x.1.2 = a.2 ∧ m ≤ x.1.1 ∧ x.1.1 ≤ 2 * m - a.1} :=
    Set.ext (fun x => mem_reflectedSlitBottom_support ha.le x.1)
  rwa [hC] at h


/-- The reflected domain has a low crossing from the stopped path to
the opposite bottom segment with probability at least one half. The
trace on these two arcs is at most `k / 4` and the full trace is at
most `k`. This is the final comparison inside the reflected domain
in DCKMO Lemma 3.5. -/
theorem reflectedSlit_one_half_le_low_crossing {a b : Lattice} {m k : ℤ}
    (p : latticeGraph.Walk a b) (ha : a.1 < m) (hb : b.1 = m) (hp : p.IsPath)
    (hbot : ∀ x ∈ p.support, x.2 = a.2 → x = a)
    (hleft : ∀ x ∈ p.support, x ≠ b → x.1 < m) (hk : 44 ≤ k)
    [Fintype (latticeCycleInterior (reflectedSlitCycle p ha.le hb))]
    (ξ : generatedFaceDomain (latticeCycleInterior (reflectedSlitCycle p ha.le hb)) → ℤ)
    (hmax : ∀ x ∈ generatedFaceBoundary (latticeCycleInterior (reflectedSlitCycle p ha.le hb)), ξ x ≤ k)
    (hsmall : ∀ x, (x.1 ∈ p.support ∨ x.1.2 = a.2 ∧ m ≤ x.1.1 ∧ x.1.1 ≤ 2 * m - a.1) →
      ξ x ≤ k / 4) :
    let V := latticeCycleInterior (reflectedSlitCycle p ha.le hb)
    ∀ [Finite (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
        (generatedFaceBoundary V) ξ)]
      [Nonempty (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
        (generatedFaceBoundary V) ξ)],
      (1 / 2 : ℝ) ≤ finiteUniformMass
        (fun h : ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
          (generatedFaceBoundary V) ξ =>
          Crossing Set.univ {x | x.1 ∈ p.support}
            {x | x.1.2 = a.2 ∧ m ≤ x.1.1 ∧ x.1.1 ≤ 2 * m - a.1}
            (generatedFaceGraph V).Adj (fun x => h.1 x ≤ (3 * k) / 4 - 5)) := by
  intro V _ _
  have hsum : k + k / 4 ≤ 2 * ((3 * k) / 4 - 5) :=
    slit_trace_pair_sum_le hk le_rfl (by omega) (Or.inr le_rfl)
  exact reflectedSlit_one_half_le_low_crossing_of_bounds p ha hb hp hbot hleft hsum ξ hmax hsmall

end SquareIce.RaySpinka.DCKMOBoundaryPushing
