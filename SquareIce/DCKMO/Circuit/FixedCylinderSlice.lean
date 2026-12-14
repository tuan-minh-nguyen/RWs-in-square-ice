import SquareIce.DCKMO.Circuit.ComponentBoundary
import SquareIce.DCKMO.Circuit.SliceSelection

/-!
# Fixed slices of lifted cylinder components

We select the middle component before filling the unrevealed faces.
The interval of top faces lets us apply the same selection to rooted
crossings with different endpoints on the top row.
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

/-- On a fixed cylinder revelation, one component of an interior slice
is crossed by every ordinary walk from the specified bottom face to the
top row. The choice is made on the lifted component before the filling
is sampled, and the crossing uses faces of the original walk. -/
theorem exists_fixed_slice_cycle_of_liftedCylinderComponent
    (hN : 2 < N + 1) (hR : ∀ r ∈ R, (r : Face N m).2 = 0)
    (c : (cylinderFaceGraph (cylinderClosedLowerCluster f t R)ᶜ).ConnectedComponent)
    (e : c.supp ↪ Lattice)
    (hproj : ∀ v : c.supp, cylinderColumn (N + 1) (e v).1 = v.1.1.1 ∧
      (e v).2 = (v.1.1.2.val : ℤ))
    (hadj : ∀ u v : c.supp, CylinderFaceAdjacent u.1.1 v.1.1 → ColoringAdjacent (e u) (e v))
    (l r : ℤ) (hwidth : ∀ v : c.supp, (e v).1 ∈ Ioc l r) {s t : ℤ}
    (hst : s ≤ t) (ht : t < (m + 1 : ℕ))
    (u v₀ : c.supp) (hu : (e u).2 < s) (hv₀ : (e v₀).2 = (m + 1 : ℕ)) :
    let W := range e
    let T := W ∩ rectangularPrimalCells l r (s - 1) t
    ∃ (d : (latticeGraph.induce T).ConnectedComponent) (b : Lattice) (δ : latticeGraph.Walk b b),
      δ.IsCycle ∧ latticeCycleInterior δ = Subtype.val '' d.supp ∧
      ∀ (v : c.supp), (e v).2 = (m + 1 : ℕ) → ∀ w : latticeGraph.Walk (e u) (e v),
        (∀ z ∈ w.support, z ∈ W) →
        ∃ (x y : Lattice) (q : latticeGraph.Walk x y), x.2 = s ∧ y.2 = t ∧
          ∀ z ∈ q.support, z ∈ w.support ∧ z ∈ latticeCycleInterior δ := by
  obtain ⟨a, γ, hγ, hγW⟩ := exists_cycle_liftedCylinderComponent hN hR c e hproj hadj
  let V := latticeCycleInterior γ
  have huV : e u ∈ V := by
    change e u ∈ latticeCycleInterior γ
    rw [hγW]
    exact mem_range_self u
  have hv₀V : e v₀ ∈ V := by
    change e v₀ ∈ latticeCycleInterior γ
    rw [hγW]
    exact mem_range_self v₀
  have hwide (z : Lattice) (hz : z ∈ V) : z.1 ∈ Ioc l r := by
    change z ∈ latticeCycleInterior γ at hz
    rw [hγW] at hz
    obtain ⟨x, rfl⟩ := hz
    exact hwidth x
  obtain ⟨d, b, δ, hδ, hδT, hfixed⟩ :=
    exists_fixed_clipped_cycle_crossed_by_all_walks γ hγ l r hst hwide
      (u := ⟨e u, huV⟩) (v := ⟨e v₀, hv₀V⟩) hu (hv₀.symm ▸ ht)
  have hsub : latticeCycleInterior δ ⊆ V ∩ rectangularPrimalCells l r (s - 1) t := by
    rw [hδT]
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  have happly (v : c.supp) (hv : (e v).2 = (m + 1 : ℕ)) (w : latticeGraph.Walk (e u) (e v))
      (hw : ∀ z ∈ w.support, z ∈ range e) :
      ∃ (x y : Lattice) (q : latticeGraph.Walk x y), x.2 = s ∧ y.2 = t ∧
        ∀ z ∈ q.support, z ∈ w.support ∧ z ∈ latticeCycleInterior δ := by
    classical
    let M : ℤ := (m + 1 : ℕ)
    let p : latticeGraph.Walk (e v) (e v₀) :=
      if h : (e v).1 ≤ (e v₀).1 then stripRowPath h (hv.trans hv₀.symm)
      else (stripRowPath (le_of_not_ge h) (hv₀.trans hv.symm)).reverse
    have hp (z : Lattice) (hz : z ∈ p.support) : z ∈ range e ∧ z.2 = M := by
      have ht₀ (v' : c.supp) (h : (e v').2 = M) : ((e v').1, M) ∈ range e :=
        (Prod.ext rfl h : e v' = ((e v').1, M)) ▸ mem_range_self v'
      have hbox (x y : c.supp) (hx : (e x).2 = M) (hy : (e y).2 = M)
          (hxy : (e x).1 ≤ (e y).1)
          (h : z ∈ (stripRowPath hxy (hx.trans hy.symm)).support) :
          z ∈ range e ∧ z.2 = M := by
        obtain ⟨hz₁, hz₂⟩ := (mem_stripRowPath_support hxy (hx.trans hy.symm) z).mp h
        have hzM := hz₂.trans hx
        have hmem := liftedCylinderComponent_top_interval hN hR e hproj hadj (ht₀ x hx) (ht₀ y hy) hz₁
        exact ⟨(Prod.ext rfl hzM.symm : (z.1, M) = z) ▸ hmem, hzM⟩
      dsimp only [p] at hz
      split at hz
      · exact hbox v v₀ hv hv₀ _ hz
      · rw [Walk.support_reverse, List.mem_reverse] at hz
        exact hbox v₀ v hv₀ hv _ hz
    let w' := w.append p
    have hw' (z : Lattice) (hz : z ∈ w'.support) : z ∈ V := by
      change z ∈ latticeCycleInterior γ
      rw [hγW]
      exact ((Walk.mem_support_append_iff w p).mp hz).elim (hw z) (fun hz => (hp z hz).1)
    obtain ⟨x, y, q, hx, hy, hq⟩ := hfixed (w'.induce V hw')
    let F : latticeGraph.induce V →g latticeGraph := ⟨Subtype.val, fun h => h⟩
    refine ⟨x.1, y.1, q.map F, hx, hy, fun z hz => ?_⟩
    rw [Walk.support_map] at hz
    obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
    obtain ⟨hzw', hzδ⟩ := hq z' hz'
    rw [Walk.support_induce] at hzw'
    rcases (Walk.mem_support_append_iff w p).mp ((List.mem_attachWith hw' z').mp hzw') with hzw | hzp
    · exact ⟨hzw, hzδ⟩
    · have hrow := (hp z'.1 hzp).2
      have hzle := (hsub hzδ).2.2.2
      change z'.1.2 ≤ t at hzle
      rw [hrow] at hzle
      exact (ht.not_ge hzle).elim
  have hcomp : ∃ d' : (latticeGraph.induce (range e ∩
      rectangularPrimalCells l r (s - 1) t)).ConnectedComponent,
      latticeCycleInterior δ = Subtype.val '' d'.supp := by
    rw [← hγW]
    exact ⟨d, hδT⟩
  obtain ⟨d', hd'⟩ := hcomp
  exact ⟨d', b, δ, hδ, hd', happly⟩


/-- One fixed clipped domain contains an ordinary crossing of the
slice for every compatible filling with a rooted level crossing.
The height along the ordinary crossing is at least one below the
rooted level. -/
theorem exists_fixed_slice_cycle_for_rooted_crossings {k : ℕ}
    (hhalf : 2 * k = N + 1) (hN : 2 < N + 1) (hR : ∀ r ∈ R, (r : Face N m).2 = 0)
    (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    (c : (cylinderFaceGraph (cylinderClosedLowerCluster f 1 R)ᶜ).ConnectedComponent)
    (e : c.supp ↪ Lattice)
    (hproj : ∀ v : c.supp, cylinderColumn (N + 1) (e v).1 = v.1.1.1 ∧
      (e v).2 = (v.1.1.2.val : ℤ))
    (hadj : ∀ u v : c.supp, CylinderFaceAdjacent u.1.1 v.1.1 → ColoringAdjacent (e u) (e v))
    (l r : ℤ) (hwidth : ∀ v : c.supp, (e v).1 ∈ Ioc l r) {s t : ℤ}
    (hs : 0 < s) (hst : s ≤ t) (ht : t < (m + 1 : ℕ))
    (u v₀ : c.supp) {r₀ : Fin (N + 1)} (hu : u.1.1 = (r₀, 0)) (hv₀ : v₀.1.1.2 = Fin.last (m + 1)) :
    let W := range e
    let T := W ∩ rectangularPrimalCells l r (s - 1) t
    ∃ (d : (latticeGraph.induce T).ConnectedComponent) (b : Lattice) (δ : latticeGraph.Walk b b),
      δ.IsCycle ∧ latticeCycleInterior δ = Subtype.val '' d.supp ∧
      ∀ (g : cylinderComponentHeights N (m + 1) k 0 (cylinderClosedLowerCluster f 1 R)ᶜ f c)
        {L : ℤ}, 3 < L → HasComponentVerticalLevelCrossing c g.1 r₀ L →
          ∃ (x y : Lattice) (q : latticeGraph.Walk x y), x.2 = s ∧ y.2 = t ∧
            ∀ z ∈ q.support, z ∈ latticeCycleInterior δ ∧
              ∃ v : c.supp, e v = z ∧ L - 1 ≤ g.1 v := by
  have hu' : (e u).2 < s := by simpa [hproj u, hu] using hs
  have hv₀' : (e v₀).2 = (m + 1 : ℕ) := by simp [hproj v₀, hv₀]
  obtain ⟨d, b, δ, hδ, hδT, hfixed⟩ :=
    exists_fixed_slice_cycle_of_liftedCylinderComponent hN hR c e hproj hadj l r hwidth
      hst ht u v₀ hu' hv₀'
  refine ⟨d, b, δ, hδ, hδT, ?_⟩
  intro g L hL hc
  let W := range e
  let ι : c.supp ↪ W := ⟨fun x => ⟨e x, mem_range_self x⟩,
    fun {_ _} h => e.injective (congrArg Subtype.val h)⟩
  obtain ⟨u', v, hu', hv, p, hp⟩ :=
    exists_planar_rooted_ordinary_crossing f R c hhalf hf ι hadj g hL hc
  have heu : u' = u := Subtype.ext (Subtype.ext (hu'.trans hu.symm))
  subst u'
  let F : latticeGraph.induce W →g latticeGraph := ⟨Subtype.val, fun h => h⟩
  let w : latticeGraph.Walk (e u) (e v) := p.1.map F
  have hw (z : Lattice) (hz : z ∈ w.support) : ∃ v : c.supp, e v = z ∧ L - 1 ≤ g.1 v := by
    rw [Walk.support_map] at hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    obtain ⟨y, hy, hheight⟩ := hp x hx
    exact ⟨y, congrArg Subtype.val hy, hheight⟩
  have hvtop : (e v).2 = (m + 1 : ℕ) := by simp [hproj v, hv]
  obtain ⟨x, y, q, hx, hy, hq⟩ := hfixed v hvtop w
    (fun z hz => let ⟨v, hv, _⟩ := hw z hz; ⟨v, hv⟩)
  exact ⟨x, y, q, hx, hy, fun z hz => ⟨(hq z hz).2, hw z (hq z hz).1⟩⟩


private theorem cylinderComponentHeights_restriction_mem {k : ℕ} {D : Finset (Face N m)}
    {c : (cylinderFaceGraph D).ConnectedComponent} {η : Fin (N + 1) → Fin (m + 2) → ℤ}
    (hη : η ∈ conditionedCylinderHeights N (m + 1) k 0 D f) :
    (fun v : c.supp => η v.1.1.1 v.1.1.2) ∈ cylinderComponentHeights N (m + 1) k 0 D f c := by
  simp only [cylinderComponentHeights, Finset.mem_image]
  exact ⟨η, hη, rfl⟩

/-- The fixed planar slice corresponds to a connected set of unrevealed
cylinder faces. In every compatible filling, a rooted level crossing
crosses this set at height at least one below its level. -/
theorem exists_fixed_cylinder_slice_for_rooted_crossings {k : ℕ}
    (hhalf : 2 * k = N + 1) (hN : 2 < N + 1) (hR : ∀ r ∈ R, (r : Face N m).2 = 0)
    (hf : f ∈ cylinderHeightFinset N (m + 1) k 0) :
    let D := (cylinderClosedLowerCluster f 1 R)ᶜ
    ∀ (c : (cylinderFaceGraph D).ConnectedComponent) (e : c.supp ↪ Lattice)
      (_ : ∀ v : c.supp, cylinderColumn (N + 1) (e v).1 = v.1.1.1 ∧
        (e v).2 = (v.1.1.2.val : ℤ))
      (_ : ∀ u v : c.supp, CylinderFaceAdjacent u.1.1 v.1.1 ↔ ColoringAdjacent (e u) (e v))
      (l r : ℤ) (_ : ∀ v : c.supp, (e v).1 ∈ Ioc l r)
      (s t : ℕ) (_ : 0 < s) (_ : s ≤ t) (_ : t < m + 1)
      (u v₀ : c.supp) (r₀ : Fin (N + 1)) (_ : u.1.1 = (r₀, 0)) (_ : v₀.1.1.2 = Fin.last (m + 1)),
      ∃ (F : Finset (Face N m)) (hsub : F ⊆ D),
        (cylinderFaceGraph F).Connected ∧
        (∀ z : F, (cylinderFaceGraph D).connectedComponentMk ⟨z.1, hsub z.2⟩ = c ∧
          s ≤ z.1.2.val ∧ z.1.2.val ≤ t) ∧
        ∀ η ∈ conditionedCylinderHeights N (m + 1) k 0 D f, ∀ {L : ℤ}, 3 < L →
          HasComponentVerticalLevelCrossing c (fun v => η v.1.1.1 v.1.1.2) r₀ L →
          RaySpinka.HeightRSW.Crossing univ {x : F | x.1.2.val = s} {y | y.1.2.val = t}
            (cylinderFaceGraph F).Adj (fun z => L - 1 ≤ η z.1.1 z.1.2) := by
  classical
  intro D c e hproj hadj l r hwidth s t hs hst ht u v₀ r₀ hu hv₀
  obtain ⟨d, b, δ, hδ, hδT, hfixed⟩ := exists_fixed_slice_cycle_for_rooted_crossings
    hhalf hN hR hf c e hproj (fun x y => (hadj x y).mp) l r hwidth
      (s := (s : ℤ)) (t := (t : ℤ)) (by exact_mod_cast hs) (by exact_mod_cast hst)
      (by exact_mod_cast ht) u v₀ hu hv₀
  let V := latticeCycleInterior δ
  have hV (x : V) : x.1 ∈ range e ∩ rectangularPrimalCells l r ((s : ℤ) - 1) t := by
    have hx : x.1 ∈ latticeCycleInterior δ := x.2
    rw [hδT] at hx
    obtain ⟨z, _, he⟩ := hx
    exact he ▸ z.2
  let proj (x : V) : c.supp := (Equiv.ofInjective e e.injective).symm ⟨x.1, (hV x).1⟩
  have hproj' (x : V) : e (proj x) = x.1 :=
    congrArg Subtype.val ((Equiv.ofInjective e e.injective).apply_symm_apply ⟨x.1, (hV x).1⟩)
  let F := ((Finset.univ : Finset c.supp).filter fun z => e z ∈ V).image fun z => z.1.1
  have hsub : F ⊆ D := by
    intro z hz
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
    exact w.1.2
  let j (x : V) : F :=
    ⟨(proj x).1.1, Finset.mem_image.mpr ⟨proj x,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hproj' x).symm ▸ x.2⟩, rfl⟩⟩
  have hsurj : Function.Surjective j := by
    intro z
    obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp z.2
    let x : V := ⟨e w, (Finset.mem_filter.mp hw).2⟩
    have hx : proj x = w := e.injective (hproj' x)
    exact ⟨x, Subtype.ext ((congrArg (fun v : c.supp => v.1.1) hx).trans hwe)⟩
  let J : latticeGraph.induce V →g cylinderFaceGraph F :=
    ⟨j, fun {x y} h => by
      refine ⟨?_, (hadj (proj x) (proj y)).mpr ?_⟩
      · intro he
        have hh : proj x = proj y :=
          Subtype.ext (Subtype.ext (congrArg (fun z : F => z.1) he))
        have he' : e (proj x) = e (proj y) := congrArg e hh
        exact h.ne (Subtype.ext ((hproj' x).symm.trans (he'.trans (hproj' y))))
      · rw [hproj' x, hproj' y]
        exact h⟩
  have hrow (z : V) : ((j z).1.2.val : ℤ) = z.1.2 :=
    ((hproj (proj z)).2).symm.trans (congrArg Prod.snd (hproj' z))
  have hconn : (cylinderFaceGraph F).Connected := by
    obtain ⟨x, hx⟩ := d.nonempty_supp
    have hxV : x.1 ∈ V := by
      change x.1 ∈ latticeCycleInterior δ
      rw [hδT]
      exact ⟨x, hx, rfl⟩
    let _ : Nonempty F := ⟨j ⟨x.1, hxV⟩⟩
    exact ⟨(latticeCycleInterior_preconnected δ hδ).map J hsurj⟩
  refine ⟨F, hsub, hconn, ?_, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := hsurj y
    obtain ⟨hlo, hhi⟩ := (hV z).2.2
    have hrw := hrow z
    have hs' : (s : ℤ) ≤ ((j z).1.2.val : ℤ) := by omega
    have ht' : ((j z).1.2.val : ℤ) ≤ (t : ℤ) := by omega
    exact ⟨(proj z).2, by exact_mod_cast hs', by exact_mod_cast ht'⟩
  · intro η hη L hL hcross
    let g : cylinderComponentHeights N (m + 1) k 0 D f c :=
      ⟨fun v => η v.1.1.1 v.1.1.2, cylinderComponentHeights_restriction_mem hη⟩
    obtain ⟨x, y, q, hx, hy, hq⟩ := hfixed g hL hcross
    have hqin (z : Lattice) (hz : z ∈ q.support) : z ∈ V := (hq z hz).1
    let w := (q.induce V hqin).map J
    refine ⟨w.support, w.support_ne_nil, ?_, ?_, ?_, w.isChain_adj_support⟩
    · rw [Walk.head_support]
      change (j ⟨x, hqin x q.start_mem_support⟩).1.2.val = s
      have hh := hrow ⟨x, hqin x q.start_mem_support⟩
      exact_mod_cast hh.trans hx
    · rw [Walk.getLast_support]
      change (j ⟨y, hqin y q.end_mem_support⟩).1.2.val = t
      have hh := hrow ⟨y, hqin y q.end_mem_support⟩
      exact_mod_cast hh.trans hy
    · intro z hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [Walk.support_induce] at hw
      obtain ⟨v, hv, hval⟩ := (hq w.1 ((List.mem_attachWith hqin w).mp hw)).2
      have he : proj w = v := e.injective ((hproj' w).trans hv.symm)
      refine ⟨trivial, ?_⟩
      change L - 1 ≤ g.1 (proj w)
      rwa [he]

end
end SquareIce.RaySpinka.DCKMOCylinderComponentLaw
