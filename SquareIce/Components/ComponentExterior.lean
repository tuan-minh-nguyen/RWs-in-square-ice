import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Exterior of an unexplored connected component

Fresh Lean 4.33.1 adaptation of the generic graph argument in
PottsContinuity-lean, commit `f458b1980a1a41ef5d7febc670fd16bdaadb48bf`, file
`PottsContinuity/Thm3/Prop4/ComplementComponentConnectivity.lean` (Apache-2.0).
The statement uses only `SimpleGraph`; it has no Potts, planar, finite, or
probabilistic hypothesis.  It is not a definition of square-ice `OddOpenStep`
or of the `EqvGen`-based band component.
-/

namespace SquareIce.ExternalComponents

open SimpleGraph

noncomputable section

/-- Original vertex labels of one component outside an explored set. -/
def outsideComponentLabels {V : Type*} (G : SimpleGraph V) (S : Set V)
    (C : (G.induce Sᶜ).ConnectedComponent) : Set V :=
  Subtype.val '' C.supp

/-- The component remains preconnected on its original vertex labels. -/
theorem outsideComponentLabels_preconnected {V : Type*} (G : SimpleGraph V)
    (S : Set V) (C : (G.induce Sᶜ).ConnectedComponent) :
    (G.induce (outsideComponentLabels G S C)).Preconnected := by
  let f : C.toSimpleGraph →g G.induce (outsideComponentLabels G S C) :=
    { toFun := fun x => ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
      map_rel' := fun h => h }
  rintro ⟨x, ⟨a, ha, rfl⟩⟩ ⟨y, ⟨b, hb, rfl⟩⟩
  exact (C.reachable_toSimpleGraph ha hb).map f

/-- A neighbour outside an unexplored component belongs to the explored set.
Equivalently, an unexplored component is not adjacent to a different unexplored
component. -/
theorem outsideComponentLabels_attachment {V : Type*} (G : SimpleGraph V)
    (S : Set V) (C : (G.induce Sᶜ).ConnectedComponent) {x y : V}
    (hx : x ∉ outsideComponentLabels G S C)
    (hy : y ∈ outsideComponentLabels G S C) (hxy : G.Adj x y) : x ∈ S := by
  classical
  by_contra hxS
  obtain ⟨b, hb, rfl⟩ := hy
  have hstep : (G.induce Sᶜ).Adj ⟨x, hxS⟩ b := hxy
  exact hx ⟨⟨x, hxS⟩, (C.mem_supp_congr_adj hstep).mpr hb, rfl⟩

/-- If the ambient graph and a nonempty explored region are preconnected, then
the exterior of any single unexplored component is preconnected. -/
theorem outsideComponentLabels_exterior_preconnected {V : Type*}
    (G : SimpleGraph V) (hG : G.Preconnected) (S : Set V)
    (hS : (G.induce S).Preconnected) (hne : S.Nonempty)
    (C : (G.induce Sᶜ).ConnectedComponent) :
    (G.induce (outsideComponentLabels G S C)ᶜ).Preconnected := by
  classical
  let D := outsideComponentLabels G S C
  have disjoint (x : V) (hx : x ∈ S) : x ∉ D := by
    rintro ⟨a, ha, heq⟩
    exact a.property (heq ▸ hx)
  obtain ⟨r, hr⟩ := hne
  let f : G.induce S →g G.induce Dᶜ :=
    { toFun := fun x => ⟨x.val, disjoint x.val x.property⟩
      map_rel' := fun h => h }
  have liftWalk {x : V} (p : G.Walk x r) : ∀ hx : x ∉ D,
      (G.induce Dᶜ).Reachable ⟨x, hx⟩ ⟨r, disjoint r hr⟩ := by
    induction p with
    | nil => exact fun _ => SimpleGraph.Reachable.refl _
    | @cons x y r hxy p ih =>
      intro hx
      by_cases hy : y ∈ D
      · have hxS := outsideComponentLabels_attachment G S C hx hy hxy
        exact (hS ⟨x, hxS⟩ ⟨r, hr⟩).map f
      · exact (show (G.induce Dᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy).reachable.trans
          (ih hr hy)
  intro x y
  exact (liftWalk (hG x.val r).some x.property).trans
    (liftWalk (hG y.val r).some y.property).symm

#check @outsideComponentLabels
#check @outsideComponentLabels_preconnected
#check @outsideComponentLabels_attachment
#check @outsideComponentLabels_exterior_preconnected
#print axioms SquareIce.ExternalComponents.outsideComponentLabels_preconnected
#print axioms SquareIce.ExternalComponents.outsideComponentLabels_attachment
#print axioms SquareIce.ExternalComponents.outsideComponentLabels_exterior_preconnected

end

end SquareIce.ExternalComponents
