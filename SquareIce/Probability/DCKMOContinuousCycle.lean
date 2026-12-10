import SquareIce.Probability.DCKMOCycleWinding
import SquareIce.Probability.DKKLMSquareRegion
import PicksTheorem.Jordan

/-!
# From lattice winding to a bounded complementary component

The real trace uses the actual face centres. Translating by half a
unit in both directions identifies it with the walk polygon. A
primal vertex of odd ray parity has nonzero winding and belongs to
a bounded component of the complement of the real trace.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinkaPlanarFKG SquareIce.DCKMOQuadParity

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

private def latticeFaceInclusion : latticeGraph →g planarGraph (Set.univ : Set Lattice) :=
  ⟨fun x => ⟨x, Set.mem_univ _⟩, fun h => h⟩

/-- View an ambient lattice walk as a walk on the planar graph of all
faces. This retains the original face indices. -/
def latticeWalkOnFaces {u v : Lattice} (p : latticeGraph.Walk u v) :
    (planarGraph (Set.univ : Set Lattice)).Walk ⟨u, Set.mem_univ _⟩ ⟨v, Set.mem_univ _⟩ :=
  p.map latticeFaceInclusion

@[simp] theorem latticeWalkOnFaces_getVert {u v : Lattice} (p : latticeGraph.Walk u v) (i : ℕ) :
    ((latticeWalkOnFaces p).getVert i).1 = p.getVert i :=
  congrArg Subtype.val (Walk.getVert_map latticeFaceInclusion p i)

@[simp] theorem latticeWalkOnFaces_length {u v : Lattice} (p : latticeGraph.Walk u v) :
    (latticeWalkOnFaces p).length = p.length := Walk.length_map latticeFaceInclusion p

theorem latticeWalkOnFaces_isCycle {u : Lattice} {p : latticeGraph.Walk u u} (hp : p.IsCycle) :
    (latticeWalkOnFaces p).IsCycle := by
  change (p.map latticeFaceInclusion).IsCycle
  exact hp.map (fun _ _ h => congrArg Subtype.val h)

theorem mem_support_of_latticeWalkOnFaces {u v : Lattice} (p : latticeGraph.Walk u v)
    {x : (Set.univ : Set Lattice)} (hx : x ∈ (latticeWalkOnFaces p).support) : x.1 ∈ p.support := by
  have hm : x ∈ p.support.map latticeFaceInclusion := (Walk.support_map latticeFaceInclusion p) ▸ hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
  exact hy

/-- The walk polygon has integer face vertices. Its boundary is the
trace of the actual face centres translated by half a unit. -/
theorem latticeWalkPolygon_boundary_eq_trace {u : Lattice} (p : latticeGraph.Walk u u)
    (hp : 0 < p.length) : (latticeWalkPolygon p hp).boundary =
      (fun z : ℝ × ℝ => z - (1 / 2, 1 / 2)) '' diagonalWalkTrace (latticeWalkOnFaces p) := by
  let P := latticeWalkPolygon p hp
  let : NeZero P.n := ⟨hp.ne'⟩
  have hedge (i : ZMod P.n) : P.edgeSeg i = (fun z : ℝ × ℝ => z - (1 / 2, 1 / 2)) ''
      segment ℝ (squareIceFaceCentre (p.getVert i.val)) (squareIceFaceCentre (p.getVert (i.val + 1))) := by
    change segment ℝ (Pick.toReal (p.getVert i.val)) (Pick.toReal (P.vert (i + 1))) = _
    rw [latticeWalkPolygon_vert_succ, segment_eq_image', segment_eq_image' ℝ (squareIceFaceCentre _), Set.image_image]
    congr 1
    funext t
    change Pick.toReal (p.getVert i.val) + t • (Pick.toReal (p.getVert (i.val + 1)) - Pick.toReal (p.getVert i.val)) =
      squareIceFaceCentre (p.getVert i.val) +
        t • (squareIceFaceCentre (p.getVert (i.val + 1)) - squareIceFaceCentre (p.getVert i.val)) - (1 / 2, 1 / 2)
    apply Prod.ext <;> simp [Pick.toReal, squareIceFaceCentre, smul_eq_mul] <;> ring
  change P.boundary = _
  rw [Pick.LatticePolygon.boundary, diagonalWalkTrace, Set.image_iUnion]
  ext q
  simp only [Set.mem_iUnion, latticeWalkOnFaces_getVert]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨⟨i.val, by
      rw [latticeWalkOnFaces_length]
      exact ZMod.val_lt i⟩, hedge i ▸ hi⟩
  · rintro ⟨i, hi⟩
    let j : ZMod P.n := (i.val : ℕ)
    have hj : j.val = i.val := (ZMod.val_natCast ..).trans (Nat.mod_eq_of_lt (by
      rw [show P.n = p.length from rfl, ← latticeWalkOnFaces_length]
      exact i.isLt))
    refine ⟨j, ?_⟩
    rw [hedge, hj]
    exact hi

private theorem integer_ne_half_integer (a b : ℤ) : (a : ℝ) + 1 / 2 ≠ (b : ℝ) := by
  intro h
  have ha : a < b := by exact_mod_cast (show (a : ℝ) < (b : ℝ) by linarith)
  have hb : b < a + 1 := by exact_mod_cast (show (b : ℝ) < (a : ℝ) + 1 by linarith)
  omega

/-- A primal vertex cannot lie on an edge of an ordinary face walk. -/
theorem primalPoint_not_mem_latticeFaceTrace {u v : Lattice} (p : latticeGraph.Walk u v) (x : Lattice) :
    Pick.toReal x ∉ diagonalWalkTrace (latticeWalkOnFaces p) := by
  intro hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  let a := p.getVert i.val
  let b := p.getVert (i.val + 1)
  have hadj : ColoringAdjacent a b := p.adj_getVert_succ (by simpa only [latticeWalkOnFaces_length] using i.isLt)
  have haxis : a.1 = b.1 ∨ a.2 = b.2 := by
    simp only [ColoringAdjacent, east, north, Prod.ext_iff] at hadj
    omega
  change Pick.toReal x ∈ segment ℝ (squareIceFaceCentre ((latticeWalkOnFaces p).getVert i).1)
    (squareIceFaceCentre ((latticeWalkOnFaces p).getVert (i + 1)).1) at hi
  rw [latticeWalkOnFaces_getVert, latticeWalkOnFaces_getVert, segment_eq_image'] at hi
  obtain ⟨t, _, he⟩ := hi
  rcases haxis with h₁ | h₂
  · have hh := congrArg Prod.fst he
    change (a.1 : ℝ) + 1 / 2 + t * (((b.1 : ℝ) + 1 / 2) - ((a.1 : ℝ) + 1 / 2)) = (x.1 : ℝ) at hh
    simp only [h₁, sub_self, mul_zero, add_zero] at hh
    exact integer_ne_half_integer _ _ hh
  · have hh := congrArg Prod.snd he
    change (a.2 : ℝ) + 1 / 2 + t * (((b.2 : ℝ) + 1 / 2) - ((a.2 : ℝ) + 1 / 2)) = (x.2 : ℝ) at hh
    simp only [h₂, sub_self, mul_zero, add_zero] at hh
    exact integer_ne_half_integer _ _ hh

/-- Odd lattice ray parity places the primal point in the bounded
complement of the actual face-centre trace. -/
theorem primalPoint_mem_boundedComplement_of_rayParity {u x : Lattice} (p : latticeGraph.Walk u u)
    (hp : 0 < p.length) (hx : x ∈ latticeCycleInterior p) :
    Pick.toReal x ∈ boundedComplement (diagonalWalkTrace (latticeWalkOnFaces p)) := by
  let P := latticeWalkPolygon p hp
  let T := diagonalWalkTrace (latticeWalkOnFaces p)
  let c : ℝ × ℝ := (1 / 2, 1 / 2)
  have hT : P.boundary = (fun z => z - c) '' T := latticeWalkPolygon_boundary_eq_trace p hp
  have hnc : Pick.toReal x ∈ Tᶜ := primalPoint_not_mem_latticeFaceTrace p x
  have hW : P.winding (Pick.toReal x - c) ≠ 0 := latticeWalkPolygon_winding_ne_zero_of_mem_interior p hp hx
  refine ⟨hnc, (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr ?_⟩
  obtain ⟨R, hR⟩ := Pick.winding_zero_on_cobounded P
  let C := connectedComponentIn Tᶜ (Pick.toReal x)
  have hcomp : (fun y => y - c) '' C ⊆ P.boundaryᶜ := by
    rintro _ ⟨y, hy, rfl⟩ hyT
    rw [hT] at hyT
    obtain ⟨z, hz, he⟩ := hyT
    exact connectedComponentIn_subset _ _ hy ((sub_left_injective he) ▸ hz)
  have hpre : IsPreconnected ((fun y : ℝ × ℝ => y - c) '' C) :=
    isPreconnected_connectedComponentIn.image _ (continuous_id.sub continuous_const).continuousOn
  refine ⟨R + ‖c‖, fun y hy => ?_⟩
  have heq := Pick.winding_const_of_isPreconnected P hcomp hpre
    (Set.mem_image_of_mem _ (mem_connectedComponentIn hnc)) (Set.mem_image_of_mem _ hy)
  have hn : ‖y - c‖ ≤ R := le_of_not_gt (fun h => hW (heq.trans (hR _ h)))
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖y‖ = ‖(y - c) + c‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
    _ ≤ R + ‖c‖ := add_le_add_left hn _

/-- A closed square in the face-centre embedding. -/
def centredClosedSquare (c : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (c.1 - r) (c.1 + r) ×ˢ Set.Icc (c.2 - r) (c.2 + r)

private theorem abs_sub_lt_of_faceCentre_mem_interval {a c r : ℤ}
    (h : (a : ℝ) + 1 / 2 ∈ Set.Icc ((c : ℝ) - ((r : ℝ) - 1)) ((c : ℝ) + ((r : ℝ) - 1))) :
    |a - c| < r := by
  have hl := h.1
  have hh := h.2
  rw [abs_lt]
  constructor
  · exact_mod_cast (show -(r : ℝ) < (a : ℝ) - (c : ℝ) by linarith)
  · exact_mod_cast (show (a : ℝ) - (c : ℝ) < (r : ℝ) by linarith)

private theorem unitInterval_not_mem_inner {a c r : ℤ} (hr : 1 ≤ r)
    (ha : r ≤ |a - c|) (hb : r ≤ |a + 1 - c|) {z : ℝ}
    (h : (a : ℝ) + 1 / 2 ≤ z ∧ z ≤ (a : ℝ) + 1 + 1 / 2) :
    z ∉ Set.Icc ((c : ℝ) - ((r : ℝ) - 1)) ((c : ℝ) + ((r : ℝ) - 1)) := by
  rintro ⟨hlo, hhi⟩
  by_cases hnonneg : 0 ≤ a - c
  · rw [abs_of_nonneg hnonneg] at ha
    have ha' : (r : ℝ) ≤ (a : ℝ) - (c : ℝ) := by exact_mod_cast ha
    linarith [h.1]
  · rw [abs_of_neg (lt_of_not_ge hnonneg)] at ha
    have hneg : a + 1 - c < 0 := by
      by_contra! hp
      rw [abs_of_nonneg hp] at hb
      omega
    rw [abs_of_neg hneg] at hb
    have hb' : (r : ℝ) ≤ -((a : ℝ) + 1 - (c : ℝ)) := by exact_mod_cast hb
    linarith [h.2]

private theorem east_faceSegment_avoids_inner (x a : Lattice) {r : ℤ} (hr : 1 ≤ r)
    (ha : r ≤ max |a.1 - x.1| |a.2 - x.2|)
    (hb : r ≤ max |(east a).1 - x.1| |(east a).2 - x.2|) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (squareIceFaceCentre a) (squareIceFaceCentre (east a))) :
    z ∉ centredClosedSquare (Pick.toReal x) ((r : ℝ) - 1) := by
  rintro ⟨hcol, hrow⟩
  rw [segment_eq_image'] at hz
  obtain ⟨t, ht, he⟩ := hz
  have hv := congrArg Prod.snd he
  change (a.2 : ℝ) + 1 / 2 + t * (((a.2 : ℝ) + 1 / 2) - ((a.2 : ℝ) + 1 / 2)) = z.2 at hv
  simp only [sub_self, mul_zero, add_zero] at hv
  have hv' : |a.2 - x.2| < r := abs_sub_lt_of_faceCentre_mem_interval (hv.symm ▸ hrow)
  have ha' : r ≤ |a.1 - x.1| := le_of_not_gt fun h => not_lt_of_ge ha (max_lt h hv')
  have hb' : r ≤ |a.1 + 1 - x.1| := le_of_not_gt fun h => not_lt_of_ge hb (max_lt h hv')
  have hz₁ := congrArg Prod.fst he
  change (a.1 : ℝ) + 1 / 2 + t * ((((a.1 + 1 : ℤ) : ℝ) + 1 / 2) - ((a.1 : ℝ) + 1 / 2)) = z.1 at hz₁
  push_cast at hz₁
  exact (unitInterval_not_mem_inner hr ha' hb' ⟨by linarith [ht.1], by linarith [ht.2]⟩) hcol

private theorem north_faceSegment_avoids_inner (x a : Lattice) {r : ℤ} (hr : 1 ≤ r)
    (ha : r ≤ max |a.1 - x.1| |a.2 - x.2|)
    (hb : r ≤ max |(north a).1 - x.1| |(north a).2 - x.2|) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (squareIceFaceCentre a) (squareIceFaceCentre (north a))) :
    z ∉ centredClosedSquare (Pick.toReal x) ((r : ℝ) - 1) := by
  have ha' : r ≤ max |a.swap.1 - x.swap.1| |a.swap.2 - x.swap.2| := by
    simpa only [Prod.fst_swap, Prod.snd_swap, max_comm] using ha
  have hb' : r ≤ max |(east a.swap).1 - x.swap.1| |(east a.swap).2 - x.swap.2| := by
    simpa only [Prod.fst_swap, Prod.snd_swap, east, north, max_comm] using hb
  have hz' : z.swap ∈ segment ℝ (squareIceFaceCentre a.swap) (squareIceFaceCentre (east a.swap)) := by
    rw [segment_eq_image'] at hz ⊢
    obtain ⟨t, ht, rfl⟩ := hz
    exact ⟨t, ht, rfl⟩
  intro hi
  exact (east_faceSegment_avoids_inner x.swap a.swap hr ha' hb' hz') ⟨hi.2, hi.1⟩

private theorem faceSegment_avoids_inner (x a b : Lattice) {r : ℤ} (hr : 1 ≤ r)
    (hab : ColoringAdjacent a b) (ha : r ≤ max |a.1 - x.1| |a.2 - x.2|)
    (hb : r ≤ max |b.1 - x.1| |b.2 - x.2|) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (squareIceFaceCentre a) (squareIceFaceCentre b)) :
    z ∉ centredClosedSquare (Pick.toReal x) ((r : ℝ) - 1) := by
  rcases hab with rfl | h | rfl | h
  · exact east_faceSegment_avoids_inner x a hr ha hb hz
  · rw [segment_symm, ← h] at hz
    exact east_faceSegment_avoids_inner x b hr hb (h.symm ▸ ha) hz
  · exact north_faceSegment_avoids_inner x a hr ha hb hz
  · rw [segment_symm, ← h] at hz
    exact north_faceSegment_avoids_inner x b hr hb (h.symm ▸ ha) hz

/-- A lattice cycle outside the inner box and with odd ray parity at
its centre surrounds the smaller closed square in the real embedding. -/
theorem centredClosedSquare_subset_boundedComplement {u x : Lattice} (p : latticeGraph.Walk u u)
    (hp : 0 < p.length) (hx : x ∈ latticeCycleInterior p) {r : ℤ} (hr : 1 ≤ r)
    (hbox : ∀ v ∈ p.support, r ≤ max |v.1 - x.1| |v.2 - x.2|) :
    centredClosedSquare (Pick.toReal x) ((r : ℝ) - 1) ⊆ boundedComplement (diagonalWalkTrace (latticeWalkOnFaces p)) := by
  let T := diagonalWalkTrace (latticeWalkOnFaces p)
  let S := centredClosedSquare (Pick.toReal x) ((r : ℝ) - 1)
  have hS : S ⊆ Tᶜ := by
    intro z hz hT
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hT
    have hi' : i.val < p.length := by simpa only [latticeWalkOnFaces_length] using i.isLt
    have h := faceSegment_avoids_inner x (p.getVert i.val) (p.getVert (i.val + 1)) (z := z) hr
      (p.adj_getVert_succ hi') (hbox _ (p.getVert_mem_support _)) (hbox _ (p.getVert_mem_support _))
    exact (h (by simpa only [latticeWalkOnFaces_getVert] using hi)) hz
  have hcentre : Pick.toReal x ∈ S := by
    have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hb := primalPoint_mem_boundedComplement_of_rayParity p hp hx
  have hpre : IsPreconnected S := ((convex_Icc _ _).prod (convex_Icc _ _)).isPreconnected
  intro z hz
  have hcomponent := hpre.subset_connectedComponentIn hcentre hS hz
  exact ⟨hS hz, (connectedComponentIn_eq hcomponent) ▸ hb.2⟩

/-- An ordinary circuit in the real annulus around `c` encloses the
inner closed square in a bounded component of its complement. -/
def centredAnnulusCircuit (c : ℝ × ℝ) (r R : ℝ) {u : (Set.univ : Set Lattice)}
    (p : (planarGraph (Set.univ : Set Lattice)).Walk u u) : Prop :=
  p.IsCycle ∧
    (∀ v ∈ p.support, squareIceFaceCentre v.1 ∈ centredClosedSquare c R \ centredClosedSquare c r) ∧
    centredClosedSquare c r ⊆ boundedComplement (diagonalWalkTrace p)

/-- The bounds in the lattice face indices give the real annulus
bounds and enclosure with one unit of margin on each side. -/
theorem centredAnnulusCircuit_of_rayParity {u x : Lattice} (p : latticeGraph.Walk u u)
    (hp : p.IsCycle) (hx : x ∈ latticeCycleInterior p) {r R : ℤ} (hr : 1 ≤ r)
    (hbox : ∀ v ∈ p.support, r ≤ max |v.1 - x.1| |v.2 - x.2| ∧
      max |v.1 - x.1| |v.2 - x.2| ≤ R) :
    centredAnnulusCircuit (Pick.toReal x) ((r : ℝ) - 1) ((R : ℝ) + 1) (latticeWalkOnFaces p) := by
  refine ⟨latticeWalkOnFaces_isCycle hp, fun v hv => ?_,
    centredClosedSquare_subset_boundedComplement p (by have := hp.three_le_length; omega)
      hx hr (fun y hy => (hbox y hy).1)⟩
  obtain ⟨hl, hu⟩ := hbox v.1 (mem_support_of_latticeWalkOnFaces p hv)
  refine ⟨?_, ?_⟩
  · have hx₁ := abs_le.mp ((le_max_left _ _).trans hu)
    have hx₂ := abs_le.mp ((le_max_right _ _).trans hu)
    have h₁ : -(R : ℝ) ≤ (v.1.1 : ℝ) - (x.1 : ℝ) := by exact_mod_cast hx₁.1
    have h₂ : (v.1.1 : ℝ) - (x.1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hx₁.2
    have h₃ : -(R : ℝ) ≤ (v.1.2 : ℝ) - (x.2 : ℝ) := by exact_mod_cast hx₂.1
    have h₄ : (v.1.2 : ℝ) - (x.2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hx₂.2
    exact ⟨⟨by change (x.1 : ℝ) - ((R : ℝ) + 1) ≤ (v.1.1 : ℝ) + 1 / 2; linarith,
      by change (v.1.1 : ℝ) + 1 / 2 ≤ (x.1 : ℝ) + ((R : ℝ) + 1); linarith⟩,
      ⟨by change (x.2 : ℝ) - ((R : ℝ) + 1) ≤ (v.1.2 : ℝ) + 1 / 2; linarith,
      by change (v.1.2 : ℝ) + 1 / 2 ≤ (x.2 : ℝ) + ((R : ℝ) + 1); linarith⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact not_lt_of_ge hl (max_lt (abs_sub_lt_of_faceCentre_mem_interval h₁)
      (abs_sub_lt_of_faceCentre_mem_interval h₂))

end SquareIce.RaySpinka.DCKMOBoundaryPushing
