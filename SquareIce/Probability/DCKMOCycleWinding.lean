import SquareIce.Probability.DCKMOCycleInterior
import PicksTheorem.Winding

/-!
# Winding and lattice ray parity

For a primal vertex, the face-centre walk has no vertex on the
horizontal line through that primal vertex. The winding number of the
associated polygon counts the intersections on the right with signs.
Modulo two this is the same as the leftward count used to construct
the primal interior.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open SimpleGraph SquareIce Environment InfiniteVolume SquareIce.RaySpinkaGeneralHeight

namespace SquareIce.DCKMOQuadParity

noncomputable section

/-- Express a primal vertex in the embedding whose face centres are
integer points. -/
def primalInFaceEmbedding (p : Lattice) : ℝ × ℝ :=
  ((p.1 : ℝ) - 1 / 2, (p.2 : ℝ) - 1 / 2)

private theorem cast_lt_half_shift {a b : ℤ} : (a : ℝ) < (b : ℝ) - 1 / 2 ↔ a < b := by
  constructor
  · intro h
    exact_mod_cast (show (a : ℝ) < (b : ℝ) by linarith)
  · intro h
    have h' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show a + 1 ≤ b by omega)
    linarith

private theorem half_shift_lt_cast {a b : ℤ} : (a : ℝ) - 1 / 2 < (b : ℝ) ↔ a ≤ b := by
  constructor
  · intro h
    have h' : (a : ℝ) < (b : ℝ) + 1 := by linarith
    have hk : a < b + 1 := by exact_mod_cast h'
    omega
  · intro h
    have h' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    linarith

private def belowRay (x a : Lattice) : ZMod 2 := if a.2 < x.2 then 1 else 0

private theorem edgeWind_add_verticalRayWeight (x a b : Lattice) (hab : latticeGraph.Adj a b) :
    (Pick.LatticePolygon.edgeWind (Pick.toReal a) (Pick.toReal b) (primalInFaceEmbedding x) : ZMod 2) +
      verticalRayWeight x s(a, b) = belowRay x a + belowRay x b := by
  classical
  by_cases hrow : a.2 = b.2
  · have h := Pick.edgeWind_eq_zero_of_eq_height (Pick.toReal a) (Pick.toReal b)
      (primalInFaceEmbedding x) (by simpa only [Pick.toReal_snd] using congrArg (fun z : ℤ => (z : ℝ)) hrow)
    rw [h, Int.cast_zero, zero_add]
    simp only [verticalRayWeight, Sym2.lift_mk, belowRay, hrow]
    split_ifs <;> first | rfl | exact (add_self_eq_zero _).symm | omega
  have hcol : a.1 = b.1 := by
    change ColoringAdjacent a b at hab
    simp only [ColoringAdjacent, east, north, Prod.ext_iff] at hab
    omega
  by_cases hl : a.1 < x.1
  · have hz := Pick.edgeWind_eq_zero_of_right (Pick.toReal a) (Pick.toReal b) (primalInFaceEmbedding x)
      (cast_lt_half_shift.mpr hl) (cast_lt_half_shift.mpr (hcol ▸ hl))
    rw [hz, Int.cast_zero, zero_add]
    have hmem : s(a, b) ∈ latticeGraph.edgeSet := hab
    exact verticalRayWeight_right_of_edge x s(a, b) hmem (fun u hu => by
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact hl
      · exact hcol ▸ hl)
  · have hw := Pick.edgeWind_far_left (Pick.toReal a) (Pick.toReal b) (primalInFaceEmbedding x)
      (half_shift_lt_cast.mpr (le_of_not_gt hl)) (half_shift_lt_cast.mpr (hcol ▸ le_of_not_gt hl))
    rw [hw]
    simp only [primalInFaceEmbedding, Pick.toReal_snd, half_shift_lt_cast, verticalRayWeight,
      Sym2.lift_mk, hl, false_and, and_false, if_false, add_zero, belowRay]
    by_cases h₁ : a.2 < x.2 <;> by_cases h₂ : b.2 < x.2 <;>
      simp only [h₁, h₂, if_true, if_false, show (x.2 ≤ a.2 ↔ ¬ a.2 < x.2) by omega,
        show (x.2 ≤ b.2 ↔ ¬ b.2 < x.2) by omega, not_true_eq_false, not_false_eq_true] <;>
      decide

/-- The sum of the signed winding contributions of the directed edges
of a lattice walk. -/
def latticeWalkWinding {a b : Lattice} (p : latticeGraph.Walk a b) (q : ℝ × ℝ) : ℤ :=
  (p.darts.map fun d => Pick.LatticePolygon.edgeWind (Pick.toReal d.fst) (Pick.toReal d.snd) q).sum

private theorem latticeWalkWinding_add_rayParity {a b : Lattice} (p : latticeGraph.Walk a b)
    (x : Lattice) : (latticeWalkWinding p (primalInFaceEmbedding x) : ZMod 2) + latticeWalkRayParity p x =
      belowRay x a + belowRay x b := by
  induction p with
  | nil => simp [latticeWalkWinding, latticeWalkRayParity, add_self_eq_zero]
  | @cons a b c hab p hp =>
    change (((Pick.LatticePolygon.edgeWind (Pick.toReal a) (Pick.toReal b) (primalInFaceEmbedding x) +
      latticeWalkWinding p (primalInFaceEmbedding x) : ℤ) : ZMod 2) +
        (verticalRayWeight x s(a, b) + latticeWalkRayParity p x)) = _
    rw [Int.cast_add, add_add_add_comm, edgeWind_add_verticalRayWeight x a b hab, hp,
      add_assoc, ← add_assoc (belowRay x b), add_self_eq_zero, zero_add]

/-- The signed contributions around a closed walk have the same parity
as the leftward ray count at a primal vertex. -/
theorem latticeWalkWinding_mod_two {u : Lattice} (p : latticeGraph.Walk u u) (x : Lattice) :
    (latticeWalkWinding p (primalInFaceEmbedding x) : ZMod 2) = latticeCycleInteriorParity p x := by
  have h := latticeWalkWinding_add_rayParity p x
  rw [add_self_eq_zero] at h
  exact (eq_neg_of_add_eq_zero_left h).trans (ZMod.neg_eq_self_mod_two _)

/-- The walk polygon takes one vertex for each directed edge, without
repeating the initial vertex at the end. -/
def latticeWalkPolygon {u : Lattice} (p : latticeGraph.Walk u u) (hp : 0 < p.length) : Pick.LatticePolygon :=
  ⟨p.length, hp, fun i => p.getVert i.val⟩

theorem latticeWalkPolygon_vert_succ {u : Lattice} (p : latticeGraph.Walk u u) (hp : 0 < p.length)
    (i : ZMod (latticeWalkPolygon p hp).n) :
    (latticeWalkPolygon p hp).vert (i + 1) = p.getVert (i.val + 1) := by
  let : NeZero p.length := ⟨hp.ne'⟩
  change ZMod p.length at i
  change p.getVert (i + 1).val = p.getVert (i.val + 1)
  have hval : (i + 1).val = (i.val + 1) % p.length := by
    have he : i + 1 = ((i.val + 1 : ℕ) : ZMod p.length) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [he, ZMod.val_natCast]
  have hi : i.val < p.length := ZMod.val_lt i
  rw [hval]
  rcases lt_or_eq_of_le (show i.val + 1 ≤ p.length by omega) with h | h
  · rw [Nat.mod_eq_of_lt h]
  · simp [h]

/-- The winding number of the walk polygon equals the sum over the
walk's directed edges. -/
theorem latticeWalkPolygon_winding {u : Lattice} (p : latticeGraph.Walk u u)
    (hp : 0 < p.length) (q : ℝ × ℝ) : (latticeWalkPolygon p hp).winding q = latticeWalkWinding p q := by
  classical
  let P := latticeWalkPolygon p hp
  let : NeZero p.length := ⟨hp.ne'⟩
  let e : Fin p.darts.length ≃ ZMod P.n :=
    ⟨fun i => (i.val : ZMod p.length), fun j => ⟨j.val, by
      rw [Walk.length_darts]
      exact ZMod.val_lt j⟩,
      fun i => Fin.ext (by
        change ((i.val : ℕ) : ZMod p.length).val = i.val
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa only [Walk.length_darts] using i.isLt)]),
      ZMod.natCast_zmod_val⟩
  let f (d : latticeGraph.Dart) := Pick.LatticePolygon.edgeWind (Pick.toReal d.fst) (Pick.toReal d.snd) q
  have he (i : Fin p.darts.length) : (e i).val = i.val := by
    change ((i.val : ℕ) : ZMod p.length).val = i.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa only [Walk.length_darts] using i.isLt)]
  let fP (i : ZMod P.n) := Pick.LatticePolygon.edgeWind (Pick.toReal (P.vert i)) (Pick.toReal (P.vert (i + 1))) q
  have hF (i : Fin p.darts.length) : fP (e i) = f p.darts[i.val] := by
    change Pick.LatticePolygon.edgeWind (Pick.toReal (P.vert (e i))) (Pick.toReal (P.vert (e i + 1))) q = _
    rw [latticeWalkPolygon_vert_succ]
    change Pick.LatticePolygon.edgeWind (Pick.toReal (p.getVert (e i).val))
      (Pick.toReal (p.getVert ((e i).val + 1))) q = _
    rw [he, Walk.darts_getElem_eq_getVert]
  have hl : List.ofFn (fun i : Fin p.darts.length => f p.darts[i.val]) = p.darts.map f := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  change (∑ i, fP i) = (p.darts.map f).sum
  rw [← Equiv.sum_comp e fP, ← hl, List.sum_ofFn]
  exact Finset.sum_congr rfl (fun i _ => hF i)

/-- Odd ray parity at a primal vertex gives nonzero winding in the
integer face embedding. -/
theorem latticeWalkPolygon_winding_ne_zero_of_mem_interior {u x : Lattice} (p : latticeGraph.Walk u u)
    (hp : 0 < p.length) (hx : x ∈ latticeCycleInterior p) :
    (latticeWalkPolygon p hp).winding (primalInFaceEmbedding x) ≠ 0 := by
  rw [latticeWalkPolygon_winding]
  intro h
  have hpar := latticeWalkWinding_mod_two p x
  rw [h, Int.cast_zero, hx] at hpar
  exact zero_ne_one hpar

end

end SquareIce.DCKMOQuadParity
