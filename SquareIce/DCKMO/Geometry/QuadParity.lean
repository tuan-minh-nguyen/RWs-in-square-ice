import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option warningAsError true

/-!
# Edge parity in a finite family of cells

For weights in `ZMod 2`, summing the weights over the boundaries of the
cells retains precisely the edges with odd incidence. The weight obtained
by adding the values at the two endpoints of each edge telescopes along
every walk. These facts are used for the separating paths in Duminil-Copin,
Karrila, Manolescu and Oulamara, Remark 3.2 (DOI 10.4171/JEMS/1436).
-/

open scoped BigOperators

namespace SquareIce.DCKMOQuadParity

open SimpleGraph

section

variable {X : Type*}

/-- Add the values at the two endpoints of an unoriented edge. -/
def endpointSum (f : X → ZMod 2) : Sym2 X → ZMod 2 :=
  Sym2.lift ⟨fun x y => f x + f y, fun x y => add_comm (f x) (f y)⟩

@[simp] theorem endpointSum_mk (f : X → ZMod 2) (x y : X) :
    endpointSum f s(x, y) = f x + f y := rfl

theorem add_self_eq_zero (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul]

/-- Interior vertices cancel when the endpoint weights are summed along a walk. -/
theorem sum_endpointSum_walk {G : SimpleGraph X} {a b : X}
    (p : G.Walk a b) (f : X → ZMod 2) :
    (p.edges.map (endpointSum f)).sum = f a + f b := by
  induction p with
  | nil => simp [add_self_eq_zero]
  | @cons u v w huv p ih =>
    rw [Walk.edges_cons, List.map_cons, List.sum_cons, endpointSum_mk, ih]
    rw [add_assoc (f u), ← add_assoc (f v), add_self_eq_zero, zero_add]

/-- The sum of a weight along a walk depends only on its values on the walk's edges. -/
theorem sum_map_edges_congr {G : SimpleGraph X} {a b : X} (p : G.Walk a b)
    {f g : Sym2 X → ZMod 2} (heq : ∀ e ∈ p.edges, f e = g e) :
    (p.edges.map f).sum = (p.edges.map g).sum :=
  congrArg List.sum (List.map_congr_left heq)

/-- A trail counts each edge exactly once. -/
theorem sum_edges_toFinset [DecidableEq X] {G : SimpleGraph X} {a b : X}
    (p : G.Walk a b) (hp : p.IsTrail) (f : Sym2 X → ZMod 2) :
    (∑ e ∈ p.edges.toFinset, f e) = (p.edges.map f).sum := by
  exact List.sum_toFinset f hp.edges_nodup

end

section

variable {ι E : Type*} [DecidableEq E]

/-- Edges incident to an odd number of the chosen cells. -/
def oddIncidenceEdges (cells : Finset ι) (edges : ι → Finset E) [DecidableEq ι] :
    Finset E :=
  (cells.biUnion edges).filter fun e => (cells.filter fun i => e ∈ edges i).card % 2 = 1

/-- With coefficients in `ZMod 2`, even edge incidences cancel. -/
theorem sum_cells_eq_sum_oddIncidenceEdges [DecidableEq ι] (cells : Finset ι)
    (edges : ι → Finset E) (w : E → ZMod 2) :
    (∑ i ∈ cells, ∑ e ∈ edges i, w e) = ∑ e ∈ oddIncidenceEdges cells edges, w e := by
  let allEdges := cells.biUnion edges
  calc
    (∑ i ∈ cells, ∑ e ∈ edges i, w e) =
        ∑ i ∈ cells, ∑ e ∈ allEdges, if e ∈ edges i then w e else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter]
      have he : allEdges.filter (· ∈ edges i) = edges i := by
        ext e
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun h => Finset.mem_biUnion.mpr ⟨i, hi, h⟩
      rw [he]
    _ = ∑ e ∈ allEdges, ∑ i ∈ cells, if e ∈ edges i then w e else 0 :=
      Finset.sum_comm
    _ = ∑ e ∈ oddIncidenceEdges cells edges, w e := by
      unfold oddIncidenceEdges
      change _ = ∑ e ∈ allEdges.filter _, w e
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter, Finset.sum_const]
      let n := (cells.filter fun i => e ∈ edges i).card
      change n • w e = if n % 2 = 1 then w e else 0
      rw [nsmul_eq_mul, ZMod.natCast_mod n 2 |>.symm]
      have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hm with hm | hm <;> simp [hm]

end

end SquareIce.DCKMOQuadParity

