import SquareIce.Analysis.CellJoinedPhysicalSource

set_option warningAsError true

/-!
# Local skew current on an actual rectangular cell

The three nonzero contributions on each plaquette are those in the proof of
Proposition qlocal, equation qcomm, in paper/main.tex. Boundary edge weights
are retained. The local commutator is tested against arbitrary vertex
functions, including functions nonzero on the boundary.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators InnerProductSpace
open SquareIce

noncomputable section

/-- The average of a vertex function at the two endpoints of a positive edge. -/
def cellEdgeAverage (U : Rect) (v : Vertex U → ℝ) (e : Edge U) : ℝ :=
  (v (leftEndpoint U e) + v (rightEndpoint U e)) / 2

/-- Multiplication of an edge field by the edge average of a vertex function. -/
def cellAverageMul (U : Rect) (v : Vertex U → ℝ) (F : EdgeField U) :
    EdgeField U := fun e => cellEdgeAverage U v e * F e

theorem gradient_product_eq_cellAverageMul (U : Rect) (v w : Vertex U → ℝ) :
    gradient U (fun x => v x * w x) =
      cellAverageMul U v (gradient U w) + cellAverageMul U w (gradient U v) := by
  funext e
  simp only [gradient_eq_endpoints, edgeField_add_apply,
    cellAverageMul, cellEdgeAverage]
  ring

private def curBottom (U : Rect) (z : Face U) : Edge U :=
  Sum.inl (z.1,z.2.castSucc)

private def curTop (U : Rect) (z : Face U) : Edge U :=
  Sum.inl (z.1,z.2.succ)

private def curLeft (U : Rect) (z : Face U) : Edge U :=
  Sum.inr (z.1.castSucc,z.2)

private def curRight (U : Rect) (z : Face U) : Edge U :=
  Sum.inr (z.1.succ,z.2)

private def curA0 (U : Rect) (A : EdgeField U) (z : Face U) : ℝ :=
  A (curTop U z) * A (curRight U z) -
    A (curBottom U z) * A (curLeft U z)

private def curA1 (U : Rect) (A : EdgeField U) (z : Face U) : ℝ :=
  A (curTop U z) * A (curLeft U z) -
    A (curBottom U z) * A (curRight U z)

/-- The contribution multiplied by the weight of the receiving edge.
The top edge receives zero, as in the manuscript. -/
def weightedPlaquetteCurrent (U : Rect) (g : Face U → ℝ)
    (A : EdgeField U) (z : Face U) (e : Edge U) : ℝ :=
  (if e = curBottom U z then g z * (curA0 U A z - curA1 U A z) / 4 else 0) -
  (if e = curLeft U z then g z * curA0 U A z / 4 else 0) -
  (if e = curRight U z then g z * curA1 U A z / 4 else 0)

/-- The manuscript's W_g(A), after summing every incident contribution and
dividing by the exact receiving edge weight. -/
def cellSkewCurrent (U : Rect) (g : Face U → ℝ) (A : EdgeField U) :
    EdgeField U := fun e =>
  (edgeWeight U e)⁻¹ * ∑ z : Face U, weightedPlaquetteCurrent U g A z e

private lemma current_edge_selector (U : Rect) (v : Edge U → ℝ)
    (a : Edge U) (c : ℝ) :
    (∑ e : Edge U, v e * (if e = a then c else 0)) = v a * c := by
  classical
  rw [Finset.sum_eq_single a]
  · simp
  · intro e _ he
    simp [he]
  · simp

private lemma weightedPlaquetteCurrent_pairing (U : Rect)
    (g : Face U → ℝ) (A : EdgeField U) (η : Vertex U → ℝ) (z : Face U) :
    (∑ e : Edge U, gradient U η e * weightedPlaquetteCurrent U g A z e) =
      -2 * (g z * (faceA U (cellAverageMul U η A) z * faceB U A z -
        faceB U (cellAverageMul U η A) z * faceA U A z)) := by
  classical
  unfold weightedPlaquetteCurrent
  simp_rw [mul_sub, Finset.sum_sub_distrib, current_edge_selector]
  simp only [curA0, curA1, curBottom, curTop, curLeft, curRight,
    gradient_h, gradient_v, faceA, faceB, cellAverageMul, cellEdgeAverage,
    leftEndpoint, rightEndpoint]
  ring

/-- Exact commutator identity qcomm on every finite rectangular cell. -/
theorem cellSkewCurrent_commutator (U : Rect) (g : Face U → ℝ)
    (A : EdgeField U) (η : Vertex U → ℝ) :
    inner ℝ (cellAverageMul U η A) (streamOperator U g A) =
      inner ℝ (gradient U η) (cellSkewCurrent U g A) := by
  rw [streamOperator_inner, inner_eq_edgeInner]
  unfold streamForm edgeInner
  have hterm (e : Edge U) :
      edgeWeight U e * gradient U η e * cellSkewCurrent U g A e =
        ∑ z : Face U, gradient U η e * weightedPlaquetteCurrent U g A z e := by
    unfold cellSkewCurrent
    calc
      _ = gradient U η e * ∑ z : Face U, weightedPlaquetteCurrent U g A z e := by
        field_simp [(edgeWeight_pos U e).ne'] <;> ring
      _ = _ := Finset.mul_sum _ _ _
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [weightedPlaquetteCurrent_pairing]
  rw [← Finset.mul_sum]
  ring

/-- The skew current vanishes for a constant two-vector on the cell,
including boundary contributions. -/
theorem cellSkewCurrent_constant (U : Rect) (g : Face U → ℝ)
    (p : Fin 2 → ℝ) :
    cellSkewCurrent U g (constantField U p) = 0 := by
  funext e
  have h0 (z : Face U) : curA0 U (constantField U p) z = 0 := by
    simp [curA0, curTop, curRight, curBottom, curLeft]
  have h1 (z : Face U) : curA1 U (constantField U p) z = 0 := by
    simp [curA1, curTop, curRight, curBottom, curLeft]
  unfold cellSkewCurrent
  simp [weightedPlaquetteCurrent, h0, h1, edgeField_zero_apply]

theorem cellAverageMul_add (U : Rect) (η : Vertex U → ℝ)
    (A B : EdgeField U) :
    cellAverageMul U η (A + B) =
      cellAverageMul U η A + cellAverageMul U η B := by
  funext e
  simp [cellAverageMul, mul_add]

/-- Polarization of qcomm, with the same current as in the quadratic identity. -/
theorem cellSkewCurrent_polarization (U : Rect) (g : Face U → ℝ)
    (A B : EdgeField U) (η : Vertex U → ℝ) :
    inner ℝ (cellAverageMul U η A) (streamOperator U g B) +
      inner ℝ (cellAverageMul U η B) (streamOperator U g A) =
    inner ℝ (gradient U η)
      (cellSkewCurrent U g (A + B) - cellSkewCurrent U g A -
        cellSkewCurrent U g B) := by
  have h := cellSkewCurrent_commutator U g (A + B) η
  have ha := cellSkewCurrent_commutator U g A η
  have hb := cellSkewCurrent_commutator U g B η
  rw [cellAverageMul_add, map_add] at h
  simp only [inner_add_left, inner_add_right, inner_sub_right]
  simp only [inner_add_left, inner_add_right] at h
  linarith only [h, ha, hb]

end

end SquareIce.CellGrid.Rect
