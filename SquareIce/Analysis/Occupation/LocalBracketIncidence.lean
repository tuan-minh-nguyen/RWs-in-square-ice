import SquareIce.Analysis.Occupation.LocalExtension

/-! # Weighted incident-edge sums at arbitrary lattice vertices -/

set_option autoImplicit false
set_option maxHeartbeats 800000

open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction
open SquareIce.InfiniteVolume.NativeO3EdgeExtension
open SquareIce.InfiniteVolume.NativeO3VertexExtension
open SquareIce.InfiniteVolume.NativeO3AdjointExtension

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- We sum the weighted extension on both edges parallel to each axis
and incident to the given vertex. -/
def incidentEdgeSum (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → EdgeField U) (a : Ω × GridOffset U) (x : Lattice) : ℝ :=
  ∑ i : Axis, (augmentedLocalEdgeValue G U Φ i a x +
    augmentedLocalEdgeValue G U Φ i a (x - step i))

/-- The weighted extension of a squared cell edge field agrees with
twice its vertex density after summing over incident edges. We retain all
copies on shared boundaries. -/
theorem incidentEdgeSum_sq (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → EdgeField U) (a : Ω × GridOffset U) (x : Lattice) :
    incidentEdgeSum G U (fun g e => Φ g e ^ 2) a x =
      2 * augmentedLocalVertexValue G U (fun g => cellProductDensity U (Φ g) (Φ g)) a x := by
  classical
  let f (v : Vertex U) (e : Edge U) : ℝ :=
    if incidentVertex U a.2 x v then edgeWeight U e *
      Φ (anchoredFaceData G U a.1 (x - localVertexDisplacement U v)) e ^ 2 else 0
  have he (v : Vertex U) :
      2 * (if incidentVertex U a.2 x v then vertexWeight U v *
        cellProductDensity U (Φ (anchoredFaceData G U a.1 (x - localVertexDisplacement U v)))
          (Φ (anchoredFaceData G U a.1 (x - localVertexDisplacement U v))) v else 0) =
      ∑ e : Edge U, ((if leftEndpoint U e = v then f v e else 0) +
        (if rightEndpoint U e = v then f v e else 0)) := by
    by_cases hv : incidentVertex U a.2 x v
    · simp only [hv, if_pos, cellProductDensity, ← mul_assoc,
        mul_inv_cancel₀ (vertexWeight_pos U v).ne', one_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      simp only [cellEdgeAverage, cellVertexIndicator, f, hv, if_pos]
      split_ifs <;> ring
    · simp [f, hv]
  rw [augmentedLocalVertexValue_eq_anchored, Finset.mul_sum]
  simp_rw [he]
  rw [Finset.sum_comm (s := Finset.univ (α := Vertex U))]
  have hs (e : Edge U) :
      (∑ v : Vertex U, ((if leftEndpoint U e = v then f v e else 0) +
        (if rightEndpoint U e = v then f v e else 0))) =
        f (leftEndpoint U e) e + f (rightEndpoint U e) e := by
    rw [Finset.sum_add_distrib]
    congr 1 <;> simp
  simp_rw [hs]
  have hr (e : Edge U) (i : Axis)
      (hd : localVertexDisplacement U (rightEndpoint U e) =
        localVertexDisplacement U (leftEndpoint U e) + step i) :
      f (rightEndpoint U e) e =
        (if incidentVertex U a.2 (x - step i) (leftEndpoint U e) then
          edgeWeight U e * Φ (anchoredFaceData G U a.1
            (x - step i - localVertexDisplacement U (leftEndpoint U e))) e ^ 2 else 0) := by
    have heq : x - localVertexDisplacement U (rightEndpoint U e) =
        x - step i - localVertexDisplacement U (leftEndpoint U e) := by rw [hd]; abel
    simp only [f, incidentVertex_iff_anchor, heq]
  have hH (e : HEdge U) := hr (Sum.inl e) 0
    (by apply Prod.ext <;> simp [localVertexDisplacement, rightEndpoint, leftEndpoint, step])
  have hV (e : VEdge U) := hr (Sum.inr e) 1
    (by apply Prod.ext <;> simp [localVertexDisplacement, rightEndpoint, leftEndpoint, step])
  unfold incidentEdgeSum
  rw [Fin.sum_univ_two, Fintype.sum_sum_type]
  simp only [hH, hV, Finset.sum_add_distrib]
  erw [← anchoredHorizontalValue_eq_augmentedLocalEdgeValue G U (fun g e => Φ g e ^ 2),
    ← anchoredHorizontalValue_eq_augmentedLocalEdgeValue G U (fun g e => Φ g e ^ 2),
    ← anchoredVerticalValue_eq_augmentedLocalEdgeValue G U (fun g e => Φ g e ^ 2),
    ← anchoredVerticalValue_eq_augmentedLocalEdgeValue G U (fun g e => Φ g e ^ 2)]
  rfl

/-- For the two local fields we apply Cauchy–Schwarz with the original
weights, including both copies of each edge shared by neighbours. -/
theorem incidentEdgeSum_difference_sq_le (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (F B : (Face U → ℝ) → EdgeField U) (a : Ω × GridOffset U) (x : Lattice) :
    let A := incidentEdgeSum G U (fun g e => F g e ^ 2) a x
    let C := incidentEdgeSum G U (fun g e => B g e ^ 2) a x
    let H := incidentEdgeSum G U (fun g e => (F g e - B g e) ^ 2) a x
    (A - C) ^ 2 ≤ 2 * H * (A + C) := by
  intro A C H
  let W (i : Vertex U × Edge U) := 2 * vertexIncidenceWeight U a.2 x i.1 *
    (vertexWeight U i.1)⁻¹ * edgeWeight U i.2 * cellEdgeAverage U (cellVertexIndicator U i.1) i.2
  let Y (Φ : (Face U → ℝ) → EdgeField U) (i : Vertex U × Edge U) :=
    Φ (augmentedCellFaceData G U a (x - localVertexDisplacement U i.1)) i.2
  have hw (i : Vertex U × Edge U) : 0 ≤ W i := by
    have hv := vertexIncidenceWeight_nonneg U a.2 x i.1
    have hV := vertexWeight_pos U i.1
    have hE := edgeWeight_pos U i.2
    dsimp only [W, cellEdgeAverage, cellVertexIndicator]
    split_ifs <;> positivity
  have hl (Φ : (Face U → ℝ) → EdgeField U) :
      incidentEdgeSum G U (fun g e => Φ g e ^ 2) a x =
        ∑ i : Vertex U × Edge U, W i * Y Φ i ^ 2 := by
    rw [incidentEdgeSum_sq, Fintype.sum_prod_type]
    unfold augmentedLocalVertexValue
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp only [cellProductDensity, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    dsimp only [W, Y]
    ring
  have hd : H = ∑ i : Vertex U × Edge U, W i * (Y F i - Y B i) ^ 2 :=
    hl (fun g e => F g e - B g e)
  dsimp only [A, C]
  rw [hl F, hl B, hd, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ)
  · intro i _
    have := hw i
    positivity
  · intro i _
    have := hw i
    positivity
  · intro i _
    nlinarith only [sq_nonneg (W i * (Y F i - Y B i) ^ 2)]

end
end SquareIce.FiniteCell.ShortInterval
