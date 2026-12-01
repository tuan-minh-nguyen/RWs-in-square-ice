import SquareIce.Analysis.O3ActualCellPoincare
import SquareIce.Analysis.CellLocalCurrent

/-!
# Oscillation of the actual product-rule cutoff field

The original side and corner weights control squared endpoint
averages. The centered edge field is the best approximation by a
constant two-vector on each individual cell. The estimate below is
therefore obtained without any global piecewise constant projection.
-/

namespace SquareIce.CellGrid.Rect
open SquareIce.FiniteCell.Grid
open scoped BigOperators InnerProductSpace
noncomputable section

/-- Weighted endpoint averaging, with the factor two accounting
for the two positive-bond directions. -/
theorem cellAverageMul_norm_sq_le_vertex (U : Rect)
    (v : Vertex U → ℝ) (A : EdgeField U) {L : ℝ} (hL : 0≤L)
    (hA : ∀ e, |A e|≤L) :
    ‖cellAverageMul U v A‖^2 ≤ 2*L^2*vertexInner U v v := by
  have hp (e : Edge U) :
      (cellEdgeAverage U v e)^2≤cellEdgeAverage U (fun x => (v x)^2) e := by
    unfold cellEdgeAverage
    nlinarith only [sq_nonneg (v (leftEndpoint U e)-v (rightEndpoint U e))]
  have hq (e : Edge U) :
      edgeWeight U e*cellAverageMul U v A e*cellAverageMul U v A e ≤
        L^2*(edgeWeight U e*cellEdgeAverage U (fun x => (v x)^2) e) := by
    have hAsq : (A e)^2≤L^2 := by
      rw [← sq_abs (A e)]
      exact (sq_le_sq₀ (abs_nonneg _) hL).mpr (hA e)
    have he := mul_le_mul_of_nonneg_right hAsq
      (mul_nonneg (edgeWeight_pos U e).le (sq_nonneg (cellEdgeAverage U v e)))
    have hf := mul_le_mul_of_nonneg_left (hp e)
      (mul_nonneg (sq_nonneg L) (edgeWeight_pos U e).le)
    unfold cellAverageMul
    nlinarith only [he,hf]
  rw [norm_sq_eq_sum]
  calc
    _ ≤ (area U)⁻¹*∑ e : Edge U,
        L^2*(edgeWeight U e*cellEdgeAverage U (fun x => (v x)^2) e) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hq e)
        (inv_nonneg.mpr (area_pos U).le)
    _ = _ := by
      rw [← Finset.mul_sum,sum_weighted_cellEdgeAverage]
      unfold vertexInner
      simp only [pow_two,mul_assoc]
      ring

/-- The mean on one cell minimizes the squared error over constants. -/
theorem centeredEdge_sq_le_constant (U : Rect) (F : EdgeField U)
    (d : EuclideanSpace ℝ (Fin 2)) :
    ‖centeredEdge U F‖^2≤‖F-datumConstant U d‖^2 := by
  have he : centeredEdge U (F-datumConstant U d)=centeredEdge U F := by
    unfold centeredEdge
    rw [map_sub,datum_mean_constant,map_sub]
    abel
  have h := centeredEdge_norm_sq_le U (F-datumConstant U d)
  rwa [he] at h

/-- The squared mean of a vertex function is bounded by its original
weighted squared norm. -/
theorem vertexMean_sq_le_vertexInner (U : Rect) (v : Vertex U → ℝ) :
    (vertexMean U v)^2≤vertexInner U v v := by
  have h := weighted_vertex_cauchySchwarz_sq U v (fun _ => 1)
  have h1 : vertexInner U (fun _ => 1) (fun _ => 1)=1 := by
    exact vertexMean_const U 1
  rw [h1,mul_one] at h
  exact h

/-- The actual local product-rule field may be compared with the
constant vector (mean v)*d. This supplies the deterministic local
estimate used in celosc. -/
theorem cellAverageMul_oscillation_le (U : Rect)
    (v : Vertex U → ℝ) (A : EdgeField U)
    (d : EuclideanSpace ℝ (Fin 2)) {L D : ℝ}
    (hL : 0≤L) (hD : 0≤D) (hA : ∀ e, |A e|≤L)
    (hclose : ∀ e, |A e-datumConstant U d e|≤D) :
    ‖centeredEdge U (cellAverageMul U v A)‖^2 ≤
      4*L^2*vertexInner U (fun x => v x-vertexMean U v)
        (fun x => v x-vertexMean U v)+4*D^2*(vertexMean U v)^2 := by
  let c := vertexMean U v
  let X := cellAverageMul U (fun x => v x-c) A
  let Y := cellAverageMul U (fun _ => c) (A-datumConstant U d)
  have he : cellAverageMul U v A-datumConstant U (c • d)=X+Y := by
    funext e
    rw [map_smul]
    change cellAverageMul U v A e-c*datumConstant U d e=X e+Y e
    dsimp [X,Y,cellAverageMul,cellEdgeAverage]
    change _ = ((v (leftEndpoint U e)-c+(v (rightEndpoint U e)-c))/2)*A e+
      ((c+c)/2)*(A e-datumConstant U d e)
    ring
  have hx := cellAverageMul_norm_sq_le_vertex U (fun x => v x-c) A hL hA
  have hy := cellAverageMul_norm_sq_le_vertex U (fun _ => c) (A-datumConstant U d)
    hD (fun e => hclose e)
  have hc : vertexInner U (fun _ => c) (fun _ => c)=c^2 := by
    unfold vertexInner
    have h (x : Vertex U) : vertexWeight U x*c*c=vertexWeight U x*c^2 := by ring
    simp_rw [h]
    rw [← Finset.sum_mul,total_vertexWeight]
    field_simp [area_ne_zero U]
  rw [hc] at hy
  have hsum : ‖X+Y‖^2≤2*(‖X‖^2+‖Y‖^2) := by
    have h := (sq_le_sq₀ (norm_nonneg (X+Y))
      (add_nonneg (norm_nonneg X) (norm_nonneg Y))).mpr (norm_add_le X Y)
    nlinarith only [h,sq_nonneg (‖X‖-‖Y‖)]
  calc
    _ ≤ ‖cellAverageMul U v A-datumConstant U (c • d)‖^2 :=
      centeredEdge_sq_le_constant U _ _
    _ = ‖X+Y‖^2 := by rw [he]
    _ ≤ _ := by
      change ‖X‖^2≤_ at hx
      change ‖Y‖^2≤_ at hy
      change _ ≤ 4*L^2*vertexInner U (fun x => v x-c) (fun x => v x-c)+4*D^2*c^2
      linarith only [hsum,hx,hy]

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

private theorem restrictTile_cellEdgeAverage (N r : ℕ) (hN : 0<N) (hr : 0<r)
    (q : Fin N × Fin N) (v : Vertex (largeSquare N r hN hr) → ℝ)
    (e : Edge (smallSquare r hr)) :
    cellEdgeAverage (largeSquare N r hN hr) v (tileEdge N r hN hr q e) =
      cellEdgeAverage (smallSquare r hr)
        (restrictTileVertex N r hN hr q v) e := by
  cases e with
  | inl e =>
      have hc : (tileIndex q.1 e.1).castSucc = tileVertexIndex q.1 e.1.castSucc :=
        (tileVertexIndex_castSucc q.1 e.1).symm
      have hs : (tileIndex q.1 e.1).succ = tileVertexIndex q.1 e.1.succ :=
        (tileVertexIndex_succ q.1 e.1).symm
      simp only [cellEdgeAverage,restrictTileVertex,tileEdge,tileVertex,
        leftEndpoint,rightEndpoint]
      have h1 := congrArg (fun x : Fin (N*r+1) => (x,tileVertexIndex q.2 e.2)) hs
      have h2 := congrArg (fun x : Fin (N*r+1) => (x,tileVertexIndex q.2 e.2)) hc
      exact congrArg₂ (fun x y : Vertex (largeSquare N r hN hr) =>
        (v x+v y)/2) h2 h1
  | inr e =>
      have hc : (tileIndex q.2 e.2).castSucc = tileVertexIndex q.2 e.2.castSucc :=
        (tileVertexIndex_castSucc q.2 e.2).symm
      have hs : (tileIndex q.2 e.2).succ = tileVertexIndex q.2 e.2.succ :=
        (tileVertexIndex_succ q.2 e.2).symm
      simp only [cellEdgeAverage,restrictTileVertex,tileEdge,tileVertex,
        leftEndpoint,rightEndpoint]
      have h1 := congrArg (fun x : Fin (N*r+1) => (tileVertexIndex q.1 e.1,x)) hs
      have h2 := congrArg (fun x : Fin (N*r+1) => (tileVertexIndex q.1 e.1,x)) hc
      exact congrArg₂ (fun x y : Vertex (largeSquare N r hN hr) =>
        (v x+v y)/2) h2 h1

/-- Endpoint averages commute with the literal restriction. -/
theorem restrictTile_cellAverageMul (q : Fin N × Fin N)
    (v : Vertex (largeSquare N r hN hr) → ℝ)
    (A : EdgeField (largeSquare N r hN hr)) :
    restrictTileEdge N r hN hr q (cellAverageMul (largeSquare N r hN hr) v A)=
      cellAverageMul (smallSquare r hr)
        (restrictTileVertex N r hN hr q v) (restrictTileEdge N r hN hr q A) := by
  funext e
  exact congrArg (fun t : ℝ => t*A (tileEdge N r hN hr q e))
    (restrictTile_cellEdgeAverage N r hN hr q v e)

/-- The weighted sum of squared tile means is bounded by the global
vertex energy. This also controls the differences between the local
and global means by applying it to the globally centered function. -/
theorem sum_tileVertexMean_sq_le
    (v : Vertex (largeSquare N r hN hr) → ℝ) :
    (∑ q : Fin N × Fin N,tileMass N r hN hr*
      (vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q v))^2) ≤
      vertexInner (largeSquare N r hN hr) v v := by
  calc
    _ ≤ ∑ q : Fin N × Fin N,tileMass N r hN hr*
        vertexInner (smallSquare r hr) (restrictTileVertex N r hN hr q v)
          (restrictTileVertex N r hN hr q v) :=
      Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
        (vertexMean_sq_le_vertexInner _ _) (tileMass_nonneg N r hN hr)
    _ = _ := sum_tileVertexInner N r hN hr v v

/-- Summation of the product-rule oscillations with exact cell weights.
The input is the local Poincare estimate and local variation of the
cutoff gradient. In celosc these are supplied by celpoin and the
deterministic second differences of the chosen cutoff. -/
theorem sum_tileCutoff_oscillation_le
    (v : Vertex (largeSquare N r hN hr) → ℝ)
    (A : EdgeField (largeSquare N r hN hr))
    (d : Fin N × Fin N → EuclideanSpace ℝ (Fin 2))
    {L D B : ℝ} (hL : 0≤L) (hD : 0≤D)
    (hA : ∀ e, |A e|≤L)
    (hclose : ∀ q e, |restrictTileEdge N r hN hr q A e-
      datumConstant (smallSquare r hr) (d q) e|≤D)
    (hvar : (∑ q : Fin N × Fin N,tileMass N r hN hr*
      vertexInner (smallSquare r hr)
        (fun x => restrictTileVertex N r hN hr q v x-
          vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q v))
        (fun x => restrictTileVertex N r hN hr q v x-
          vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q v)))≤B) :
    (∑ q : Fin N × Fin N,tileMass N r hN hr*
      ‖centeredEdge (smallSquare r hr)
        (restrictTileEdge N r hN hr q (cellAverageMul (largeSquare N r hN hr) v A))‖^2)≤
      4*L^2*B+4*D^2*vertexInner (largeSquare N r hN hr) v v := by
  let Q := smallSquare r hr
  let vq := fun q => restrictTileVertex N r hN hr q v
  let c := fun q => vertexMean Q (vq q)
  let E := fun q => vertexInner Q (fun x => vq q x-c q) (fun x => vq q x-c q)
  have h (q : Fin N × Fin N) :
      ‖centeredEdge Q (restrictTileEdge N r hN hr q
        (cellAverageMul (largeSquare N r hN hr) v A))‖^2≤4*L^2*E q+4*D^2*(c q)^2 := by
    rw [restrictTile_cellAverageMul]
    exact cellAverageMul_oscillation_le Q (vq q) (restrictTileEdge N r hN hr q A)
      (d q) hL hD (fun e => hA (tileEdge N r hN hr q e)) (hclose q)
  calc
    _ ≤ ∑ q : Fin N × Fin N,tileMass N r hN hr*(4*L^2*E q+4*D^2*(c q)^2) :=
      Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (h q) (tileMass_nonneg N r hN hr)
    _ = 4*L^2*(∑ q,tileMass N r hN hr*E q)+4*D^2*(∑ q,tileMass N r hN hr*(c q)^2) := by
      have hE (q : Fin N × Fin N) : tileMass N r hN hr*(4*L^2*E q)=4*L^2*(tileMass N r hN hr*E q) := by ring
      have hc (q : Fin N × Fin N) : tileMass N r hN hr*(4*D^2*(c q)^2)=4*D^2*(tileMass N r hN hr*(c q)^2) := by ring
      simp_rw [mul_add,Finset.sum_add_distrib,hE,hc,← Finset.mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hvar (by positivity))
      (mul_le_mul_of_nonneg_left (sum_tileVertexMean_sq_le N r hN hr v) (by positivity))

end
end SquareIce.CellGrid.Rect
