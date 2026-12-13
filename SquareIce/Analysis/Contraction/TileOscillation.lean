import SquareIce.Analysis.Contraction.RectRestriction
import SquareIce.Analysis.Contraction.CellNeumannHessian

/-!
# Actual cellwise gradient oscillation

The weighted horizontal component is a uniform-by-trapezoidal array,
and the vertical component is the transposed array. The longitudinal
differences on a tile are interior second differences of the global
Neumann solution. The transverse differences are its mixed differences
on the uniquely owned faces. Thus the estimates can be summed over
all tiles without a global piecewise constant projection.
-/

namespace SquareIce.CellGrid.Rect
open SquareIce.FiniteCell.Grid
open scoped BigOperators InnerProductSpace
noncomputable section

def centeredEdge (U : Rect) (F : EdgeField U) : EdgeField U :=
  F-datumConstant U (datumMean U F)

theorem datumMean_centeredEdge (U : Rect) (F : EdgeField U) :
    datumMean U (centeredEdge U F)=0 := by
  unfold centeredEdge
  rw [map_sub,datum_mean_constant,sub_self]

/-- Orthogonal splitting in a single cell, where the mean really is
a constant edge field. -/
theorem cellInner_mean_centered (U : Rect) (F G : EdgeField U) :
    inner ℝ F G=inner ℝ (datumMean U F) (datumMean U G)+
      inner ℝ (centeredEdge U F) (centeredEdge U G) := by
  have hF : F=datumConstant U (datumMean U F)+centeredEdge U F := by
    unfold centeredEdge
    abel
  have hG : G=datumConstant U (datumMean U G)+centeredEdge U G := by
    unfold centeredEdge
    abel
  calc
    _ = inner ℝ (datumConstant U (datumMean U F)+centeredEdge U F)
        (datumConstant U (datumMean U G)+centeredEdge U G) := by
      rw [← hF,← hG]
    _ = _ := by
      rw [inner_add_left,inner_add_right,inner_add_right,
        datum_constant_inner,datum_mean_constant,datum_constant_inner,
        datumMean_centeredEdge,inner_zero_right]
      have hc : inner ℝ (centeredEdge U F)
          (datumConstant U (datumMean U G))=0 := by
        rw [real_inner_comm,datum_constant_inner,
          datumMean_centeredEdge,inner_zero_right]
      rw [hc]
      ring

theorem cellNormSq_mean_centered (U : Rect) (F : EdgeField U) :
    ‖F‖^2=‖datumMean U F‖^2+‖centeredEdge U F‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using cellInner_mean_centered U F F

theorem cellMean_norm_sq_le (U : Rect) (F : EdgeField U) :
    ‖datumMean U F‖^2≤‖F‖^2 := by
  rw [cellNormSq_mean_centered U F]
  linarith [sq_nonneg ‖centeredEdge U F‖]

theorem centeredEdge_norm_sq_le (U : Rect) (F : EdgeField U) :
    ‖centeredEdge U F‖^2≤‖F‖^2 := by
  rw [cellNormSq_mean_centered U F]
  linarith [sq_nonneg ‖datumMean U F‖]

variable (r : ℕ) (hr : 0<r)

/-- The two actual edge-component variances, with longitudinal
endpoint differences set to zero. -/
theorem horizontal_centeredEnergy_le (F : EdgeField (smallSquare r hr)) :
    (area (smallSquare r hr))⁻¹*horizontalEnergy (smallSquare r hr)
      (centeredEdge (smallSquare r hr) F) ≤
      (∑ j : Fin (r+1),coordWeight r j*
        ∑ i : Fin r,(F (Sum.inl (nextOrLast i,j))-F (Sum.inl (i,j)))^2)+
      ∑ i : Fin r,∑ j : Fin r,
        (F (Sum.inl (i,j.succ))-F (Sum.inl (i,j.castSucc)))^2 := by
  let U := smallSquare r hr
  let v : Fin r → Fin (r+1) → ℝ := fun i j => F (Sum.inl (i,j))
  have ha : (area U)⁻¹=((r:ℝ)⁻¹)^2 := by
    dsimp [U,smallSquare,partitionSquare,area]
    rw [mul_inv_rev]
    ring
  have hm : edgeMean U F 0=((r:ℝ)⁻¹)^2*
      ∑ j : Fin (r+1),coordWeight r j*∑ i : Fin r,v i j := by
    change (area U)⁻¹*∑ e : HEdge U,coordWeight r e.2*F (Sum.inl e)=_
    rw [ha,Fintype.sum_prod_type,Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  have he (e : HEdge U) : centeredEdge U F (Sum.inl e)=v e.1 e.2-edgeMean U F 0 := by
    rfl
  change (area U)⁻¹*horizontalEnergy U (centeredEdge U F) ≤ _
  unfold horizontalEnergy
  simp only [he,mul_assoc,← pow_two]
  rw [ha,Fintype.sum_prod_type,Finset.sum_comm]
  change ((r:ℝ)⁻¹)^2*(∑ j : Fin (r+1),∑ i : Fin r,
      coordWeight r j*(v i j-edgeMean U F 0)^2) ≤
    (∑ j : Fin (r+1),coordWeight r j*
      ∑ i : Fin r,(F (Sum.inl (nextOrLast i,j))-F (Sum.inl (i,j)))^2)+
    ∑ i : Fin r,∑ j : Fin r,
      (F (Sum.inl (i,j.succ))-F (Sum.inl (i,j.castSucc)))^2
  dsimp only [v]
  have h := square_edge_array_variance_le hr v
  dsimp only at h
  rw [← hm] at h
  dsimp only [v] at h
  simp only [Finset.mul_sum] at h ⊢
  convert h using 1
  rfl

theorem vertical_centeredEnergy_le (F : EdgeField (smallSquare r hr)) :
    (area (smallSquare r hr))⁻¹*verticalEnergy (smallSquare r hr)
      (centeredEdge (smallSquare r hr) F) ≤
      (∑ i : Fin (r+1),coordWeight r i*
        ∑ j : Fin r,(F (Sum.inr (i,nextOrLast j))-F (Sum.inr (i,j)))^2)+
      ∑ j : Fin r,∑ i : Fin r,
        (F (Sum.inr (i.succ,j))-F (Sum.inr (i.castSucc,j)))^2 := by
  let U := smallSquare r hr
  let v : Fin r → Fin (r+1) → ℝ := fun j i => F (Sum.inr (i,j))
  have ha : (area U)⁻¹=((r:ℝ)⁻¹)^2 := by
    dsimp [U,smallSquare,partitionSquare,area]
    rw [mul_inv_rev]
    ring
  have hm : edgeMean U F 1=((r:ℝ)⁻¹)^2*
      ∑ i : Fin (r+1),coordWeight r i*∑ j : Fin r,v j i := by
    change (area U)⁻¹*∑ e : VEdge U,coordWeight r e.1*F (Sum.inr e)=_
    rw [ha,Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  have he (e : VEdge U) : centeredEdge U F (Sum.inr e)=v e.2 e.1-edgeMean U F 1 := by
    rfl
  change (area U)⁻¹*verticalEnergy U (centeredEdge U F) ≤ _
  unfold verticalEnergy
  simp only [he,mul_assoc,← pow_two]
  rw [ha,Fintype.sum_prod_type]
  change ((r:ℝ)⁻¹)^2*(∑ i : Fin (r+1),∑ j : Fin r,
      coordWeight r i*(v j i-edgeMean U F 1)^2) ≤
    (∑ i : Fin (r+1),coordWeight r i*
      ∑ j : Fin r,(F (Sum.inr (i,nextOrLast j))-F (Sum.inr (i,j)))^2)+
    ∑ j : Fin r,∑ i : Fin r,
      (F (Sum.inr (i.succ,j))-F (Sum.inr (i.castSucc,j)))^2
  dsimp only [v]
  have h := square_edge_array_variance_le hr v
  dsimp only at h
  rw [← hm] at h
  dsimp only [v] at h
  simp only [Finset.mul_sum] at h ⊢
  convert h using 1
  rfl

variable (N : ℕ) (hN : 0<N)

private theorem tileIndex_next_val (a : Fin N) (i : Fin r)
    (hi : i.val+1<r) :
    tileIndex a (nextOrLast i)=
      (⟨(tileIndex a i).val+1,by
        have hh := (tileIndex a (⟨i.val+1,hi⟩:Fin r)).isLt
        change a.val*r+(i.val+1)<N*r at hh
        change a.val*r+i.val+1<N*r
        omega⟩ : Fin (N*r)) := by
  apply Fin.ext
  simp only [nextOrLast,hi,dite_true,tileIndex]
  omega

private theorem tile_horizontal_longitudinal_sq_le
    (q : Fin N × Fin N) (φ : Vertex (largeSquare N r hN hr) → ℝ)
    (i : Fin r) (j : Fin (r+1)) :
    (restrictTileEdge N r hN hr q (gradient (largeSquare N r hN hr) φ)
        (Sum.inl (nextOrLast i,j))-
      restrictTileEdge N r hN hr q (gradient (largeSquare N r hN hr) φ)
        (Sum.inl (i,j)))^2 ≤
      coordWeight r i.succ*
        (horizontalNeumann (largeSquare N r hN hr) φ
          (tileVertex N r hN hr q (i.succ,j)))^2 := by
  by_cases hi : i.val+1<r
  · have hi' : (tileIndex q.1 i).val+1<N*r := by
      have hh := (tileIndex q.1 (⟨i.val+1,hi⟩:Fin r)).isLt
      change q.1.val*r+(i.val+1)<N*r at hh
      change q.1.val*r+i.val+1<N*r
      omega
    have he := horizontal_secondDifference_eq (largeSquare N r hN hr) φ
      (tileIndex q.1 i) hi' (tileVertexIndex q.2 j)
    have hw : coordWeight r i.succ=1 := by
      have hne : ¬(i.succ.val=0 ∨ i.succ.val=r) := by
        simp only [Fin.val_succ]
        omega
      simp only [coordWeight,if_neg hne]
    have hval :
        restrictTileEdge N r hN hr q (gradient (largeSquare N r hN hr) φ)
          (Sum.inl (nextOrLast i,j)) =
        gradient (largeSquare N r hN hr) φ
          (Sum.inl (⟨(tileIndex q.1 i).val+1,hi'⟩,tileVertexIndex q.2 j)) := by
      change gradient (largeSquare N r hN hr) φ
        (Sum.inl (tileIndex q.1 (nextOrLast i),tileVertexIndex q.2 j)) = _
      exact congrArg
        (fun k : Fin (N*r) => gradient (largeSquare N r hN hr) φ
          (Sum.inl (k,tileVertexIndex q.2 j)))
        (tileIndex_next_val r N q.1 i hi)
    have hval0 :
        restrictTileEdge N r hN hr q (gradient (largeSquare N r hN hr) φ)
          (Sum.inl (i,j)) =
        gradient (largeSquare N r hN hr) φ
          (Sum.inl (tileIndex q.1 i,tileVertexIndex q.2 j)) := rfl
    have htile : tileVertex N r hN hr q (i.succ,j) =
        ((tileIndex q.1 i).succ,tileVertexIndex q.2 j) := by
      change (tileVertexIndex q.1 i.succ,tileVertexIndex q.2 j) = _
      rw [tileVertexIndex_succ]
    rw [hval,hval0,htile,hw,one_mul]
    have hsign : (gradient (largeSquare N r hN hr) φ
        (Sum.inl (⟨(tileIndex q.1 i).val+1,hi'⟩,tileVertexIndex q.2 j))-
      gradient (largeSquare N r hN hr) φ
        (Sum.inl (tileIndex q.1 i,tileVertexIndex q.2 j))) =
        -horizontalNeumann (largeSquare N r hN hr) φ
          ((tileIndex q.1 i).succ,tileVertexIndex q.2 j) := by
      calc
        _ = -(gradient (largeSquare N r hN hr) φ
          (Sum.inl (tileIndex q.1 i,tileVertexIndex q.2 j))-
          gradient (largeSquare N r hN hr) φ
            (Sum.inl (⟨(tileIndex q.1 i).val+1,hi'⟩,tileVertexIndex q.2 j))) := by ring
        _ = _ := congrArg (fun x : ℝ => -x) he
    rw [hsign]
    exact (neg_sq _).le
  · have hlast : @nextOrLast (smallSquare r hr).m i=i := by
      have hi' : ¬i.val+1<(smallSquare r hr).m := hi
      unfold nextOrLast
      exact dif_neg hi'
    rw [hlast,sub_self]
    simpa only [zero_pow (by decide : (2:ℕ)≠0)] using
      mul_nonneg (coordWeight_pos i.succ).le (sq_nonneg _)

private theorem tile_vertical_longitudinal_sq_le
    (q : Fin N × Fin N) (φ : Vertex (largeSquare N r hN hr) → ℝ)
    (i : Fin (r+1)) (j : Fin r) :
    (restrictTileEdge N r hN hr q (gradient (largeSquare N r hN hr) φ)
        (Sum.inr (i,nextOrLast j))-
      restrictTileEdge N r hN hr q (gradient (largeSquare N r hN hr) φ)
        (Sum.inr (i,j)))^2 ≤
      coordWeight r j.succ*
        (verticalNeumann (largeSquare N r hN hr) φ
          (tileVertex N r hN hr q (i,j.succ)))^2 := by
  by_cases hj : j.val+1<r
  · have hj' : (tileIndex q.2 j).val+1<N*r := by
      have hh := (tileIndex q.2 (⟨j.val+1,hj⟩:Fin r)).isLt
      change q.2.val*r+(j.val+1)<N*r at hh
      change q.2.val*r+j.val+1<N*r
      omega
    have he := vertical_secondDifference_eq (largeSquare N r hN hr) φ
      (tileVertexIndex q.1 i) (tileIndex q.2 j) hj'
    have hw : coordWeight r j.succ=1 := by
      have hne : ¬(j.succ.val=0 ∨ j.succ.val=r) := by
        simp only [Fin.val_succ]
        omega
      simp only [coordWeight,if_neg hne]
    have hval :
        restrictTileEdge N r hN hr q (gradient (largeSquare N r hN hr) φ)
          (Sum.inr (i,nextOrLast j)) =
        gradient (largeSquare N r hN hr) φ
          (Sum.inr (tileVertexIndex q.1 i,⟨(tileIndex q.2 j).val+1,hj'⟩)) := by
      change gradient (largeSquare N r hN hr) φ
        (Sum.inr (tileVertexIndex q.1 i,tileIndex q.2 (nextOrLast j))) = _
      exact congrArg
        (fun k : Fin (N*r) => gradient (largeSquare N r hN hr) φ
          (Sum.inr (tileVertexIndex q.1 i,k)))
        (tileIndex_next_val r N q.2 j hj)
    have hval0 :
        restrictTileEdge N r hN hr q (gradient (largeSquare N r hN hr) φ)
          (Sum.inr (i,j)) =
        gradient (largeSquare N r hN hr) φ
          (Sum.inr (tileVertexIndex q.1 i,tileIndex q.2 j)) := rfl
    have htile : tileVertex N r hN hr q (i,j.succ) =
        (tileVertexIndex q.1 i,(tileIndex q.2 j).succ) := by
      change (tileVertexIndex q.1 i,tileVertexIndex q.2 j.succ) = _
      rw [tileVertexIndex_succ]
    rw [hval,hval0,htile,hw,one_mul]
    have hsign : (gradient (largeSquare N r hN hr) φ
        (Sum.inr (tileVertexIndex q.1 i,⟨(tileIndex q.2 j).val+1,hj'⟩))-
      gradient (largeSquare N r hN hr) φ
        (Sum.inr (tileVertexIndex q.1 i,tileIndex q.2 j))) =
        -verticalNeumann (largeSquare N r hN hr) φ
          (tileVertexIndex q.1 i,(tileIndex q.2 j).succ) := by
      calc
        _ = -(gradient (largeSquare N r hN hr) φ
          (Sum.inr (tileVertexIndex q.1 i,tileIndex q.2 j))-
          gradient (largeSquare N r hN hr) φ
            (Sum.inr (tileVertexIndex q.1 i,⟨(tileIndex q.2 j).val+1,hj'⟩))) := by ring
        _ = _ := congrArg (fun x : ℝ => -x) he
    rw [hsign]
    exact (neg_sq _).le
  · have hlast : @nextOrLast (smallSquare r hr).n j=j := by
      have hj' : ¬j.val+1<(smallSquare r hr).n := hj
      unfold nextOrLast
      exact dif_neg hj'
    rw [hlast,sub_self]
    simpa only [zero_pow (by decide : (2:ℕ)≠0)] using
      mul_nonneg (coordWeight_pos j.succ).le (sq_nonneg _)

private theorem tile_horizontal_mixed
    (q : Fin N × Fin N) (φ : Vertex (largeSquare N r hN hr) → ℝ)
    (i j : Fin r) :
    restrictTileEdge N r hN hr q (gradient (largeSquare N r hN hr) φ)
        (Sum.inl (i,j.succ))-
      restrictTileEdge N r hN hr q (gradient (largeSquare N r hN hr) φ)
        (Sum.inl (i,j.castSucc)) =
      mixedCellDifference (largeSquare N r hN hr) φ (tileFace N r hN hr q (i,j)) := by
  simp only [restrictTileEdge,tileEdge,tileFace,tileVertexIndex_succ,
    tileVertexIndex_castSucc,mixedCellDifference,lineDifference,gradient_h]
  rfl

private theorem tile_vertical_mixed
    (q : Fin N × Fin N) (φ : Vertex (largeSquare N r hN hr) → ℝ)
    (i j : Fin r) :
    restrictTileEdge N r hN hr q (gradient (largeSquare N r hN hr) φ)
        (Sum.inr (i.succ,j))-
      restrictTileEdge N r hN hr q (gradient (largeSquare N r hN hr) φ)
        (Sum.inr (i.castSucc,j)) =
      mixedCellDifference (largeSquare N r hN hr) φ (tileFace N r hN hr q (i,j)) := by
  simp only [restrictTileEdge,tileEdge,tileFace,tileVertexIndex_succ,
    tileVertexIndex_castSucc,mixedCellDifference,lineDifference,gradient_v]
  have halg (a b c d : ℝ) : (a-b)-(c-d)=(a-c)-(b-d) := by ring
  exact halg _ _ _ _

/-- The local oscillation is bounded by the unnormalized directional
Neumann and mixed energies restricted from the large cell. -/
theorem tile_gradient_oscillation_le
    (q : Fin N × Fin N) (φ : Vertex (largeSquare N r hN hr) → ℝ) :
    let U := largeSquare N r hN hr
    let Q := smallSquare r hr
    ‖centeredEdge Q (restrictTileEdge N r hN hr q (gradient U φ))‖^2 ≤
      (∑ x : Vertex Q,vertexWeight Q x*
        ((horizontalNeumann U φ (tileVertex N r hN hr q x))^2+
         (verticalNeumann U φ (tileVertex N r hN hr q x))^2))+
      2*∑ z : Face Q,(mixedCellDifference U φ (tileFace N r hN hr q z))^2 := by
  dsimp only
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let F := restrictTileEdge N r hN hr q (gradient U φ)
  let H := fun x : Vertex Q => horizontalNeumann U φ (tileVertex N r hN hr q x)
  let V := fun x : Vertex Q => verticalNeumann U φ (tileVertex N r hN hr q x)
  let M := fun z : Face Q => mixedCellDifference U φ (tileFace N r hN hr q z)
  have hH := horizontal_centeredEnergy_le r hr F
  have hV := vertical_centeredEnergy_le r hr F
  have hlongH :
      (∑ j : Fin (r+1),coordWeight r j*
        ∑ i : Fin r,(F (Sum.inl (nextOrLast i,j))-F (Sum.inl (i,j)))^2) ≤
        ∑ x : Vertex Q,vertexWeight Q x*(H x)^2 := by
    calc
      _ ≤ ∑ j : Fin (r+1),coordWeight r j*
          ∑ i : Fin r,coordWeight r i.succ*(H (i.succ,j))^2 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => tile_horizontal_longitudinal_sq_le r hr N hN q φ i j)
          (coordWeight_pos j).le
      _ ≤ ∑ j : Fin (r+1),coordWeight r j*
          ∑ i : Fin (r+1),coordWeight r i*(H (i,j))^2 := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (coordWeight_pos j).le
        rw [Fin.sum_univ_succ]
        exact le_add_of_nonneg_left (mul_nonneg (coordWeight_pos (0:Fin (r+1))).le (sq_nonneg _))
      _ = _ := by
        rw [Fintype.sum_prod_type,Finset.sum_comm]
        simp only [Q,smallSquare,partitionSquare,vertexWeight]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hlongV :
      (∑ i : Fin (r+1),coordWeight r i*
        ∑ j : Fin r,(F (Sum.inr (i,nextOrLast j))-F (Sum.inr (i,j)))^2) ≤
        ∑ x : Vertex Q,vertexWeight Q x*(V x)^2 := by
    calc
      _ ≤ ∑ i : Fin (r+1),coordWeight r i*
          ∑ j : Fin r,coordWeight r j.succ*(V (i,j.succ))^2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => tile_vertical_longitudinal_sq_le r hr N hN q φ i j)
          (coordWeight_pos i).le
      _ ≤ ∑ i : Fin (r+1),coordWeight r i*
          ∑ j : Fin (r+1),coordWeight r j*(V (i,j))^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (coordWeight_pos i).le
        rw [Fin.sum_univ_succ]
        exact le_add_of_nonneg_left (mul_nonneg (coordWeight_pos (0:Fin (r+1))).le (sq_nonneg _))
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [Q,smallSquare,partitionSquare,vertexWeight]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hmixH :
      (∑ i : Fin r,∑ j : Fin r,(F (Sum.inl (i,j.succ))-F (Sum.inl (i,j.castSucc)))^2)=
      ∑ z : Face Q,(M z)^2 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (·^2) (tile_horizontal_mixed r hr N hN q φ i j)
  have hmixV :
      (∑ j : Fin r,∑ i : Fin r,(F (Sum.inr (i.succ,j))-F (Sum.inr (i.castSucc,j)))^2)=
      ∑ z : Face Q,(M z)^2 := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (·^2) (tile_vertical_mixed r hr N hN q φ i j)
  rw [hmixH] at hH
  rw [hmixV] at hV
  change ‖centeredEdge Q F‖^2 ≤ _
  rw [norm_sq_eq_unnormalizedEnergy,unnormalizedEnergy_eq,mul_add]
  simp only [mul_add,Finset.sum_add_distrib]
  linarith only [hH,hV,hlongH,hlongV]

/-- The exact summed oscillation estimate in celpoin. The Neumann
right-hand side is that of the large square, not a family of local
Neumann equations. -/
theorem sum_tile_gradient_oscillation_le
    (φ f : Vertex (largeSquare N r hN hr) → ℝ)
    (hsolve : cellNeumann (largeSquare N r hN hr) φ=f) :
    (∑ q : Fin N × Fin N,tileMass N r hN hr*
      ‖centeredEdge (smallSquare r hr)
        (restrictTileEdge N r hN hr q (gradient (largeSquare N r hN hr) φ))‖^2) ≤
      (r:ℝ)^2*vertexInner (largeSquare N r hN hr) f f := by
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let H := horizontalNeumann U φ
  let V := verticalNeumann U φ
  let M := mixedCellDifference U φ
  have h := Finset.sum_le_sum (fun q (_ : q ∈ (Finset.univ : Finset (Fin N × Fin N))) =>
    mul_le_mul_of_nonneg_left (tile_gradient_oscillation_le r hr N hN q φ)
      (tileMass_nonneg N r hN hr))
  have he := cellNeumann_hessian_energy U φ
  rw [hsolve] at he
  change _ ≤ _
  calc
    _ ≤ ∑ q : Fin N × Fin N,tileMass N r hN hr*
      ((∑ x : Vertex Q,vertexWeight Q x*
        ((H (tileVertex N r hN hr q x))^2+(V (tileVertex N r hN hr q x))^2))+
        2*∑ z : Face Q,(M (tileFace N r hN hr q z))^2) := h
    _ = tileMass N r hN hr*
      ((∑ x : Vertex U,vertexWeight U x*((H x)^2+(V x)^2))+
        2*∑ z : Face U,(M z)^2) := by
      rw [← Finset.mul_sum]
      simp only [Finset.sum_add_distrib,← Finset.mul_sum]
      rw [sum_tileVertex N r hN hr (fun x => (H x)^2+(V x)^2),
        sum_tileFace N r hN hr (fun z => (M z)^2)]
    _ = (r:ℝ)^2*(vertexInner U H H+vertexInner U V V+
        2*((area U)⁻¹*∑ z : Face U,(M z)^2)) := by
      unfold tileMass vertexInner
      have ha : area Q=(r:ℝ)^2 := by
        dsimp [Q,smallSquare,partitionSquare,area]
        ring
      rw [show area (smallSquare r hr)=(r:ℝ)^2 from ha]
      simp only [mul_add,Finset.sum_add_distrib,← pow_two,mul_assoc]
      rw [div_eq_mul_inv]
      ring
    _ = _ := by rw [← he]

end
end SquareIce.CellGrid.Rect
