import SquareIce.Analysis.Contraction.CellNeumann

/-!
# Second differences of the weighted Neumann solution

Separate the two directions of the rectangular grid. Summation by parts
in the two directions gives the mixed energy exactly. In particular the
half weights on the sides, including their product at corners, are not
replaced by interior weights.
-/

namespace SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

def lineDifference {N : ℕ} (f : Fin (N+1) → ℝ) (k : Fin N) : ℝ :=
  f k.succ-f k.castSucc

def lineIncidence {N : ℕ} (i : Fin (N+1)) (k : Fin N) : ℝ :=
  (if i=k.succ then 1 else 0)-(if i=k.castSucc then 1 else 0)

def lineNeumann {N : ℕ} (f : Fin (N+1) → ℝ) (i : Fin (N+1)) : ℝ :=
  (coordWeight N i)⁻¹ * ∑ k : Fin N, lineIncidence i k*lineDifference f k

private theorem sum_lineIncidence {N : ℕ} (f : Fin (N+1) → ℝ) (k : Fin N) :
    (∑ i : Fin (N+1), f i*lineIncidence i k) = lineDifference f k := by
  classical
  unfold lineIncidence lineDifference
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  have hs (a : Fin (N+1)) :
      (∑ i : Fin (N+1), f i*(if i=a then (1:ℝ) else 0)) = f a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  rw [hs k.succ, hs k.castSucc]

/-- One-dimensional summation by parts, with the actual endpoint weights. -/
theorem lineNeumann_pairing {N : ℕ} (f g : Fin (N+1) → ℝ) :
    (∑ i : Fin (N+1), coordWeight N i*f i*lineNeumann g i) =
      ∑ k : Fin N, lineDifference f k*lineDifference g k := by
  have hterm (i : Fin (N+1)) :
      coordWeight N i*f i*lineNeumann g i =
      ∑ k : Fin N, f i*(lineIncidence i k*lineDifference g k) := by
    unfold lineNeumann
    rw [← Finset.mul_sum]
    field_simp [(coordWeight_pos i).ne']
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (∑ i : Fin (N+1), f i*lineIncidence i k)*lineDifference g k := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [sum_lineIncidence]

theorem lineNeumann_sub {N : ℕ} (f g : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    lineNeumann (fun j => f j-g j) i = lineNeumann f i-lineNeumann g i := by
  unfold lineNeumann
  have he (k : Fin N) : lineDifference (fun j => f j-g j) k =
      lineDifference f k-lineDifference g k := by unfold lineDifference; ring
  simp_rw [he,mul_sub,Finset.sum_sub_distrib]
  ring

def horizontalNeumann (U : Rect) (φ : Vertex U → ℝ) (x : Vertex U) : ℝ :=
  lineNeumann (fun i => φ (i,x.2)) x.1

def verticalNeumann (U : Rect) (φ : Vertex U → ℝ) (x : Vertex U) : ℝ :=
  lineNeumann (fun j => φ (x.1,j)) x.2

def mixedCellDifference (U : Rect) (φ : Vertex U → ℝ) (z : Face U) : ℝ :=
  lineDifference (fun j => lineDifference (fun i => φ (i,j)) z.1) z.2

/-- The actual finite-cell adjoint is the sum of the two weighted
one-dimensional Neumann operators. -/
theorem cellNeumann_eq_directional (U : Rect) (φ : Vertex U → ℝ) :
    cellNeumann U φ = horizontalNeumann U φ+verticalNeumann U φ := by
  classical
  funext x
  rcases x with ⟨i,j⟩
  change (vertexWeight U (i,j))⁻¹ *
      (∑ e : Edge U, edgeWeight U e*gradient U (cellVertexIndicator U (i,j)) e*
        gradient U φ e) =
      horizontalNeumann U φ (i,j)+verticalNeumann U φ (i,j)
  have hH :
      (∑ e : HEdge U, coordWeight U.n e.2*
        gradient U (cellVertexIndicator U (i,j)) (Sum.inl e)*gradient U φ (Sum.inl e)) =
      coordWeight U.n j*(∑ k : Fin U.m,
        lineIncidence i k*lineDifference (fun a => φ (a,j)) k) := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single j]
    · rw [gradient_h]
      simp only [gradient_h,cellVertexIndicator,Prod.mk.injEq,and_true,
        lineIncidence,lineDifference,eq_comm]
      ring
    · intro b _ hb
      rw [gradient_h]
      simp [cellVertexIndicator,Prod.mk.injEq,hb]
    · simp
  have hV :
      (∑ e : VEdge U, coordWeight U.m e.1*
        gradient U (cellVertexIndicator U (i,j)) (Sum.inr e)*gradient U φ (Sum.inr e)) =
      coordWeight U.m i*(∑ k : Fin U.n,
        lineIncidence j k*lineDifference (fun b => φ (i,b)) k) := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [gradient_v]
      simp only [gradient_v,cellVertexIndicator,Prod.mk.injEq,true_and,
        lineIncidence,lineDifference,eq_comm]
      ring
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro k _
      rw [gradient_v]
      simp [cellVertexIndicator,Prod.mk.injEq,hb]
    · simp
  simp only [Fintype.sum_sum_type,edgeWeight]
  rw [hH,hV]
  unfold vertexWeight horizontalNeumann verticalNeumann lineNeumann
  field_simp [(coordWeight_pos i).ne',(coordWeight_pos j).ne']

/-- The mixed derivative commutes with the other directional Neumann
operator. -/
theorem lineDifference_verticalNeumann (U : Rect) (φ : Vertex U → ℝ)
    (k : Fin U.m) (j : Fin (U.n+1)) :
    lineDifference (fun i => verticalNeumann U φ (i,j)) k =
      lineNeumann (fun b => lineDifference (fun i => φ (i,b)) k) j := by
  unfold lineDifference verticalNeumann
  exact (lineNeumann_sub (fun b => φ (k.succ,b)) (fun b => φ (k.castSucc,b)) j).symm

/-- The cross pairing of the directional Neumann operators is the
nonnegative mixed-difference energy. -/
theorem directionalNeumann_mixed_pairing (U : Rect) (φ : Vertex U → ℝ) :
    vertexInner U (horizontalNeumann U φ) (verticalNeumann U φ) =
      (area U)⁻¹ * ∑ z : Face U, (mixedCellDifference U φ z)^2 := by
  unfold vertexInner
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  have hr (j : Fin (U.n+1)) :
      (∑ i : Fin (U.m+1), vertexWeight U (i,j)*
        horizontalNeumann U φ (i,j)*verticalNeumann U φ (i,j)) =
      coordWeight U.n j*∑ k : Fin U.m,
        lineDifference (fun i => verticalNeumann U φ (i,j)) k*
        lineDifference (fun i => φ (i,j)) k := by
    rw [← lineNeumann_pairing]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold vertexWeight horizontalNeumann
    ring
  simp_rw [hr,lineDifference_verticalNeumann]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∑ j : Fin (U.n+1), coordWeight U.n j*
        lineDifference (fun i => φ (i,j)) k*
        lineNeumann (fun b => lineDifference (fun i => φ (i,b)) k) j := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [lineNeumann_pairing]
      simp only [mixedCellDifference,pow_two]

theorem weighted_vertex_add_sq (U : Rect) (f g : Vertex U → ℝ) :
    vertexInner U (f+g) (f+g) = vertexInner U f f+
      vertexInner U g g+2*vertexInner U f g := by
  unfold vertexInner
  have he (x : Vertex U) : vertexWeight U x*(f+g) x*(f+g) x =
      vertexWeight U x*f x*f x+vertexWeight U x*g x*g x+
        2*(vertexWeight U x*f x*g x) := by
    simp only [Pi.add_apply]
    ring
  simp_rw [he,Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  ring

/-- Exact second-derivative energy identity for the actual Neumann
equation. The two pure terms include the reflected endpoint differences. -/
theorem cellNeumann_hessian_energy (U : Rect) (φ : Vertex U → ℝ) :
    vertexInner U (cellNeumann U φ) (cellNeumann U φ) =
      vertexInner U (horizontalNeumann U φ) (horizontalNeumann U φ)+
      vertexInner U (verticalNeumann U φ) (verticalNeumann U φ)+
      2*((area U)⁻¹*∑ z : Face U,(mixedCellDifference U φ z)^2) := by
  rw [cellNeumann_eq_directional,weighted_vertex_add_sq,directionalNeumann_mixed_pairing]

theorem cellNeumann_mixed_sq_le (U : Rect) (f φ : Vertex U → ℝ)
    (hsolve : cellNeumann U φ=f) :
    2*((area U)⁻¹*∑ z : Face U,(mixedCellDifference U φ z)^2) ≤
      vertexInner U f f := by
  have he := cellNeumann_hessian_energy U φ
  rw [hsolve] at he
  linarith only [he,weighted_vertex_self_nonneg U (horizontalNeumann U φ),
    weighted_vertex_self_nonneg U (verticalNeumann U φ)]


/-- At every interior vertex the weighted one-dimensional Neumann
operator is the difference of the two adjacent positive-bond gradients. -/
theorem lineNeumann_interior {N : ℕ} (f : Fin (N+1) → ℝ)
    (k : Fin N) (hk : k.val+1<N) :
    lineNeumann f k.succ = lineDifference f k-
      lineDifference f (⟨k.val+1,hk⟩ : Fin N) := by
  classical
  let l : Fin N := ⟨k.val+1,hk⟩
  have hl : l.castSucc=k.succ := by
    apply Fin.ext
    rfl
  have hw : coordWeight N k.succ=1 := by
    unfold coordWeight
    simp only [Fin.val_succ]
    rw [if_neg (by omega)]
  unfold lineNeumann
  rw [hw,inv_one,one_mul]
  have he (a : Fin N) :
      lineIncidence k.succ a =
        (if a=k then (1:ℝ) else 0)-(if a=l then (1:ℝ) else 0) := by
    have h1 : k.succ=a.succ ↔ a=k := by
      constructor
      · intro h
        apply Fin.ext
        have hh := congrArg Fin.val h
        simp only [Fin.val_succ] at hh
        omega
      · rintro rfl
        rfl
    have h2 : k.succ=a.castSucc ↔ a=l := by
      rw [← hl]
      constructor
      · intro h
        apply Fin.ext
        exact (congrArg Fin.val h).symm
      · rintro rfl
        rfl
    simp only [lineIncidence,h1,h2]
  simp_rw [he,sub_mul,Finset.sum_sub_distrib]
  have hsingle (a : Fin N) :
      (∑ b : Fin N, (if b=a then (1:ℝ) else 0)*lineDifference f b) =
      lineDifference f a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [hsingle,hsingle]

/-- Pure horizontal differences inside the rectangle are values of the
directional Neumann operator, not a second derivative with new boundary
conditions. -/
theorem horizontal_secondDifference_eq (U : Rect) (φ : Vertex U → ℝ)
    (k : Fin U.m) (hk : k.val+1<U.m) (j : Fin (U.n+1)) :
    gradient U φ (Sum.inl (k,j)) -
      gradient U φ (Sum.inl (⟨k.val+1,hk⟩,j)) =
        horizontalNeumann U φ (k.succ,j) := by
  simpa only [horizontalNeumann,lineDifference,gradient_h] using
    (lineNeumann_interior (fun i => φ (i,j)) k hk).symm

theorem vertical_secondDifference_eq (U : Rect) (φ : Vertex U → ℝ)
    (i : Fin (U.m+1)) (k : Fin U.n) (hk : k.val+1<U.n) :
    gradient U φ (Sum.inr (i,k)) -
      gradient U φ (Sum.inr (i,⟨k.val+1,hk⟩)) =
        verticalNeumann U φ (i,k.succ) := by
  simpa only [verticalNeumann,lineDifference,gradient_v] using
    (lineNeumann_interior (fun j => φ (i,j)) k hk).symm

/-- The exact weighted Hessian estimate for each pure term and the mixed
term, retaining the original Neumann right-hand side. -/
theorem cellNeumann_directional_sq_bounds (U : Rect) (φ f : Vertex U → ℝ)
    (hsolve : cellNeumann U φ=f) :
    vertexInner U (horizontalNeumann U φ) (horizontalNeumann U φ) ≤ vertexInner U f f ∧
    vertexInner U (verticalNeumann U φ) (verticalNeumann U φ) ≤ vertexInner U f f ∧
    2*((area U)⁻¹*∑ z : Face U,(mixedCellDifference U φ z)^2) ≤ vertexInner U f f := by
  have h := cellNeumann_hessian_energy U φ
  rw [hsolve] at h
  have hm : 0 ≤ (area U)⁻¹*∑ z : Face U,(mixedCellDifference U φ z)^2 :=
    mul_nonneg (inv_nonneg.mpr (area_pos U).le) (Finset.sum_nonneg fun z _ => sq_nonneg _)
  exact ⟨by linarith only [h,hm,weighted_vertex_self_nonneg U (verticalNeumann U φ)],
    by linarith only [h,hm,weighted_vertex_self_nonneg U (horizontalNeumann U φ)],
    cellNeumann_mixed_sq_le U f φ hsolve⟩


end
end SquareIce.CellGrid.Rect
