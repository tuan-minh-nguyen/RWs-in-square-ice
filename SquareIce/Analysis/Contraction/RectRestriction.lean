import SquareIce.Analysis.Contraction.RectPartition

/-!
# Restriction of the adjoint-harmonic equation

Zero extension of a Dirichlet test from a single cell vanishes in
every other cell, including on shared sides. Use the exact partition
pairing and the plaquette stream form, rather than assuming equality
of the two pointwise fluxes on a shared edge.
-/

namespace SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

private theorem tileVertexIndex_injective {N r : ℕ} (a : Fin N) :
    Function.Injective (tileVertexIndex (r:=r) a) := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  change a.val*r+i.val=a.val*r+j.val at he
  omega

private theorem tileVertexIndex_endpoint_of_ne {N r : ℕ}
    (a b : Fin N) (hab : a≠b) (i j : Fin (r+1))
    (h : tileVertexIndex a i=tileVertexIndex b j) :
    i.val=0 ∨ i.val=r := by
  have he := congrArg Fin.val h
  change a.val*r+i.val=b.val*r+j.val at he
  have hi : i.val≤r := Nat.le_of_lt_succ i.isLt
  have hj : j.val≤r := Nat.le_of_lt_succ j.isLt
  have hne : a.val≠b.val := fun e => hab (Fin.ext e)
  rcases lt_or_gt_of_ne hne with hl | hl
  · have hh := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hl)
    rw [Nat.succ_mul] at hh
    exact Or.inr (by omega)
  · have hh := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hl)
    rw [Nat.succ_mul] at hh
    exact Or.inl (by omega)

private theorem tileVertexIndex_endpoint_of_global {N r : ℕ}
    (a : Fin N) (i : Fin (r+1))
    (h : (tileVertexIndex a i).val=0 ∨ (tileVertexIndex a i).val=N*r) :
    i.val=0 ∨ i.val=r := by
  change a.val*r+i.val=0 ∨ a.val*r+i.val=N*r at h
  rcases h with h | h
  · exact Or.inl (by omega)
  · have hh := Nat.mul_le_mul_right r (Nat.succ_le_of_lt a.isLt)
    rw [Nat.succ_mul] at hh
    have hi := Nat.le_of_lt_succ i.isLt
    exact Or.inr (by omega)

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

theorem tileVertex_injective (q : Fin N × Fin N) :
    Function.Injective (tileVertex N r hN hr q) := by
  intro x y he
  apply Prod.ext
  · exact tileVertexIndex_injective q.1 (congrArg Prod.fst he)
  · exact tileVertexIndex_injective q.2 (congrArg Prod.snd he)

theorem tileVertex_boundary_of_shared (q q' : Fin N × Fin N)
    (hqq : q≠q') (x y : Vertex (smallSquare r hr))
    (he : tileVertex N r hN hr q x=tileVertex N r hN hr q' y) :
    onBoundary (smallSquare r hr) x := by
  by_cases h : q.1=q'.1
  · have h' : q.2≠q'.2 := fun hh => hqq (Prod.ext h hh)
    have hv := tileVertexIndex_endpoint_of_ne q.2 q'.2 h' x.2 y.2
      (congrArg Prod.snd he)
    rcases hv with hv | hv
    · exact Or.inr (Or.inr (Or.inl hv))
    · exact Or.inr (Or.inr (Or.inr hv))
  · have hv := tileVertexIndex_endpoint_of_ne q.1 q'.1 h x.1 y.1
      (congrArg Prod.fst he)
    rcases hv with hv | hv
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)

theorem tileVertex_boundary_of_global (q : Fin N × Fin N)
    (x : Vertex (smallSquare r hr))
    (hx : onBoundary (largeSquare N r hN hr) (tileVertex N r hN hr q x)) :
    onBoundary (smallSquare r hr) x := by
  change (tileVertexIndex q.1 x.1).val=0 ∨
    (tileVertexIndex q.1 x.1).val=N*r ∨
    (tileVertexIndex q.2 x.2).val=0 ∨
    (tileVertexIndex q.2 x.2).val=N*r at hx
  rcases hx with hx | hx | hx | hx
  · rcases tileVertexIndex_endpoint_of_global q.1 x.1 (Or.inl hx) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases tileVertexIndex_endpoint_of_global q.1 x.1 (Or.inr hx) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases tileVertexIndex_endpoint_of_global q.2 x.2 (Or.inl hx) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases tileVertexIndex_endpoint_of_global q.2 x.2 (Or.inr hx) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- Zero extension on the actual vertex set of the larger square. -/
def tileZeroExtension (q : Fin N × Fin N)
    (u : dirichlet (smallSquare r hr)) :
    Vertex (largeSquare N r hN hr) → ℝ := by
  classical
  exact fun y => if h : ∃ x, tileVertex N r hN hr q x=y
    then u.1 (Classical.choose h) else 0

theorem restrict_tileZeroExtension_self (q : Fin N × Fin N)
    (u : dirichlet (smallSquare r hr)) :
    restrictTileVertex N r hN hr q (tileZeroExtension N r hN hr q u)=u.1 := by
  classical
  funext x
  unfold restrictTileVertex tileZeroExtension
  let h : ∃ z, tileVertex N r hN hr q z=tileVertex N r hN hr q x := ⟨x,rfl⟩
  rw [dif_pos h]
  have he := tileVertex_injective N r hN hr q (Classical.choose_spec h)
  rw [he]

theorem restrict_tileZeroExtension_ne (q q' : Fin N × Fin N) (hqq : q≠q')
    (u : dirichlet (smallSquare r hr)) :
    restrictTileVertex N r hN hr q' (tileZeroExtension N r hN hr q u)=0 := by
  classical
  funext x
  unfold restrictTileVertex tileZeroExtension
  split
  · rename_i h
    exact u.2 _ (tileVertex_boundary_of_shared N r hN hr q q' hqq _ _
      (Classical.choose_spec h))
  · rfl

theorem tileZeroExtension_mem_dirichlet (q : Fin N × Fin N)
    (u : dirichlet (smallSquare r hr)) :
    tileZeroExtension N r hN hr q u ∈ dirichlet (largeSquare N r hN hr) := by
  classical
  intro x hx
  unfold tileZeroExtension
  split
  · rename_i h
    have he := Classical.choose_spec h
    exact u.2 _ (tileVertex_boundary_of_global N r hN hr q _ (he.symm ▸ hx))
  · rfl

end
end SquareIce.CellGrid.Rect

namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

/-- Exact partition identity for the adjoint form. Pointwise adjoint
fluxes on the boundary of a cell need not agree with the large-cell
adjoint flux. -/
theorem sum_tileAdjointPairing (ν : ℝ)
    (g : Face (largeSquare N r hN hr) → ℝ)
    (F G : EdgeField (largeSquare N r hN hr)) :
    (∑ q : Fin N × Fin N, tileMass N r hN hr*
      inner ℝ (restrictTileEdge N r hN hr q F)
        (adjointFlux ν (streamOperator (smallSquare r hr)
          (restrictTileFace N r hN hr q g)) (restrictTileEdge N r hN hr q G))) =
      inner ℝ F (adjointFlux ν (streamOperator (largeSquare N r hN hr) g) G) := by
  simp only [adjointFlux,streamOperator_adjoint,LinearMap.neg_apply,
    inner_add_right,inner_neg_right,real_inner_smul_right,streamOperator_inner]
  simp_rw [mul_add,mul_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  have he (q : Fin N × Fin N) :
      tileMass N r hN hr*(ν*inner ℝ (restrictTileEdge N r hN hr q F)
          (restrictTileEdge N r hN hr q G)) =
        ν*(tileMass N r hN hr*inner ℝ (restrictTileEdge N r hN hr q F)
          (restrictTileEdge N r hN hr q G)) := by ring
  simp_rw [he,← Finset.mul_sum]
  have hInner := sum_tileInner N r hN hr F G
  have hStream := sum_tileStreamForm N r hN hr g F G
  rw [← Finset.mul_sum] at hInner hStream
  rw [hInner,hStream]

/-- The literal restriction identity eq:cell.restriction.harmonicity.
The proof works for every zero-boundary local test, including cells
adjacent to the large-square boundary. -/
theorem restrictTile_adjointHarmonic (ν : ℝ)
    (g : Face (largeSquare N r hN hr) → ℝ)
    (w : Vertex (largeSquare N r hN hr) → ℝ)
    (hw : gradient (largeSquare N r hN hr) w ∈
      adjointHarmonic ν (streamOperator (largeSquare N r hN hr) g)
        (pot (largeSquare N r hN hr)) (potZero (largeSquare N r hN hr)))
    (q : Fin N × Fin N) :
    gradient (smallSquare r hr) (restrictTileVertex N r hN hr q w) ∈
      adjointHarmonic ν (streamOperator (smallSquare r hr)
        (restrictTileFace N r hN hr q g))
        (pot (smallSquare r hr)) (potZero (smallSquare r hr)) := by
  apply (mem_adjointHarmonic_dirichlet_iff _ _ _ _).mpr
  refine ⟨⟨restrictTileVertex N r hN hr q w,rfl⟩,?_⟩
  intro u
  classical
  let v : dirichlet (largeSquare N r hN hr) :=
    ⟨tileZeroExtension N r hN hr q u,tileZeroExtension_mem_dirichlet N r hN hr q u⟩
  have hv := ((mem_adjointHarmonic_dirichlet_iff _ _ _ _).mp hw).2 v
  have hsum := sum_tileAdjointPairing N r hN hr ν g
    (gradient (largeSquare N r hN hr) v.1) (gradient (largeSquare N r hN hr) w)
  rw [dirichletGradient_apply] at hv
  rw [hv] at hsum
  simp only [restrictTile_gradient] at hsum
  rw [Finset.sum_eq_single q] at hsum
  · rw [show restrictTileVertex N r hN hr q v.1=u.1 from
      restrict_tileZeroExtension_self N r hN hr q u] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left
      (div_ne_zero (area_ne_zero _) (area_ne_zero _))
  · intro q' _ hq'
    rw [show restrictTileVertex N r hN hr q' v.1=0 from
      restrict_tileZeroExtension_ne N r hN hr q q' (Ne.symm hq') u,
      map_zero,inner_zero_left,mul_zero]
  · simp

end
end SquareIce.FiniteCell.Grid
