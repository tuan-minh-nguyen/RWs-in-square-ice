import SquareIce.Analysis.O3RectPartition
import SquareIce.InfiniteVolume.FluxGluingResidual

/-!
# Boundary flux comparison for the actual tiled square

For the contraction, only the area-weighted sum of the squared
mean-flux discrepancies is required. The discrepancy vanishes on
every transverse interior edge. The total transverse boundary weight
in either direction on a side-r square is r, compared with total
weight r^2. Cauchy-Schwarz and the stream operator norm estimate
therefore give the needed summed comparison directly, without
introducing enlarged cells or a bounded-overlap estimate.
-/

namespace SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.FiniteCell.Grid
noncomputable section

private theorem endpoint_weight_sum {r : ℕ} (hr : 0<r) :
    (∑ j : Fin (r+1), if j.val=0 ∨ j.val=r then coordWeight r j else 0) = 1 := by
  classical
  let t : Fin (r+1) := ⟨r,Nat.lt_succ_self r⟩
  have ht : t≠0 := by
    intro h
    have hv := congrArg Fin.val h
    exact hr.ne' hv
  have he (j : Fin (r+1)) :
      (if j.val=0 ∨ j.val=r then coordWeight r j else 0) =
        (if j=0 then (1:ℝ)/2 else 0)+(if j=t then (1:ℝ)/2 else 0) := by
    have h0 : j.val=0 ↔ j=0 := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    have h1 : j.val=r ↔ j=t := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    by_cases h : j=0
    · subst j
      simp [coordWeight,Ne.symm ht]
    · by_cases h' : j=t
      · subst j
        simp [coordWeight,t,ht]
      · have hv0 : j.val≠0 := fun hv => h (h0.mp hv)
        have hv1 : j.val≠r := fun hv => h' (h1.mp hv)
        simp [hv0,hv1,h,h']
  simp_rw [he,Finset.sum_add_distrib]
  simp
  norm_num

private theorem weighted_sum_sq_le {ι : Type*} [Fintype ι]
    (a f : ι → ℝ) (ha : ∀ i,0≤a i) :
    (∑ i,a i*f i)^2 ≤ (∑ i,a i)*(∑ i,a i*(f i)^2) := by
  let u : ι → ℝ := fun i => Real.sqrt (a i)
  let v : ι → ℝ := fun i => Real.sqrt (a i)*f i
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) u v
  have huv (i : ι) : u i*v i=a i*f i := by
    dsimp [u,v]
    rw [← mul_assoc,← pow_two,Real.sq_sqrt (ha i)]
  have hu (i : ι) : (u i)^2=a i := Real.sq_sqrt (ha i)
  have hv (i : ι) : (v i)^2=a i*(f i)^2 := by
    dsimp [v]
    rw [mul_pow,Real.sq_sqrt (ha i)]
  simpa only [huv,hu,hv] using h

/-- The mean of a component supported on the transverse boundary
has the additional factor r^{-1} in its squared norm estimate. -/
private theorem boundary_array_mean_sq_le {r : ℕ} (hr : 0<r)
    (f : Fin r × Fin (r+1) → ℝ)
    (hf : ∀ i j, j.val≠0 → j.val≠r → f (i,j)=0) :
    (((r:ℝ)*(r:ℝ))⁻¹*∑ e : Fin r × Fin (r+1),coordWeight r e.2*f e)^2 ≤
      (r:ℝ)⁻¹*(((r:ℝ)*(r:ℝ))⁻¹*
        ∑ e : Fin r × Fin (r+1),coordWeight r e.2*(f e)^2) := by
  let a : Fin r × Fin (r+1) → ℝ := fun e =>
    if e.2.val=0 ∨ e.2.val=r then coordWeight r e.2 else 0
  have ha (e : Fin r × Fin (r+1)) : 0≤a e := by
    unfold a
    split
    · exact (coordWeight_pos _).le
    · exact le_refl _
  have hsum : ∑ e,a e=(r:ℝ) := by
    unfold a
    rw [Fintype.sum_prod_type]
    simp only [endpoint_weight_sum hr,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
  have he (e : Fin r × Fin (r+1)) :
      a e*f e=coordWeight r e.2*f e ∧
      a e*(f e)^2=coordWeight r e.2*(f e)^2 := by
    by_cases h : e.2.val=0 ∨ e.2.val=r
    · dsimp [a]
      rw [if_pos h]
      constructor <;> rfl
    · have hz := hf e.1 e.2 (fun h0 => h (Or.inl h0)) (fun h1 => h (Or.inr h1))
      have hz' : f e=0 := by simpa using hz
      simp [hz']
  have h := weighted_sum_sq_le a f ha
  have he1 (e : Fin r × Fin (r+1)) : a e*f e=coordWeight r e.2*f e := (he e).1
  have he2 (e : Fin r × Fin (r+1)) : a e*(f e)^2=coordWeight r e.2*(f e)^2 := (he e).2
  simp only [hsum,he1,he2] at h
  rw [mul_pow]
  have hr' : (r:ℝ)≠0 := Nat.cast_ne_zero.mpr hr.ne'
  calc
    _ ≤ (((r:ℝ)*(r:ℝ))⁻¹)^2*
        ((r:ℝ)*∑ e : Fin r × Fin (r+1),coordWeight r e.2*(f e)^2) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by field_simp [hr']

/-- The true weighted vector mean of a field supported on transverse
boundary edges. No pointwise size bound on the field is needed. -/
theorem datumMean_boundary_sq_le (r : ℕ) (hr : 0<r)
    (F : EdgeField (smallSquare r hr))
    (hH : ∀ i : Fin r, ∀ j : Fin (r+1), j.val≠0 → j.val≠r →
      F (Sum.inl (i,j))=0)
    (hV : ∀ i : Fin (r+1), ∀ j : Fin r, i.val≠0 → i.val≠r →
      F (Sum.inr (i,j))=0) :
    ‖datumMean (smallSquare r hr) F‖^2 ≤ (r:ℝ)⁻¹*‖F‖^2 := by
  let U := smallSquare r hr
  have h₀ := boundary_array_mean_sq_le hr (fun e => F (Sum.inl e)) hH
  have h₁ := boundary_array_mean_sq_le hr (fun e => F (Sum.inr (e.2,e.1)))
    (fun j i hi0 hi1 => hV i j hi0 hi1)
  have hH' : (edgeMean U F 0)^2 ≤
      (r:ℝ)⁻¹*((area U)⁻¹*horizontalEnergy U F) := by
    unfold edgeMean horizontalEnergy
    convert h₀ using 1 <;>
      simp only [area,U,smallSquare,partitionSquare,mul_assoc,pow_two] <;> rfl
  have hV' : (edgeMean U F 1)^2 ≤
      (r:ℝ)⁻¹*((area U)⁻¹*verticalEnergy U F) := by
    have ha : (∑ e : Fin r × Fin (r+1),coordWeight r e.2*F (Sum.inr (e.2,e.1))) =
        ∑ e : Fin (r+1) × Fin r,coordWeight r e.1*F (Sum.inr e) := by
      simp only [Fintype.sum_prod_type]
      exact Finset.sum_comm
    have hb : (∑ e : Fin r × Fin (r+1),coordWeight r e.2*(F (Sum.inr (e.2,e.1)))^2) =
        ∑ e : Fin (r+1) × Fin r,coordWeight r e.1*(F (Sum.inr e))^2 := by
      simp only [Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [ha,hb] at h₁
    unfold edgeMean verticalEnergy
    convert h₁ using 1 <;>
      simp only [area,U,smallSquare,partitionSquare,mul_assoc,pow_two] <;> rfl
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,norm_sq_eq_unnormalizedEnergy,
    unnormalizedEnergy_eq,mul_add,mul_add]
  change (‖edgeMean U F 0‖)^2+(‖edgeMean U F 1‖)^2 ≤ _
  simp only [Real.norm_eq_abs,sq_abs]
  exact add_le_add hH' hV'

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

private theorem tileVertexIndex_interior {a : Fin N} {i : Fin (r+1)}
    (hi0 : i.val≠0) (hir : i.val≠r) :
    (tileVertexIndex a i).val≠0 ∧ (tileVertexIndex a i).val≠N*r := by
  have hi : i.val<r := by have h := i.isLt; omega
  have h := Nat.mul_le_mul_right r (Nat.succ_le_of_lt a.isLt)
  rw [Nat.succ_eq_add_one,Nat.add_mul,one_mul] at h
  change a.val*r+i.val≠0 ∧ a.val*r+i.val≠N*r
  omega

private theorem tileIndex_at_vertex {a : Fin N} {i : Fin (r+1)}
    (hi : i.val<r) (hg : (tileVertexIndex a i).val<N*r) :
    tileIndex a (⟨i.val,hi⟩:Fin r)=⟨(tileVertexIndex a i).val,hg⟩ := by
  apply Fin.ext
  rfl

private theorem tileIndex_before_vertex {a : Fin N} {i : Fin (r+1)}
    (hi0 : i.val≠0) (hi : i.val-1<r)
    (hg : (tileVertexIndex a i).val-1<N*r) :
    tileIndex a (⟨i.val-1,hi⟩:Fin r)=⟨(tileVertexIndex a i).val-1,hg⟩ := by
  apply Fin.ext
  change a.val*r+(i.val-1)=a.val*r+i.val-1
  omega

private theorem tile_faceA (q : Fin N × Fin N)
    (F : EdgeField (largeSquare N r hN hr)) (z : Face (smallSquare r hr)) :
    faceA (smallSquare r hr) (restrictTileEdge N r hN hr q F) z =
      faceA (largeSquare N r hN hr) F (tileFace N r hN hr q z) := by
  simp only [faceA,restrictTileEdge,tileEdge,tileFace]
  erw [tileVertexIndex_castSucc,tileVertexIndex_succ]
  rfl

private theorem tile_faceB (q : Fin N × Fin N)
    (F : EdgeField (largeSquare N r hN hr)) (z : Face (smallSquare r hr)) :
    faceB (smallSquare r hr) (restrictTileEdge N r hN hr q F) z =
      faceB (largeSquare N r hN hr) F (tileFace N r hN hr q z) := by
  simp only [faceB,restrictTileEdge,tileEdge,tileFace]
  erw [tileVertexIndex_castSucc,tileVertexIndex_succ]
  rfl

/-- The two incident faces of an interior horizontal tile edge coincide
with the two incident faces of the global edge. -/
theorem restrictTile_stream_horizontal_interior
    (q : Fin N × Fin N) (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr))
    (i : Fin r) (j : Fin (r+1)) (hj0 : j.val≠0) (hjr : j.val≠r) :
    restrictTileEdge N r hN hr q (streamOperator (largeSquare N r hN hr) g F)
      (Sum.inl (i,j)) =
    streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
      (restrictTileEdge N r hN hr q F) (Sum.inl (i,j)) := by
  have hh := tileVertexIndex_interior N r (a:=q.2) hj0 hjr
  have hj : j.val<r := by have h := j.isLt; omega
  have hg' : (tileVertexIndex q.2 j).val<N*r := by
    have h := (tileVertexIndex q.2 j).isLt
    omega
  have hprev : j.val-1<r := by omega
  have hgprev : (tileVertexIndex q.2 j).val-1<N*r := by omega
  have ha := tileIndex_at_vertex N r (a:=q.2) (i:=j) hj hg'
  have hb := tileIndex_before_vertex N r (a:=q.2) (i:=j) hj0 hprev hgprev
  change streamOperator (largeSquare N r hN hr) g F
      (Sum.inl (tileIndex q.1 i,tileVertexIndex q.2 j)) = _
  rw [streamOperator_horizontal_interior _ _ _ _ hh.1 hh.2,
    streamOperator_horizontal_interior _ _ _ _ hj0 hjr]
  simp only [tile_faceB,restrictTileFace,tileFace]
  erw [← ha,← hb]
  rfl

/-- The corresponding vertical interior identity. -/
theorem restrictTile_stream_vertical_interior
    (q : Fin N × Fin N) (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr))
    (i : Fin (r+1)) (j : Fin r) (hi0 : i.val≠0) (hir : i.val≠r) :
    restrictTileEdge N r hN hr q (streamOperator (largeSquare N r hN hr) g F)
      (Sum.inr (i,j)) =
    streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
      (restrictTileEdge N r hN hr q F) (Sum.inr (i,j)) := by
  have hh := tileVertexIndex_interior N r (a:=q.1) hi0 hir
  have hi : i.val<r := by have h := i.isLt; omega
  have hg' : (tileVertexIndex q.1 i).val<N*r := by
    have h := (tileVertexIndex q.1 i).isLt
    omega
  have hprev : i.val-1<r := by omega
  have hgprev : (tileVertexIndex q.1 i).val-1<N*r := by omega
  have ha := tileIndex_at_vertex N r (a:=q.1) (i:=i) hi hg'
  have hb := tileIndex_before_vertex N r (a:=q.1) (i:=i) hi0 hprev hgprev
  change streamOperator (largeSquare N r hN hr) g F
      (Sum.inr (tileVertexIndex q.1 i,tileIndex q.2 j)) = _
  rw [streamOperator_vertical_interior _ _ _ _ hh.1 hh.2,
    streamOperator_vertical_interior _ _ _ _ hi0 hir]
  simp only [tile_faceA,restrictTileFace,tileFace]
  erw [← ha,← hb]
  rfl

/-- Summed boundary-flux comparison, with the same `r⁻¹` decay as
the summed consequence of `celbd`. The symmetric flux cancels in the
difference of the two fluxes, so only the skew part occurs here. Exact
`sum_tileNormSq` bookkeeping replaces the bounded-overlap sum over the
enlarged carriers `Q+`; no per-tile `Q+` estimate is asserted. Under
`0 < ν ≤ s`, multiplication by `s⁻¹` and the elementary inequality
`s⁻¹H² ≤ ν(1 + H/ν)²` give the manuscript's normalized coefficient. -/
theorem sum_tileStream_mean_discrepancy_sq_le
    (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr))
    {H : ℝ} (hH : 0≤H) (hg : ∀ z, |g z|≤H) :
    (∑ q : Fin N × Fin N,tileMass N r hN hr*
      ‖datumMean (smallSquare r hr)
        (restrictTileEdge N r hN hr q (streamOperator (largeSquare N r hN hr) g F)-
         streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
           (restrictTileEdge N r hN hr q F))‖^2) ≤
      16*(r:ℝ)⁻¹*H^2*‖F‖^2 := by
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let A := fun q => restrictTileEdge N r hN hr q (streamOperator U g F)
  let B := fun q => streamOperator Q (restrictTileFace N r hN hr q g)
    (restrictTileEdge N r hN hr q F)
  have hbd (q : Fin N × Fin N) :
      ‖datumMean Q (A q-B q)‖^2≤(r:ℝ)⁻¹*‖A q-B q‖^2 := by
    apply datumMean_boundary_sq_le r hr
    · intro i j h0 hr'
      change A q (Sum.inl (i,j))-B q (Sum.inl (i,j))=0
      exact sub_eq_zero.mpr (restrictTile_stream_horizontal_interior N r hN hr q g F i j h0 hr')
    · intro i j h0 hr'
      change A q (Sum.inr (i,j))-B q (Sum.inr (i,j))=0
      exact sub_eq_zero.mpr (restrictTile_stream_vertical_interior N r hN hr q g F i j h0 hr')
  have hdiff (q : Fin N × Fin N) : ‖A q-B q‖^2≤2*(‖A q‖^2+‖B q‖^2) := by
    have ht := (sq_le_sq₀ (norm_nonneg (A q-B q))
      (add_nonneg (norm_nonneg (A q)) (norm_nonneg (B q)))).mpr (norm_sub_le _ _)
    nlinarith only [ht,sq_nonneg (‖A q‖-‖B q‖)]
  have hbig : (∑ q,tileMass N r hN hr*‖A q‖^2)≤4*H^2*‖F‖^2 := by
    change (∑ q,tileMass N r hN hr*
      ‖restrictTileEdge N r hN hr q (streamOperator U g F)‖^2)≤_
    rw [sum_tileNormSq N r hN hr]
    have h := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤2*H*‖F‖)).mpr
      (streamOperator_norm_apply_le U g F hg)
    nlinarith only [h]
  have hsmall (q : Fin N × Fin N) :
      ‖B q‖^2≤4*H^2*‖restrictTileEdge N r hN hr q F‖^2 := by
    have h := streamOperator_norm_apply_le Q (restrictTileFace N r hN hr q g)
      (restrictTileEdge N r hN hr q F) (fun z => hg (tileFace N r hN hr q z))
    have ht := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤
      2*H*‖restrictTileEdge N r hN hr q F‖)).mpr h
    change ‖B q‖^2≤_ at ht
    nlinarith only [ht]
  have hsmallSum : (∑ q,tileMass N r hN hr*‖B q‖^2)≤4*H^2*‖F‖^2 := by
    calc
      _ ≤ ∑ q,tileMass N r hN hr*(4*H^2*‖restrictTileEdge N r hN hr q F‖^2) :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hsmall q)
          (tileMass_nonneg N r hN hr)
      _ = _ := by
        have he (q : Fin N × Fin N) :
            tileMass N r hN hr*(4*H^2*‖restrictTileEdge N r hN hr q F‖^2) =
            4*H^2*(tileMass N r hN hr*‖restrictTileEdge N r hN hr q F‖^2) := by ring
        simp_rw [he,← Finset.mul_sum]
        rw [Finset.mul_sum,sum_tileNormSq N r hN hr]
  have hr0 : 0≤(r:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  change (∑ q,tileMass N r hN hr*‖datumMean Q (A q-B q)‖^2)≤_
  calc
    _ ≤ ∑ q,tileMass N r hN hr*((r:ℝ)⁻¹*(2*(‖A q‖^2+‖B q‖^2))) :=
      Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
        ((hbd q).trans (mul_le_mul_of_nonneg_left (hdiff q) hr0))
        (tileMass_nonneg N r hN hr)
    _ = (2*(r:ℝ)⁻¹)*((∑ q,tileMass N r hN hr*‖A q‖^2)+
        ∑ q,tileMass N r hN hr*‖B q‖^2) := by
      simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro q _ <;> ring
    _ ≤ _ := by
      calc
        _ ≤ (2*(r:ℝ)⁻¹)*(4*H^2*‖F‖^2+4*H^2*‖F‖^2) :=
          mul_le_mul_of_nonneg_left (add_le_add hbig hsmallSum) (by positivity)
        _ = _ := by ring

end
end SquareIce.CellGrid.Rect
