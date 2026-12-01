import SquareIce.Analysis.CellDualityGrid

/-!
# Exact square partition and restriction

Every face has one owner. A transverse edge on a partition line has
two local copies with weight one half. At an intersection of partition
lines the four vertex copies have weight one quarter. The following
identities are for the actual CellGrid fields and do not identify the
distinct copies of a cellwise constant field.
-/

namespace SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

def partitionSquare (n : ℕ) (hn : 0 < n) : Rect := ⟨n,n,hn,hn⟩

def tileIndex {N r : ℕ} (a : Fin N) (i : Fin r) : Fin (N*r) :=
  ⟨a.val*r+i.val, by
    calc
      a.val*r+i.val < a.val*r+r := Nat.add_lt_add_left i.isLt _
      _ = (a.val+1)*r := by rw [Nat.add_mul,one_mul]
      _ ≤ N*r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt a.isLt)⟩

def tileVertexIndex {N r : ℕ} (a : Fin N) (i : Fin (r+1)) :
    Fin (N*r+1) :=
  ⟨a.val*r+i.val, by
    have hi : i.val ≤ r := Nat.le_of_lt_succ i.isLt
    have h : a.val*r+i.val ≤ N*r := by
      calc
        _ ≤ a.val*r+r := Nat.add_le_add_left hi _
        _ = (a.val+1)*r := by rw [Nat.add_mul,one_mul]
        _ ≤ N*r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt a.isLt)
    exact Nat.lt_succ_of_le h⟩

@[simp] theorem tileVertexIndex_castSucc {N r : ℕ} (a : Fin N) (i : Fin r) :
    tileVertexIndex a i.castSucc = (tileIndex a i).castSucc := by
  apply Fin.ext
  rfl

@[simp] theorem tileVertexIndex_succ {N r : ℕ} (a : Fin N) (i : Fin r) :
    tileVertexIndex a i.succ = (tileIndex a i).succ := by
  apply Fin.ext
  change a.val*r+(i.val+1)=a.val*r+i.val+1
  omega

private theorem sum_tile_nat (N r : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ Finset.range N, ∑ i ∈ Finset.range r, f (a*r+i)) =
      ∑ i ∈ Finset.range (N*r), f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,Nat.succ_mul,Finset.sum_range_add]

/-- Each ordinary interval index has exactly one copy. -/
theorem sum_tileIndex {N r : ℕ} (f : Fin (N*r) → ℝ) :
    (∑ a : Fin N, ∑ i : Fin r, f (tileIndex a i)) = ∑ i : Fin (N*r), f i := by
  let F : ℕ → ℝ := fun k => if h:k<N*r then f ⟨k,h⟩ else 0
  let G : ℕ → ℝ := fun a => ∑ i ∈ Finset.range r, F (a*r+i)
  have hlocal (a : Fin N) : (∑ i : Fin r, f (tileIndex a i))=G a.val := by
    unfold G
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i<r := Finset.mem_range.mp hi
    have hh := (tileIndex a (⟨i,hi'⟩:Fin r)).isLt
    change a.val*r+i<N*r at hh
    simp only [hi',dite_true,F,hh,tileIndex]
  simp_rw [hlocal]
  rw [Fin.sum_univ_eq_sum_range G,show (∑ a ∈ Finset.range N,G a)=
      ∑ a ∈ Finset.range N,∑ i ∈ Finset.range r,F (a*r+i) from rfl,
    sum_tile_nat,← Fin.sum_univ_eq_sum_range F]
  apply Finset.sum_congr rfl
  intro i _
  simp [F,i.isLt]

/-- The exact trapezoidal identity: adjacent cells share their endpoint
weights, rather than assigning a full weight to both endpoints. -/
theorem sum_tileVertexIndex {N r : ℕ} (hN : 0<N) (hr : 0<r)
    (f : Fin (N*r+1) → ℝ) :
    (∑ a : Fin N, ∑ i : Fin (r+1), coordWeight r i*f (tileVertexIndex a i)) =
      ∑ i : Fin (N*r+1),coordWeight (N*r) i*f i := by
  calc
    _ = ∑ a : Fin N, ∑ i : Fin r,
        (f (tileVertexIndex a i.castSucc)+f (tileVertexIndex a i.succ))/2 := by
      apply Finset.sum_congr rfl
      intro a _
      exact (sum_adjacent_average_fin hr (fun i => f (tileVertexIndex a i))).symm
    _ = ∑ a : Fin N, ∑ i : Fin r,
        (f (tileIndex a i).castSucc+f (tileIndex a i).succ)/2 := by
      simp only [tileVertexIndex_castSucc,tileVertexIndex_succ]
    _ = ∑ i : Fin (N*r),(f i.castSucc+f i.succ)/2 :=
      sum_tileIndex (fun i => (f i.castSucc+f i.succ)/2)
    _ = _ := sum_adjacent_average_fin (Nat.mul_pos hN hr) f

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

abbrev smallSquare := partitionSquare r hr
abbrev largeSquare := partitionSquare (N*r) (Nat.mul_pos hN hr)

def tileVertex (q : Fin N × Fin N) :
    Vertex (smallSquare r hr) → Vertex (largeSquare N r hN hr) :=
  fun x => (tileVertexIndex q.1 x.1,tileVertexIndex q.2 x.2)

def tileFace (q : Fin N × Fin N) :
    Face (smallSquare r hr) → Face (largeSquare N r hN hr) :=
  fun x => (tileIndex q.1 x.1,tileIndex q.2 x.2)

def tileEdge (q : Fin N × Fin N) :
    Edge (smallSquare r hr) → Edge (largeSquare N r hN hr)
  | Sum.inl e => Sum.inl (tileIndex q.1 e.1,tileVertexIndex q.2 e.2)
  | Sum.inr e => Sum.inr (tileVertexIndex q.1 e.1,tileIndex q.2 e.2)

def restrictTileVertex (q : Fin N × Fin N)
    (f : Vertex (largeSquare N r hN hr) → ℝ) : Vertex (smallSquare r hr) → ℝ :=
  fun x => f (tileVertex N r hN hr q x)

def restrictTileFace (q : Fin N × Fin N)
    (g : Face (largeSquare N r hN hr) → ℝ) : Face (smallSquare r hr) → ℝ :=
  fun x => g (tileFace N r hN hr q x)

def restrictTileEdge (q : Fin N × Fin N)
    (F : EdgeField (largeSquare N r hN hr)) : EdgeField (smallSquare r hr) :=
  fun e => F (tileEdge N r hN hr q e)

theorem restrictTile_gradient (q : Fin N × Fin N)
    (f : Vertex (largeSquare N r hN hr) → ℝ) :
    restrictTileEdge N r hN hr q (gradient (largeSquare N r hN hr) f) =
      gradient (smallSquare r hr) (restrictTileVertex N r hN hr q f) := by
  funext e
  cases e <;> simp [restrictTileEdge,tileEdge,restrictTileVertex,tileVertex,
    gradient_h,gradient_v]

/-- Ordinary two-dimensional face sum, by successive one-dimensional
decompositions. -/
theorem sum_tileFace (f : Face (largeSquare N r hN hr) → ℝ) :
    (∑ q : Fin N × Fin N, ∑ z : Face (smallSquare r hr),
      f (tileFace N r hN hr q z)) =
      ∑ z : Face (largeSquare N r hN hr), f z := by
  simp only [Face,smallSquare,largeSquare,partitionSquare,Fintype.sum_prod_type,
    tileFace]
  calc
    _ = ∑ a : Fin N, ∑ i : Fin r, ∑ b : Fin N, ∑ j : Fin r,
        f (tileIndex a i,tileIndex b j) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ a : Fin N, ∑ i : Fin r, ∑ j : Fin (N*r),
        f (tileIndex a i,j) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      exact sum_tileIndex (fun j => f (tileIndex a i,j))
    _ = _ := sum_tileIndex (fun i => ∑ j : Fin (N*r), f (i,j))

/-- Horizontal edge sums use the ordinary partition in the horizontal
direction and the trapezoidal partition in the vertical direction. -/
theorem sum_tileHorizontal (f : HEdge (largeSquare N r hN hr) → ℝ) :
    (∑ q : Fin N × Fin N, ∑ e : HEdge (smallSquare r hr),
      coordWeight r e.2 * f (tileIndex q.1 e.1,tileVertexIndex q.2 e.2)) =
      ∑ e : HEdge (largeSquare N r hN hr), coordWeight (N*r) e.2*f e := by
  simp only [HEdge,smallSquare,largeSquare,partitionSquare,Fintype.sum_prod_type]
  calc
    _ = ∑ a : Fin N, ∑ i : Fin r, ∑ b : Fin N, ∑ j : Fin (r+1),
        coordWeight r j*f (tileIndex a i,tileVertexIndex b j) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ a : Fin N, ∑ i : Fin r, ∑ j : Fin (N*r+1),
        coordWeight (N*r) j*f (tileIndex a i,j) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      exact sum_tileVertexIndex hN hr (fun j => f (tileIndex a i,j))
    _ = _ := sum_tileIndex (fun i => ∑ j : Fin (N*r+1),coordWeight (N*r) j*f (i,j))

theorem sum_tileVertical (f : VEdge (largeSquare N r hN hr) → ℝ) :
    (∑ q : Fin N × Fin N, ∑ e : VEdge (smallSquare r hr),
      coordWeight r e.1*f (tileVertexIndex q.1 e.1,tileIndex q.2 e.2)) =
      ∑ e : VEdge (largeSquare N r hN hr), coordWeight (N*r) e.1*f e := by
  simp only [VEdge,smallSquare,largeSquare,partitionSquare,Fintype.sum_prod_type]
  calc
    _ = ∑ a : Fin N, ∑ i : Fin (r+1), ∑ b : Fin N, ∑ j : Fin r,
        coordWeight r i*f (tileVertexIndex a i,tileIndex b j) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ a : Fin N, ∑ i : Fin (r+1), coordWeight r i*
        ∑ j : Fin (N*r), f (tileVertexIndex a i,j) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      exact sum_tileIndex (fun j => coordWeight r i*f (tileVertexIndex a i,j))
    _ = _ := by
      rw [sum_tileVertexIndex hN hr]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]

/-- Exact weighted vertex sum, retaining corner multiplicities. -/
theorem sum_tileVertex (f : Vertex (largeSquare N r hN hr) → ℝ) :
    (∑ q : Fin N × Fin N, ∑ x : Vertex (smallSquare r hr),
      vertexWeight (smallSquare r hr) x*f (tileVertex N r hN hr q x)) =
      ∑ x : Vertex (largeSquare N r hN hr),
        vertexWeight (largeSquare N r hN hr) x*f x := by
  simp only [Vertex,smallSquare,largeSquare,partitionSquare,Fintype.sum_prod_type,
    vertexWeight,tileVertex]
  calc
    _ = ∑ a : Fin N, ∑ i : Fin (r+1), ∑ b : Fin N, ∑ j : Fin (r+1),
        coordWeight r i*coordWeight r j*f (tileVertexIndex a i,tileVertexIndex b j) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ a : Fin N, ∑ i : Fin (r+1), coordWeight r i*
        ∑ j : Fin (N*r+1), coordWeight (N*r) j*f (tileVertexIndex a i,j) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_assoc,← Finset.mul_sum]
      rw [sum_tileVertexIndex hN hr]
    _ = _ := by
      rw [sum_tileVertexIndex hN hr]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.mul_sum,mul_assoc]

theorem sum_tileEdge (f : Edge (largeSquare N r hN hr) → ℝ) :
    (∑ q : Fin N × Fin N, ∑ e : Edge (smallSquare r hr),
      edgeWeight (smallSquare r hr) e*f (tileEdge N r hN hr q e)) =
      ∑ e : Edge (largeSquare N r hN hr), edgeWeight (largeSquare N r hN hr) e*f e := by
  simp only [Edge,Fintype.sum_sum_type,edgeWeight,tileEdge,Finset.sum_add_distrib]
  rw [sum_tileHorizontal N r hN hr (fun e => f (Sum.inl e)),
    sum_tileVertical N r hN hr (fun e => f (Sum.inr e))]

def tileMass : ℝ := area (smallSquare r hr)/area (largeSquare N r hN hr)

theorem tileMass_nonneg : 0≤tileMass N r hN hr :=
  div_nonneg (area_pos _).le (area_pos _).le

/-- Weighted restrictions are an isometry into the product of the local
edge spaces. Local copies, not a glued piecewise constant field, are used. -/
theorem sum_tileInner (F G : EdgeField (largeSquare N r hN hr)) :
    (∑ q : Fin N × Fin N, tileMass N r hN hr *
      inner ℝ (restrictTileEdge N r hN hr q F) (restrictTileEdge N r hN hr q G)) =
      inner ℝ F G := by
  simp only [inner_eq_edgeInner,edgeInner]
  have hm : tileMass N r hN hr*(area (smallSquare r hr))⁻¹ =
      (area (largeSquare N r hN hr))⁻¹ := by
    unfold tileMass
    field_simp [area_ne_zero (smallSquare r hr),area_ne_zero (largeSquare N r hN hr)]
  simp only [← mul_assoc,hm,← Finset.mul_sum]
  simp only [restrictTileEdge]
  have h := sum_tileEdge N r hN hr (fun e => F e*G e)
  simpa only [mul_assoc] using congrArg (fun x : ℝ => (area (largeSquare N r hN hr))⁻¹*x) h

theorem sum_tileNormSq (F : EdgeField (largeSquare N r hN hr)) :
    (∑ q : Fin N × Fin N, tileMass N r hN hr*‖restrictTileEdge N r hN hr q F‖^2) =
      ‖F‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using sum_tileInner N r hN hr F F

theorem sum_tileVertexInner (f g : Vertex (largeSquare N r hN hr) → ℝ) :
    (∑ q : Fin N × Fin N,tileMass N r hN hr*
      vertexInner (smallSquare r hr) (restrictTileVertex N r hN hr q f)
        (restrictTileVertex N r hN hr q g)) =
      vertexInner (largeSquare N r hN hr) f g := by
  unfold vertexInner
  have hm : tileMass N r hN hr*(area (smallSquare r hr))⁻¹ =
      (area (largeSquare N r hN hr))⁻¹ := by
    unfold tileMass
    field_simp [area_ne_zero (smallSquare r hr),area_ne_zero (largeSquare N r hN hr)]
  simp only [← mul_assoc,hm,← Finset.mul_sum,restrictTileVertex]
  have h := sum_tileVertex N r hN hr (fun x => f x*g x)
  simpa only [mul_assoc] using congrArg (fun x : ℝ => (area (largeSquare N r hN hr))⁻¹*x) h

/-- The plaquette stream form decomposes by the unique owner of each
face, with the actual local face averages. -/
theorem sum_tileStreamForm (g : Face (largeSquare N r hN hr) → ℝ)
    (F G : EdgeField (largeSquare N r hN hr)) :
    (∑ q : Fin N × Fin N, tileMass N r hN hr*
      streamForm (smallSquare r hr) (restrictTileFace N r hN hr q g)
        (restrictTileEdge N r hN hr q F) (restrictTileEdge N r hN hr q G)) =
      streamForm (largeSquare N r hN hr) g F G := by
  unfold streamForm
  have hm : tileMass N r hN hr*(-(2/area (smallSquare r hr))) =
      -(2/area (largeSquare N r hN hr)) := by
    unfold tileMass
    field_simp [area_ne_zero (smallSquare r hr),area_ne_zero (largeSquare N r hN hr)] <;> ring
  simp only [← mul_assoc,hm,← Finset.mul_sum]
  have hA (q : Fin N × Fin N) (A : EdgeField (largeSquare N r hN hr))
      (z : Face (smallSquare r hr)) :
      faceA (smallSquare r hr) (restrictTileEdge N r hN hr q A) z =
        faceA (largeSquare N r hN hr) A (tileFace N r hN hr q z) := by
    simp [faceA,restrictTileEdge,tileEdge,tileFace]
  have hB (q : Fin N × Fin N) (A : EdgeField (largeSquare N r hN hr))
      (z : Face (smallSquare r hr)) :
      faceB (smallSquare r hr) (restrictTileEdge N r hN hr q A) z =
        faceB (largeSquare N r hN hr) A (tileFace N r hN hr q z) := by
    simp [faceB,restrictTileEdge,tileEdge,tileFace]
  simp only [hA,hB,restrictTileFace]
  rw [sum_tileFace]

end
end SquareIce.CellGrid.Rect
