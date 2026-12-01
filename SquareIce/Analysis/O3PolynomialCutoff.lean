import SquareIce.Analysis.O3SingleScaleContraction

/-!
# Explicit normalized cutoff on the actual square

The polynomial cutoff vanishes on the boundary. Interior support at
distance L/4 is not needed for the product test or the localization
comparison: zero boundary values suffice. Its normalized vertex mean
is exactly one, its maximum is at most four, and the first and second
difference bounds are independent of the side length.
-/

namespace SquareIce.CellGrid.Rect
open SquareIce.FiniteCell.Grid
open scoped BigOperators InnerProductSpace
noncomputable section

def cutoffBump (L x : ℝ) : ℝ := x*(L-x)/L^2

def cutoffMeanFactor (L : ℝ) : ℝ := (L^2-1)/(6*L^2)

private theorem sum_range_real_linear (n : ℕ) :
    (∑ i ∈ Finset.range n,(i:ℝ))=(n:ℝ)*((n:ℝ)-1)/2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ]
    ring

private theorem sum_range_real_square (n : ℕ) :
    (∑ i ∈ Finset.range n,(i:ℝ)^2)=(n:ℝ)*((n:ℝ)-1)*(2*(n:ℝ)-1)/6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ]
    ring

theorem cutoffBump_weighted_sum (L : ℕ) (hL : 0<L) :
    (∑ i : Fin (L+1),coordWeight L i*cutoffBump L i.val)=
      (L:ℝ)*cutoffMeanFactor L := by
  have he (i : Fin (L+1)) :
      coordWeight L i*cutoffBump L i.val=cutoffBump L i.val := by
    by_cases h : i.val=0 ∨ i.val=L
    · rcases h with h | h <;> simp [h,cutoffBump]
    · simp [coordWeight,h]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => cutoffBump (L:ℝ) (i:ℝ)) (L+1)]
  have hp (i : ℕ) :
      cutoffBump L i=( (L:ℝ)*(i:ℝ)-(i:ℝ)^2)/(L:ℝ)^2 := by
    unfold cutoffBump
    ring
  simp_rw [hp]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,
    sum_range_real_linear,sum_range_real_square,Nat.cast_add,Nat.cast_one]
  unfold cutoffMeanFactor
  field_simp [Nat.cast_ne_zero.mpr hL.ne']
  <;> ring

theorem cutoffMeanFactor_ge {L : ℝ} (hL : 2≤L) :
    1/8≤cutoffMeanFactor L := by
  have hL0 : 0<L := by linarith
  unfold cutoffMeanFactor
  apply (le_div_iff₀ (by positivity : 0<6*L^2)).mpr
  nlinarith only [mul_nonneg (by linarith : 0≤L-2) (by linarith : 0≤L+2)]

theorem cutoffBump_bounds {L x : ℝ} (hL : 0<L) (hx : 0≤x) (hxL : x≤L) :
    0≤cutoffBump L x ∧ cutoffBump L x≤1/4 := by
  unfold cutoffBump
  refine ⟨div_nonneg (mul_nonneg hx (sub_nonneg.mpr hxL)) (sq_nonneg _),?_⟩
  apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
  nlinarith only [sq_nonneg (2*x-L)]

/-- A real expression for the forward difference of the polynomial. -/
def cutoffSlope (L x : ℝ) : ℝ := (L-2*x-1)/L^2

theorem cutoffBump_succ_sub (L x : ℝ) :
    cutoffBump L (x+1)-cutoffBump L x=cutoffSlope L x := by
  unfold cutoffBump cutoffSlope
  ring

theorem abs_cutoffSlope_le {L x : ℝ} (hL : 0<L) (hx : 0≤x) (hxL : x+1≤L) :
    |cutoffSlope L x|≤L⁻¹ := by
  unfold cutoffSlope
  rw [abs_div,abs_of_nonneg (sq_nonneg L)]
  apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
  have he : L⁻¹*L^2=L := by field_simp [hL.ne'] <;> ring
  rw [he]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem abs_cutoffBump_sub_le {L x y R : ℝ} (hL : 0<L)
    (hx : 0≤x) (hxL : x≤L) (hy : 0≤y) (hyL : y≤L)
    (hR : 0≤R) (hxy : |x-y|≤R) :
    |cutoffBump L x-cutoffBump L y|≤R/L := by
  have he : cutoffBump L x-cutoffBump L y=(x-y)*(L-x-y)/L^2 := by
    unfold cutoffBump
    ring
  rw [he,abs_div,abs_mul,abs_of_nonneg (sq_nonneg L)]
  have h := abs_le.mpr (show -L≤L-x-y ∧ L-x-y≤L from ⟨by linarith,by linarith⟩)
  calc
    _ ≤ (R*L)/L^2 := div_le_div_of_nonneg_right
      (mul_le_mul hxy h (abs_nonneg _) hR) (sq_nonneg _)
    _ = _ := by field_simp [hL.ne'] <;> ring

theorem abs_cutoffSlope_sub_le {L x y R : ℝ} (hL : 0<L)
    (hxy : |x-y|≤R) :
    |cutoffSlope L x-cutoffSlope L y|≤2*R/L^2 := by
  have he : cutoffSlope L x-cutoffSlope L y=(-2)*(x-y)/L^2 := by
    unfold cutoffSlope
    ring
  rw [he,abs_div,abs_mul,abs_of_nonneg (sq_nonneg L)]
  norm_num
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (by norm_num))
    (sq_nonneg _)

def squareCutoff (L : ℕ) (hL : 0<L) : Vertex (partitionSquare L hL) → ℝ :=
  fun x => cutoffBump L x.1.val*cutoffBump L x.2.val/(cutoffMeanFactor L)^2

theorem squareCutoff_boundary (L : ℕ) (hL : 0<L)
    (x : Vertex (partitionSquare L hL)) (hx : onBoundary (partitionSquare L hL) x) :
    squareCutoff L hL x=0 := by
  change x.1.val=0 ∨ x.1.val=L ∨ x.2.val=0 ∨ x.2.val=L at hx
  rcases hx with hx|hx|hx|hx <;> simp [squareCutoff,cutoffBump,hx]

theorem squareCutoff_mean (L : ℕ) (hL : 0<L) (hL2 : 2≤L) :
    vertexMean (partitionSquare L hL) (squareCutoff L hL)=1 := by
  let c := cutoffMeanFactor (L:ℝ)
  have hL' : (2:ℝ)≤(L:ℝ) := by exact_mod_cast hL2
  have hc : 0<c := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/8) (cutoffMeanFactor_ge hL')
  have hL0 : (L:ℝ)≠0 := Nat.cast_ne_zero.mpr hL.ne'
  let b : Fin (L+1) → ℝ := fun i => coordWeight L i*cutoffBump L i.val
  have hb : (∑ i : Fin (L+1),b i)=(L:ℝ)*c := cutoffBump_weighted_sum L hL
  have hsum : (∑ i : Fin (L+1),∑ j : Fin (L+1),b i*b j)=
      ((L:ℝ)*c)^2 := by rw [← Finset.sum_mul_sum,hb,pow_two]
  unfold vertexMean vertexInner squareCutoff
  change ((L:ℝ)*(L:ℝ))⁻¹*
    (∑ x : Fin (L+1) × Fin (L+1),
      coordWeight L x.1*coordWeight L x.2*
        (cutoffBump L x.1.val*cutoffBump L x.2.val/c^2)*1)=1
  have he (x : Fin (L+1) × Fin (L+1)) :
      coordWeight L x.1*coordWeight L x.2*
        (cutoffBump L x.1.val*cutoffBump L x.2.val/c^2)*1 =
      (b x.1*b x.2)/c^2 := by dsimp [b]; ring
  simp_rw [he]
  rw [← Finset.sum_div,Fintype.sum_prod_type,hsum]
  field_simp [hL0,hc.ne'] <;> ring

theorem squareCutoff_bounds (L : ℕ) (hL : 0<L) (hL2 : 2≤L)
    (x : Vertex (partitionSquare L hL)) :
    0≤squareCutoff L hL x ∧ squareCutoff L hL x≤4 := by
  have hL0 : 0<(L:ℝ) := Nat.cast_pos.mpr hL
  have hL' : (2:ℝ)≤(L:ℝ) := by exact_mod_cast hL2
  have hx : (x.1.val:ℝ)≤(L:ℝ) := by exact_mod_cast Nat.le_of_lt_succ x.1.isLt
  have hy : (x.2.val:ℝ)≤(L:ℝ) := by exact_mod_cast Nat.le_of_lt_succ x.2.isLt
  have h1 := cutoffBump_bounds hL0 (Nat.cast_nonneg x.1.val) hx
  have h2 := cutoffBump_bounds hL0 (Nat.cast_nonneg x.2.val) hy
  have hc := cutoffMeanFactor_ge hL'
  have hc0 : 0<cutoffMeanFactor (L:ℝ) := by linarith
  have hc2 := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1/8) hc0.le).mpr hc
  unfold squareCutoff
  refine ⟨div_nonneg (mul_nonneg h1.1 h2.1) (sq_nonneg _),?_⟩
  apply (div_le_iff₀ (sq_pos_of_pos hc0)).mpr
  have hprod := mul_le_mul h1.2 h2.2 h2.1 (by norm_num : (0:ℝ)≤1/4)
  nlinarith only [hprod,hc2]

private theorem cutoff_product_slope_le {L x y : ℝ} (hL : 2≤L)
    (hx : 0≤x) (hxL : x+1≤L) (hy : 0≤y) (hyL : y≤L) :
    |cutoffSlope L x*cutoffBump L y/(cutoffMeanFactor L)^2|≤16/L := by
  have hL0 : 0<L := by linarith
  have hc := cutoffMeanFactor_ge hL
  have hc0 : 0<cutoffMeanFactor L := by linarith
  have hc2 := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1/8) hc0.le).mpr hc
  have h1 := abs_cutoffSlope_le hL0 hx hxL
  have h2 := cutoffBump_bounds hL0 hy hyL
  rw [abs_div,abs_mul,abs_of_nonneg h2.1,abs_of_nonneg (sq_nonneg _)]
  apply (div_le_iff₀ (sq_pos_of_pos hc0)).mpr
  calc
    _ ≤ L⁻¹*(1/4) := mul_le_mul h1 h2.2 h2.1 (inv_nonneg.mpr hL0.le)
    _ = (16/L)*((1:ℝ)/8)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc2 (by positivity)

theorem squareCutoff_gradient_horizontal (L : ℕ) (hL : 0<L)
    (e : HEdge (partitionSquare L hL)) :
    gradient (partitionSquare L hL) (squareCutoff L hL) (Sum.inl e) =
      cutoffSlope L e.1.val*cutoffBump L e.2.val/(cutoffMeanFactor L)^2 := by
  rw [gradient_h]
  simp only [squareCutoff,Fin.val_succ,Fin.val_castSucc,Nat.cast_succ]
  rw [← sub_div,← sub_mul,cutoffBump_succ_sub]

theorem squareCutoff_gradient_vertical (L : ℕ) (hL : 0<L)
    (e : VEdge (partitionSquare L hL)) :
    gradient (partitionSquare L hL) (squareCutoff L hL) (Sum.inr e) =
      cutoffSlope L e.2.val*cutoffBump L e.1.val/(cutoffMeanFactor L)^2 := by
  rw [gradient_v]
  simp only [squareCutoff,Fin.val_succ,Fin.val_castSucc,Nat.cast_succ]
  rw [← sub_div,← mul_sub,cutoffBump_succ_sub,mul_comm]

theorem abs_squareCutoff_gradient_le (L : ℕ) (hL : 0<L) (hL2 : 2≤L)
    (e : Edge (partitionSquare L hL)) :
    |gradient (partitionSquare L hL) (squareCutoff L hL) e|≤16/(L:ℝ) := by
  have hL' : (2:ℝ)≤(L:ℝ) := by exact_mod_cast hL2
  cases e with
  | inl e =>
    rw [squareCutoff_gradient_horizontal]
    apply cutoff_product_slope_le hL' (Nat.cast_nonneg _) _ (Nat.cast_nonneg _)
    · exact_mod_cast Nat.succ_le_of_lt e.1.isLt
    · exact_mod_cast Nat.le_of_lt_succ e.2.isLt
  | inr e =>
    rw [squareCutoff_gradient_vertical]
    apply cutoff_product_slope_le hL' (Nat.cast_nonneg _) _ (Nat.cast_nonneg _)
    · exact_mod_cast Nat.succ_le_of_lt e.2.isLt
    · exact_mod_cast Nat.le_of_lt_succ e.1.isLt

/-- The forward-gradient variation on any side-r cell, before restricting
to its literal edge type. The two arguments x and u are longitudinal
starting positions of positive edges. -/
theorem abs_cutoff_product_slope_sub_le {L x y u v r : ℝ} (hL : 2≤L)
    (hx : 0≤x) (hxL : x+1≤L) (hu : 0≤u) (huL : u+1≤L)
    (hy : 0≤y) (hyL : y≤L) (hv : 0≤v) (hvL : v≤L)
    (hr : 0≤r) (hxu : |x-u|≤r) (hyv : |y-v|≤r) :
    |cutoffSlope L x*cutoffBump L y/(cutoffMeanFactor L)^2-
      cutoffSlope L u*cutoffBump L v/(cutoffMeanFactor L)^2|≤96*r/L^2 := by
  have hL0 : 0<L := by linarith
  have hc := cutoffMeanFactor_ge hL
  have hc0 : 0<cutoffMeanFactor L := by linarith
  have hc2 := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1/8) hc0.le).mpr hc
  have hs := abs_cutoffSlope_sub_le hL0 hxu
  have hb := abs_cutoffBump_sub_le hL0 hy hyL hv hvL hr hyv
  have hY := cutoffBump_bounds hL0 hy hyL
  have hU := abs_cutoffSlope_le hL0 hu huL
  have he : cutoffSlope L x*cutoffBump L y-cutoffSlope L u*cutoffBump L v =
      (cutoffSlope L x-cutoffSlope L u)*cutoffBump L y+
      cutoffSlope L u*(cutoffBump L y-cutoffBump L v) := by ring
  rw [← sub_div,he,abs_div,abs_of_nonneg (sq_nonneg _)]
  apply (div_le_iff₀ (sq_pos_of_pos hc0)).mpr
  calc
    _ ≤ |(cutoffSlope L x-cutoffSlope L u)*cutoffBump L y|+
        |cutoffSlope L u*(cutoffBump L y-cutoffBump L v)| := abs_add_le _ _
    _ ≤ (2*r/L^2)*(1/4)+L⁻¹*(r/L) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hY.1]
      exact add_le_add (mul_le_mul hs hY.2 hY.1 (by positivity))
        (mul_le_mul hU hb (abs_nonneg _) (inv_nonneg.mpr hL0.le))
    _ = (96*r/L^2)*((1:ℝ)/8)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc2 (by positivity)

/-- The vertex values have the required local oscillation estimate. -/
theorem abs_cutoff_product_sub_le {L x y u v r : ℝ} (hL : 2≤L)
    (hx : 0≤x) (hxL : x≤L) (hu : 0≤u) (huL : u≤L)
    (hy : 0≤y) (hyL : y≤L) (hv : 0≤v) (hvL : v≤L)
    (hr : 0≤r) (hxu : |x-u|≤r) (hyv : |y-v|≤r) :
    |cutoffBump L x*cutoffBump L y/(cutoffMeanFactor L)^2-
      cutoffBump L u*cutoffBump L v/(cutoffMeanFactor L)^2|≤32*r/L := by
  have hL0 : 0<L := by linarith
  have hc := cutoffMeanFactor_ge hL
  have hc0 : 0<cutoffMeanFactor L := by linarith
  have hc2 := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1/8) hc0.le).mpr hc
  have hX := abs_cutoffBump_sub_le hL0 hx hxL hu huL hr hxu
  have hY := abs_cutoffBump_sub_le hL0 hy hyL hv hvL hr hyv
  have h1 := cutoffBump_bounds hL0 hy hyL
  have h2 := cutoffBump_bounds hL0 hu huL
  have he : cutoffBump L x*cutoffBump L y-cutoffBump L u*cutoffBump L v =
      (cutoffBump L x-cutoffBump L u)*cutoffBump L y+
      cutoffBump L u*(cutoffBump L y-cutoffBump L v) := by ring
  rw [← sub_div,he,abs_div,abs_of_nonneg (sq_nonneg _)]
  apply (div_le_iff₀ (sq_pos_of_pos hc0)).mpr
  calc
    _ ≤ |(cutoffBump L x-cutoffBump L u)*cutoffBump L y|+
        |cutoffBump L u*(cutoffBump L y-cutoffBump L v)| := abs_add_le _ _
    _ ≤ (r/L)*(1/4)+(1/4)*(r/L) := by
      rw [abs_mul,abs_mul,abs_of_nonneg h1.1,abs_of_nonneg h2.1]
      exact add_le_add (mul_le_mul hX h1.2 h1.1 (by positivity))
        (mul_le_mul h2.2 hY (abs_nonneg _) (by norm_num))
    _ = (32*r/L)*((1:ℝ)/8)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc2 (by positivity)

end
end SquareIce.CellGrid.Rect
