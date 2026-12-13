import SquareIce.Analysis.Contraction.PolynomialCutoff

/-!
# Comparison of localized and unweighted energies at one scale

The normalization is exact for the trapezoidal vertex mean. A
constant reference cutoff on each cell differs from every edge
average by at most 32*r/L. In the energy comparison use the same
local dual minimizer as in the flux estimate.
-/

namespace SquareIce.CellGrid.Rect
open SquareIce.FiniteCell.Grid
open scoped BigOperators InnerProductSpace
noncomputable section

theorem abs_vertexMean_sub_le_of_pointwise (U : Rect) (f : Vertex U → ℝ)
    {c E : ℝ} (_hE : 0≤E) (hf : ∀ x, |f x-c|≤E) :
    |vertexMean U f-c|≤E := by
  have he : vertexMean U f-c=(area U)⁻¹*
      ∑ x : Vertex U,vertexWeight U x*(f x-c) := by
    unfold vertexMean vertexInner
    simp only [mul_one,mul_sub,Finset.sum_sub_distrib]
    rw [← Finset.sum_mul,total_vertexWeight]
    field_simp [area_ne_zero U]
  rw [he,abs_mul,abs_of_nonneg (inv_nonneg.mpr (area_pos U).le)]
  calc
    _ ≤ (area U)⁻¹*∑ x : Vertex U,|vertexWeight U x*(f x-c)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (inv_nonneg.mpr (area_pos U).le)
    _ ≤ (area U)⁻¹*∑ x : Vertex U,vertexWeight U x*E := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (area_pos U).le)
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul,abs_of_nonneg (vertexWeight_pos U x).le]
      exact mul_le_mul_of_nonneg_left (hf x) (vertexWeight_pos U x).le
    _ = _ := by rw [← Finset.sum_mul,total_vertexWeight]; field_simp [area_ne_zero U]

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

theorem sum_tileVertexMean (f : Vertex (largeSquare N r hN hr) → ℝ) :
    (∑ q : Fin N × Fin N,tileMass N r hN hr*
      vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q f)) =
      vertexMean (largeSquare N r hN hr) f := by
  exact sum_tileVertexInner N r hN hr f (fun _ => 1)

theorem abs_sum_tileCutoffValue_sub_one_le (hL : 2≤N*r) :
    |(∑ q : Fin N × Fin N,tileMass N r hN hr*tileCutoffValue N r q)-1|≤
      32*(r:ℝ)/((N*r:ℕ):ℝ) := by
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let χ := squareCutoff (N*r) (Nat.mul_pos hN hr)
  let m := tileMass N r hN hr
  let E := 32*(r:ℝ)/((N*r:ℕ):ℝ)
  have hE : 0≤E := by dsimp [E]; positivity
  have hmean : (∑ q : Fin N × Fin N,m*
      vertexMean Q (restrictTileVertex N r hN hr q χ))=1 := by
    rw [show (∑ q : Fin N × Fin N,m*vertexMean Q
      (restrictTileVertex N r hN hr q χ))=vertexMean U χ from
      sum_tileVertexMean N r hN hr χ]
    exact squareCutoff_mean (N*r) (Nat.mul_pos hN hr) hL
  have he (q : Fin N × Fin N) : |tileCutoffValue N r q-
      vertexMean Q (restrictTileVertex N r hN hr q χ)|≤E := by
    rw [abs_sub_comm]
    exact abs_vertexMean_sub_le_of_pointwise Q _ hE
      (abs_restrictTile_cutoff_sub_le N r hN hr hL q)
  change |(∑ q : Fin N × Fin N,m*tileCutoffValue N r q)-1|≤E
  rw [← hmean,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ q : Fin N × Fin N,|m*(tileCutoffValue N r q-
        vertexMean Q (restrictTileVertex N r hN hr q χ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q : Fin N × Fin N,m*E := by
      apply Finset.sum_le_sum
      intro q _
      rw [abs_mul,abs_of_nonneg (tileMass_nonneg N r hN hr)]
      exact mul_le_mul_of_nonneg_left (he q) (tileMass_nonneg N r hN hr)
    _ = _ := by rw [← Finset.sum_mul,sum_tileMass N r hN hr,one_mul]

end
end SquareIce.CellGrid.Rect

namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

/-- Weighted localized edge energy with the actual endpoint average. -/
def localizedEdgeEnergy (U : Rect) (χ : Vertex U → ℝ) (F : EdgeField U) : ℝ :=
  inner ℝ (cellAverageMul U χ F) F

theorem localizedEdgeEnergy_eq (U : Rect) (χ : Vertex U → ℝ) (F : EdgeField U) :
    localizedEdgeEnergy U χ F=(area U)⁻¹*
      ∑ e : Edge U,edgeWeight U e*cellEdgeAverage U χ e*(F e)^2 := by
  unfold localizedEdgeEnergy
  rw [inner_eq_edgeInner]
  unfold edgeInner cellAverageMul
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem edgeAverage_nonneg_le (U : Rect) (χ : Vertex U → ℝ)
    {M : ℝ} (hχ : ∀ x,0≤χ x ∧ χ x≤M) (e : Edge U) :
    0≤cellEdgeAverage U χ e ∧ cellEdgeAverage U χ e≤M := by
  unfold cellEdgeAverage
  have h1 := hχ (leftEndpoint U e)
  have h2 := hχ (rightEndpoint U e)
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

theorem localizedEdgeEnergy_nonneg (U : Rect) (χ : Vertex U → ℝ)
    (F : EdgeField U) {M : ℝ} (hχ : ∀ x,0≤χ x ∧ χ x≤M) :
    0≤localizedEdgeEnergy U χ F := by
  rw [localizedEdgeEnergy_eq]
  exact mul_nonneg (inv_nonneg.mpr (area_pos U).le)
    (Finset.sum_nonneg fun e _ => mul_nonneg
      (mul_nonneg (edgeWeight_pos U e).le (edgeAverage_nonneg_le U χ hχ e).1)
      (sq_nonneg _))

theorem localizedEdgeEnergy_le (U : Rect) (χ : Vertex U → ℝ)
    (F : EdgeField U) {M : ℝ} (hχ : ∀ x,0≤χ x ∧ χ x≤M) :
    localizedEdgeEnergy U χ F≤M*‖F‖^2 := by
  rw [localizedEdgeEnergy_eq,norm_sq_eq_sum]
  calc
    _ ≤ (area U)⁻¹*∑ e : Edge U,M*(edgeWeight U e*F e*F e) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (area_pos U).le)
      apply Finset.sum_le_sum
      intro e _
      have h := mul_le_mul_of_nonneg_right (edgeAverage_nonneg_le U χ hχ e).2
        (mul_nonneg (edgeWeight_pos U e).le (sq_nonneg (F e)))
      nlinarith only [h]
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem localizedEdgeEnergy_compare (U : Rect) (χ : Vertex U → ℝ)
    (F G : EdgeField U) {M : ℝ} (hχ : ∀ x,0≤χ x ∧ χ x≤M) :
    localizedEdgeEnergy U χ F≤2*localizedEdgeEnergy U χ G+2*M*‖F-G‖^2 := by
  rw [localizedEdgeEnergy_eq,localizedEdgeEnergy_eq,norm_sq_eq_sum]
  have he (e : Edge U) :
      edgeWeight U e*cellEdgeAverage U χ e*(F e)^2≤
        2*(edgeWeight U e*cellEdgeAverage U χ e*(G e)^2)+
        2*M*(edgeWeight U e*(F-G) e*(F-G) e) := by
    have h1 : (F e)^2≤2*((G e)^2+(F e-G e)^2) := by
      nlinarith only [sq_nonneg (F e-2*G e)]
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (edgeWeight_pos U e).le (edgeAverage_nonneg_le U χ hχ e).1)
    have h3 := mul_le_mul_of_nonneg_right (edgeAverage_nonneg_le U χ hχ e).2
      (mul_nonneg (edgeWeight_pos U e).le (sq_nonneg (F e-G e)))
    change _≤2*(edgeWeight U e*cellEdgeAverage U χ e*(G e)^2)+
      2*M*(edgeWeight U e*(F e-G e)*(F e-G e))
    nlinarith only [h2,h3]
  calc
    _ ≤ (area U)⁻¹*∑ e : Edge U,
        (2*(edgeWeight U e*cellEdgeAverage U χ e*(G e)^2)+
          2*M*(edgeWeight U e*(F-G) e*(F-G) e)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => he e)
        (inv_nonneg.mpr (area_pos U).le)
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]; ring

theorem const_mul_edgeEnergy_le_localized_add (U : Rect) (χ : Vertex U → ℝ)
    (F : EdgeField U) {c E : ℝ}
    (hχ : ∀ e, |cellEdgeAverage U χ e-c|≤E) :
    c*‖F‖^2≤localizedEdgeEnergy U χ F+E*‖F‖^2 := by
  rw [localizedEdgeEnergy_eq,norm_sq_eq_sum]
  have hp (e : Edge U) :
      c*(edgeWeight U e*F e*F e)≤edgeWeight U e*cellEdgeAverage U χ e*(F e)^2+
        E*(edgeWeight U e*F e*F e) := by
    have h : c≤cellEdgeAverage U χ e+E := by
      have h0 := (abs_le.mp (hχ e)).1
      linarith only [h0]
    have he := mul_le_mul_of_nonneg_right h
      (mul_nonneg (edgeWeight_pos U e).le (sq_nonneg (F e)))
    nlinarith only [he]
  calc
    _ = (area U)⁻¹*∑ e : Edge U,c*(edgeWeight U e*F e*F e) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (area U)⁻¹*∑ e : Edge U,
        (edgeWeight U e*cellEdgeAverage U χ e*(F e)^2+
          E*(edgeWeight U e*F e*F e)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hp e)
        (inv_nonneg.mpr (area_pos U).le)
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum]; ring

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

theorem sum_tileLocalizedEdgeEnergy
    (χ : Vertex (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr)) :
    (∑ q : Fin N × Fin N,tileMass N r hN hr*
      localizedEdgeEnergy (smallSquare r hr)
        (restrictTileVertex N r hN hr q χ) (restrictTileEdge N r hN hr q F))=
      localizedEdgeEnergy (largeSquare N r hN hr) χ F := by
  unfold localizedEdgeEnergy
  rw [← sum_tileInner N r hN hr (cellAverageMul (largeSquare N r hN hr) χ F) F]
  simp only [restrictTile_cellAverageMul]

/-- Pointwise localization comparison for arbitrary local fields.
The choice of local fields as dual minimizers is made in the
probabilistic application. -/
theorem polynomial_cutoff_localization_compare
    (hL : 2≤N*r)
    (F : EdgeField (largeSquare N r hN hr))
    (G : Fin N × Fin N → EdgeField (smallSquare r hr)) :
    let U := largeSquare N r hN hr
    let χ := squareCutoff (N*r) (Nat.mul_pos hN hr)
    let m := tileMass N r hN hr
    (∑ q : Fin N × Fin N,m*tileCutoffValue N r q*‖G q‖^2)≤
      2*localizedEdgeEnergy U χ F+
      8*(∑ q : Fin N × Fin N,m*‖restrictTileEdge N r hN hr q F-G q‖^2)+
      (32*(r:ℝ)/((N*r:ℕ):ℝ))*(∑ q : Fin N × Fin N,m*‖G q‖^2) := by
  dsimp only
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let χ := squareCutoff (N*r) (Nat.mul_pos hN hr)
  let χq := fun q => restrictTileVertex N r hN hr q χ
  let Fq := fun q => restrictTileEdge N r hN hr q F
  let m := tileMass N r hN hr
  let E := 32*(r:ℝ)/((N*r:ℕ):ℝ)
  have hp (q : Fin N × Fin N) :
      tileCutoffValue N r q*‖G q‖^2≤
        2*localizedEdgeEnergy Q (χq q) (Fq q)+8*‖Fq q-G q‖^2+E*‖G q‖^2 := by
    have h1 := const_mul_edgeEnergy_le_localized_add Q (χq q) (G q)
      (abs_tileCutoff_edgeAverage_sub_le N r hN hr hL q)
    have hχ : ∀ x,0≤χq q x ∧ χq q x≤4 :=
      fun x => squareCutoff_bounds (N*r) (Nat.mul_pos hN hr) hL
        (tileVertex N r hN hr q x)
    have h2 := localizedEdgeEnergy_compare Q (χq q) (G q) (Fq q) hχ
    rw [norm_sub_rev] at h2
    change _≤localizedEdgeEnergy Q (χq q) (G q)+E*‖G q‖^2 at h1
    linarith only [h1,h2]
  change (∑ q : Fin N × Fin N,m*tileCutoffValue N r q*‖G q‖^2)≤_
  calc
    _ ≤ ∑ q : Fin N × Fin N,m*
        (2*localizedEdgeEnergy Q (χq q) (Fq q)+8*‖Fq q-G q‖^2+E*‖G q‖^2) := by
      apply Finset.sum_le_sum
      intro q _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp q) (tileMass_nonneg N r hN hr)
    _ = _ := by
      have hpoint (q : Fin N × Fin N) :
          m*(2*localizedEdgeEnergy Q (χq q) (Fq q)+8*‖Fq q-G q‖^2+
            E*‖G q‖^2)=
          2*(m*localizedEdgeEnergy Q (χq q) (Fq q))+
            8*(m*‖Fq q-G q‖^2)+E*(m*‖G q‖^2) := by ring
      have h1 : (∑ q : Fin N × Fin N,2*(m*localizedEdgeEnergy Q (χq q) (Fq q)))=
          2*∑ q : Fin N × Fin N,m*localizedEdgeEnergy Q (χq q) (Fq q) := by
        rw [Finset.mul_sum]
      have h2 : (∑ q : Fin N × Fin N,8*(m*‖Fq q-G q‖^2))=
          8*∑ q : Fin N × Fin N,m*‖Fq q-G q‖^2 := by
        rw [Finset.mul_sum]
      have h3 : (∑ q : Fin N × Fin N,E*(m*‖G q‖^2))=
          E*∑ q : Fin N × Fin N,m*‖G q‖^2 := by
        rw [Finset.mul_sum]
      have hloc : (∑ q : Fin N × Fin N,m*localizedEdgeEnergy Q (χq q) (Fq q))=
          localizedEdgeEnergy U χ F := sum_tileLocalizedEdgeEnergy N r hN hr χ F
      calc
        _ = ∑ q : Fin N × Fin N,(2*(m*localizedEdgeEnergy Q (χq q) (Fq q))+
            8*(m*‖Fq q-G q‖^2)+E*(m*‖G q‖^2)) :=
          Finset.sum_congr rfl fun q _ => hpoint q
        _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,h1,h2,h3,hloc]

end
end SquareIce.FiniteCell.Grid
