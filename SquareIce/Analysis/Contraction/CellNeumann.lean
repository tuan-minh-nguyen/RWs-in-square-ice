import SquareIce.Analysis.FiniteCell.CellMeanZeroPoincare
import SquareIce.Analysis.JoinedCell.LocalCurrent

/-!
# Weighted finite-cell Neumann problem

The vertex weights, edge weights and gradient are those of CellGrid.
The equation is solved on the mean-zero subspace using finite-dimensional
injectivity. The energy estimate uses the actual weighted vertex pairing;
no periodic approximation or change of boundary weights is made.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators InnerProductSpace
noncomputable section

theorem weighted_vertex_cauchySchwarz_sq (U : Rect) (f g : Vertex U → ℝ) :
    (vertexInner U f g)^2 ≤ vertexInner U f f * vertexInner U g g := by
  let a : Vertex U → ℝ := fun x => Real.sqrt (vertexWeight U x)*f x
  let b : Vertex U → ℝ := fun x => Real.sqrt (vertexWeight U x)*g x
  have h (u v : Vertex U → ℝ) :
      (∑ x : Vertex U, (Real.sqrt (vertexWeight U x)*u x)*
        (Real.sqrt (vertexWeight U x)*v x)) =
      ∑ x : Vertex U, vertexWeight U x*u x*v x := by
    apply Finset.sum_congr rfl
    intro x _
    calc
      _ = Real.sqrt (vertexWeight U x)^2*u x*v x := by ring
      _ = _ := by rw [Real.sq_sqrt (vertexWeight_pos U x).le]
  have hself (u : Vertex U → ℝ) :
      (∑ x : Vertex U, (Real.sqrt (vertexWeight U x)*u x)^2) =
      ∑ x : Vertex U, vertexWeight U x*u x*u x := by
    simpa only [pow_two] using h u u
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Vertex U)) a b
  dsimp only [a,b] at hc
  rw [h,hself,hself] at hc
  unfold vertexInner
  rw [mul_pow]
  calc
    _ ≤ ((area U)⁻¹)^2 *
        ((∑ x : Vertex U, vertexWeight U x*f x*f x) *
          (∑ x : Vertex U, vertexWeight U x*g x*g x)) :=
      mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = _ := by ring

theorem weighted_vertex_self_nonneg (U : Rect) (f : Vertex U → ℝ) :
    0 ≤ vertexInner U f f := by
  unfold vertexInner
  apply mul_nonneg (inv_nonneg.mpr (area_pos U).le)
  apply Finset.sum_nonneg
  intro x _
  rw [mul_assoc,← pow_two]
  exact mul_nonneg (vertexWeight_pos U x).le (sq_nonneg _)

theorem weighted_vertex_eq_zero (U : Rect) (f : Vertex U → ℝ)
    (hf : vertexInner U f f = 0) : f = 0 := by
  have hsum : (∑ x : Vertex U, vertexWeight U x*f x*f x) = 0 :=
    (mul_eq_zero.mp hf).resolve_left (inv_ne_zero (area_ne_zero U))
  have hn (x : Vertex U) : 0 ≤ vertexWeight U x*f x*f x := by
    rw [mul_assoc,← pow_two]
    exact mul_nonneg (vertexWeight_pos U x).le (sq_nonneg _)
  funext x
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hn x)).mp hsum
    x (Finset.mem_univ x)
  rw [mul_assoc] at hx
  have he := (mul_eq_zero.mp hx).resolve_left (vertexWeight_pos U x).ne'
  rcases mul_eq_zero.mp he with h | h <;> exact h

/-- The full finite-cell adjoint pairing, for every vertex test. -/
theorem vertexInner_gradientAdjoint (U : Rect) (f : Vertex U → ℝ)
    (V : EdgeField U) :
    vertexInner U f (cellGradientAdjoint U V) = inner ℝ (gradient U f) V := by
  classical
  have hex : (∑ x : Vertex U, f x • cellVertexIndicator U x) = f := by
    funext y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,cellVertexIndicator]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  calc
    _ = ∑ x : Vertex U, f x * inner ℝ (gradient U (cellVertexIndicator U x)) V := by
      unfold vertexInner
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [cellGradientAdjoint_indicator]
      ring
    _ = inner ℝ (gradient U (∑ x : Vertex U, f x • cellVertexIndicator U x)) V := by
      simp only [map_sum,map_smul,sum_inner,real_inner_smul_left]
    _ = _ := by rw [hex]

/-- Weighted mean as a real linear map. -/
def cellMeanMap (U : Rect) : (Vertex U → ℝ) →ₗ[ℝ] ℝ where
  toFun := vertexMean U
  map_add' f g := by
    simp only [vertexMean,vertexInner,Pi.add_apply,mul_one,mul_add,
      Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [vertexMean,vertexInner,Pi.smul_apply,smul_eq_mul,mul_one]
    have he : (∑ x : Vertex U, vertexWeight U x*(c*f x)) =
        c*(∑ x : Vertex U, vertexWeight U x*f x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [he]
    simp only [RingHom.id_apply]
    ring

/-- The exact weighted gradient adjoint as a linear map. -/
def cellGradientAdjointMap (U : Rect) : EdgeField U →ₗ[ℝ] (Vertex U → ℝ) where
  toFun := cellGradientAdjoint U
  map_add' V W := by
    funext x
    simp only [cellGradientAdjoint,edgeField_add_apply,Pi.add_apply,mul_add,
      Finset.sum_add_distrib]
  map_smul' c V := by
    funext x
    simp only [cellGradientAdjoint,edgeField_smul_apply,Pi.smul_apply,smul_eq_mul]
    have he : (∑ e : Edge U, edgeWeight U e*
        gradient U (cellVertexIndicator U x) e*(c*V e)) =
        c*(∑ e : Edge U, edgeWeight U e*
          gradient U (cellVertexIndicator U x) e*V e) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    rw [he]
    simp only [RingHom.id_apply]
    ring

/-- Positive weighted Neumann Laplacian. -/
def cellNeumann (U : Rect) : (Vertex U → ℝ) →ₗ[ℝ] (Vertex U → ℝ) :=
  (cellGradientAdjointMap U).comp (gradient U)

theorem cellNeumann_mean_zero (U : Rect) (f : Vertex U → ℝ) :
    vertexMean U (cellNeumann U f) = 0 := by
  change vertexMean U (cellGradientAdjoint U (gradient U f)) = 0
  unfold vertexMean vertexInner
  simp only [mul_one,sum_weighted_cellGradientAdjoint_eq_zero,mul_zero]

theorem cellNeumann_pairing (U : Rect) (f g : Vertex U → ℝ) :
    vertexInner U f (cellNeumann U g) = inner ℝ (gradient U f) (gradient U g) :=
  vertexInner_gradientAdjoint U f (gradient U g)

/-- The weighted Neumann map leaves the mean-zero subspace invariant. -/
def centeredCellNeumann (U : Rect) :
    (cellMeanMap U).ker →ₗ[ℝ] (cellMeanMap U).ker where
  toFun f := ⟨cellNeumann U f.1,cellNeumann_mean_zero U f.1⟩
  map_add' f g := by apply Subtype.ext; exact map_add (cellNeumann U) f.1 g.1
  map_smul' c f := by apply Subtype.ext; exact map_smul (cellNeumann U) c f.1

theorem centeredCellNeumann_injective (U : Rect) (hU : U.m = U.n) :
    Function.Injective (centeredCellNeumann U) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  have hzero : cellNeumann U f.1 = 0 := congrArg Subtype.val hf
  have henergy := cellNeumann_pairing U f.1 f.1
  rw [hzero,real_inner_self_eq_norm_sq] at henergy
  have hvzero : vertexInner U f.1 (0 : Vertex U → ℝ) = 0 := by
    simp [vertexInner]
  rw [hvzero] at henergy
  have hp := vertexInner_meanZero_le_squareEnergy U hU f.1 f.2
  rw [← henergy,mul_zero] at hp
  have hz := weighted_vertex_eq_zero U f.1
    (le_antisymm hp (weighted_vertex_self_nonneg U f.1))
  exact Subtype.ext hz

/-- Existence and uniqueness of the original mean-zero Neumann solution. -/
theorem existsUnique_cellNeumann (U : Rect) (hU : U.m = U.n)
    (f : Vertex U → ℝ) (hf : vertexMean U f = 0) :
    ∃! φ : Vertex U → ℝ, vertexMean U φ = 0 ∧ cellNeumann U φ = f := by
  let F : (cellMeanMap U).ker := ⟨f,hf⟩
  have hi := centeredCellNeumann_injective U hU
  have hs := LinearMap.injective_iff_surjective.mp hi
  obtain ⟨φ,hφ⟩ := hs F
  refine ⟨φ.1,⟨φ.2,congrArg Subtype.val hφ⟩,?_⟩
  intro ψ hψ
  let Ψ : (cellMeanMap U).ker := ⟨ψ,hψ.1⟩
  have he : centeredCellNeumann U Ψ = centeredCellNeumann U φ := by
    apply Subtype.ext
    exact hψ.2.trans (congrArg Subtype.val hφ).symm
  exact congrArg Subtype.val (hi he)

/-- First derivative estimate in celpoin, with the literal weighted norm. -/
theorem cellNeumann_gradient_sq_le (U : Rect) (hU : U.m = U.n)
    (f φ : Vertex U → ℝ) (hφ : vertexMean U φ = 0)
    (hsolve : cellNeumann U φ = f) :
    ‖gradient U φ‖^2 ≤ (U.m : ℝ)^2 * vertexInner U f f := by
  have he := cellNeumann_pairing U φ φ
  rw [hsolve,real_inner_self_eq_norm_sq] at he
  have hc := weighted_vertex_cauchySchwarz_sq U φ f
  rw [he] at hc
  have hp := vertexInner_meanZero_le_squareEnergy U hU φ hφ
  have hf := weighted_vertex_self_nonneg U f
  have h := hc.trans (mul_le_mul_of_nonneg_right hp hf)
  by_cases hz : ‖gradient U φ‖ = 0
  · rw [hz]
    simpa using (mul_nonneg (sq_nonneg (U.m : ℝ)) (weighted_vertex_self_nonneg U f))
  have hpos : 0 < ‖gradient U φ‖^2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  apply le_of_mul_le_mul_left _ hpos
  nlinarith only [h]

end
end SquareIce.CellGrid.Rect
