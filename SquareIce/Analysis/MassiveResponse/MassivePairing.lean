import SquareIce.Analysis.MassiveResponse.MassiveBoundary
import SquareIce.Analysis.MassiveResponse.MassiveStencil

/-! # Pairing a cell test with translated observables -/

set_option autoImplicit false
set_option maxHeartbeats 500000

open MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable {D : StationaryModel} {U : Rect} {v y : Ω → ℝ} {W Z : Ω → Vertex U → ℝ}

/-- Square integrability at each vertex of the fixed cell. -/
def VertexL2 (D : StationaryModel) (U : Rect) (W : Ω → Vertex U → ℝ) : Prop :=
  ∀ x, MemLp (fun b => W b x) 2 (law D)

theorem VertexL2.massiveTest (U : Rect) (hv : MemLp v 2 (law D)) :
    VertexL2 D U (ShortInterval.massiveTest U v) := by
  intro x
  exact hv.comp_measurePreserving (measurePreserving_augTranslate D (x.1.val, x.2.val))

theorem VertexL2.sub (hW : VertexL2 D U W) (hZ : VertexL2 D U Z) :
    VertexL2 D U (fun b => W b - Z b) := fun x => (hW x).sub (hZ x)

theorem VertexL2.grad (hW : VertexL2 D U W) (e : Edge U) :
    MemLp (fun b => gradient U (W b) e) 2 (law D) := by
  cases e with
  | inl e => exact (hW (e.1.succ, e.2)).sub (hW (e.1.castSucc, e.2))
  | inr e => exact (hW (e.1, e.2.succ)).sub (hW (e.1, e.2.castSucc))

theorem VertexL2.pair (hW : VertexL2 D U W) (hZ : VertexL2 D U Z) :
    Integrable (fun b => vertexInner U (W b) (Z b)) (law D) := by
  unfold vertexInner
  refine Integrable.const_mul (integrable_finsetSum _ ?_) _
  intro x _
  exact ((hW x).const_mul _).integrable_mul (hZ x)

theorem VertexL2.gradPair (hW : VertexL2 D U W) (hZ : VertexL2 D U Z) :
    Integrable (fun b => inner ℝ (gradient U (W b)) (gradient U (Z b))) (law D) := by
  simp only [inner_eq_edgeInner, edgeInner]
  refine Integrable.const_mul (integrable_finsetSum _ ?_) _
  intro e _
  exact ((hW.grad e).const_mul _).integrable_mul (hZ.grad e)

theorem VertexL2.gradSq (hW : VertexL2 D U W) :
    Integrable (fun b => ‖gradient U (W b)‖ ^ 2) (law D) := by
  simp only [← real_inner_self_eq_norm_sq]
  exact hW.gradPair hW

theorem VertexL2.gradNorm (hW : VertexL2 D U W) :
    MemLp (fun b => ‖gradient U (W b)‖) 2 (law D) := by
  have hm : AEStronglyMeasurable (fun b => ‖gradient U (W b)‖) (law D) := by
    simpa using (Real.continuous_sqrt.comp_aestronglyMeasurable hW.gradSq.aestronglyMeasurable)
  exact (memLp_two_iff_integrable_sq hm).mpr hW.gradSq

theorem vertexInner_integral {D : StationaryModel} (hW : VertexL2 D U W) (hZ : VertexL2 D U Z) :
    (∫ b, vertexInner U (W b) (Z b) ∂law D) =
      (area U)⁻¹ * ∑ x, vertexWeight U x * ∫ b, W b x * Z b x ∂law D := by
  simp only [vertexInner, mul_assoc]
  have hi (x : Vertex U) : Integrable (fun b => W b x * Z b x) (law D) :=
    (hW x).integrable_mul (hZ x)
  rw [integral_const_mul, integral_finsetSum _ (fun x _ => (hi x).const_mul _)]
  simp only [integral_const_mul]

theorem integral_massiveTest_vertex (U : Rect) (hv : MemLp v 2 (law D)) :
    (∫ b, vertexInner U (massiveTest U v b) (massiveTest U v b) ∂law D) =
      ∫ b, v b ^ 2 ∂law D := by
  have h := VertexL2.massiveTest U hv
  have hshift (x : Vertex U) : (∫ b, massiveTest U v b x * massiveTest U v b x ∂law D) =
      ∫ b, v b ^ 2 ∂law D := by
    simp only [sq]
    exact MeasurePreserving.integral_comp' (f := augTranslateEquiv (x.1.val, x.2.val))
      (measurePreserving_augTranslate D _) (fun b => v b * v b)
  rw [vertexInner_integral h h]
  simp only [hshift, ← Finset.sum_mul, total_vertexWeight, ← mul_assoc,
    inv_mul_cancel₀ (area_ne_zero U), one_mul]

theorem integral_massiveTest_gradient (U : Rect) (hv : MemLp v 2 (law D)) :
    (∫ b, ‖gradient U (massiveTest U v b)‖ ^ 2 ∂law D) =
      (∫ b, (v (augTranslate (step 0) b) - v b) ^ 2 ∂law D) +
      (∫ b, (v (augTranslate (step 1) b) - v b) ^ 2 ∂law D) := by
  let G := fun b => gradient U (massiveTest U v b)
  have h := VertexL2.massiveTest U hv
  have hI (e : Edge U) : Integrable (fun b => edgeWeight U e * G b e ^ 2) (law D) :=
    ((h.grad e).integrable_sq).const_mul _
  have hx (e : HEdge U) :
      (∫ b, gradient U (massiveTest U v b) (Sum.inl e) ^ 2 ∂law D) =
      ∫ b, (v (augTranslate (step 0) b) - v b) ^ 2 ∂law D := by
    let z : Lattice := (e.1.val, e.2.val)
    have he : ((e.1.succ.val : ℤ), (e.2.val : ℤ)) = step 0 + z := by
      simp [z, step, add_comm]
    simp only [gradient_h, massiveTest, he, Fin.val_castSucc, augTranslate_add]
    exact MeasurePreserving.integral_comp' (f := augTranslateEquiv z) (measurePreserving_augTranslate D z)
      (fun b => (v (augTranslate (step 0) b) - v b) ^ 2)
  have hy (e : VEdge U) :
      (∫ b, gradient U (massiveTest U v b) (Sum.inr e) ^ 2 ∂law D) =
      ∫ b, (v (augTranslate (step 1) b) - v b) ^ 2 ∂law D := by
    let z : Lattice := (e.1.val, e.2.val)
    have he : ((e.1.val : ℤ), (e.2.succ.val : ℤ)) = step 1 + z := by
      simp [z, step, add_comm]
    simp only [gradient_v, massiveTest, he, Fin.val_castSucc, augTranslate_add]
    exact MeasurePreserving.integral_comp' (f := augTranslateEquiv z) (measurePreserving_augTranslate D z)
      (fun b => (v (augTranslate (step 1) b) - v b) ^ 2)
  conv_lhs =>
    simp only [← real_inner_self_eq_norm_sq, inner_eq_edgeInner, edgeInner, mul_assoc, ← sq]
  rw [integral_const_mul, integral_finsetSum _ (fun e _ => hI e), Fintype.sum_sum_type]
  simp only [G, integral_const_mul, hx, hy, edgeWeight, ← Finset.sum_mul, hWeight_sum, vWeight_sum,
    mul_add, ← mul_assoc, inv_mul_cancel₀ (area_ne_zero U), one_mul]

private theorem coordWeight_sum_shift {N : ℕ} (hN : 0 < N) (f : Fin (N + 1) → ℝ)
    (hf : f (Fin.last N) = f 0) (a : Fin N → Fin (N + 1)) (ha : a = Fin.castSucc ∨ a = Fin.succ) :
    (∑ i : Fin N, f (a i)) = ∑ i, coordWeight N i * f i := by
  have h := sum_fin_gradient f
  rw [Finset.sum_sub_distrib, hf, sub_self, sub_eq_zero] at h
  rw [← sum_adjacent_average_fin hN f, ← Finset.sum_div, Finset.sum_add_distrib]
  rcases ha with rfl | rfl <;> rw [h] <;> ring

private theorem vertexWeight_sum_shift (f : Vertex U → ℝ)
    (hc : ∀ x y, onBoundary U x → onBoundary U y → f x = f y)
    (i : Fin U.m → Fin (U.m + 1)) (j : Fin U.n → Fin (U.n + 1))
    (hi : i = Fin.castSucc ∨ i = Fin.succ) (hj : j = Fin.castSucc ∨ j = Fin.succ) :
    (∑ t : Face U, f (i t.1, j t.2)) = ∑ x : Vertex U, vertexWeight U x * f x := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Eq.trans ?_ (coordWeight_sum_shift U.hm
    (fun a => ∑ b, coordWeight U.n b * f (a, b)) ?_ i hi |>.trans ?_)
  · exact Finset.sum_congr rfl (fun a _ => coordWeight_sum_shift U.hn (fun b => f (i a, b))
      (hc _ _ (by simp [onBoundary]) (by simp [onBoundary])) j hj)
  · apply Finset.sum_congr rfl
    intro b _
    rw [hc (Fin.last U.m, b) (0, b) (by simp [onBoundary]) (by simp [onBoundary])]
  · simp only [Finset.mul_sum, vertexWeight, mul_assoc]

/-- For a test that agrees with a stationary field on the boundary, the
expectation of the pairing at any chosen corner of each face is the
weighted vertex pairing. -/
theorem integral_massiveTest_corner (hW : VertexL2 D U W) (hy : MemLp y 2 (law D))
    (hb : ∀ b x, onBoundary U x → W b x = massiveTest U v b x)
    (i : Fin U.m → Fin (U.m + 1)) (j : Fin U.n → Fin (U.n + 1))
    (hi : i = Fin.castSucc ∨ i = Fin.succ) (hj : j = Fin.castSucc ∨ j = Fin.succ) :
    let S := fun b => ∑ f : Face U, W b (i f.1, j f.2) * massiveTest U y b (i f.1, j f.2)
    Integrable S (law D) ∧ (∫ b, S b ∂law D) =
      area U * ∫ b, vertexInner U (W b) (massiveTest U y b) ∂law D := by
  intro S
  have hY := VertexL2.massiveTest U hy
  have hI (t : Face U) (_ : t ∈ Finset.univ) : Integrable
      (fun b => W b (i t.1, j t.2) * massiveTest U y b (i t.1, j t.2)) (law D) :=
    (hW _).integrable_mul (hY _)
  refine ⟨integrable_finsetSum _ hI, ?_⟩
  have he (x : Vertex U) (hx : onBoundary U x) :
      (∫ b, W b x * massiveTest U y b x ∂law D) = ∫ b, v b * y b ∂law D := by
    simp only [hb _ x hx]
    exact MeasurePreserving.integral_comp' (f := augTranslateEquiv (x.1.val, x.2.val))
      (measurePreserving_augTranslate D _) (fun b => v b * y b)
  dsimp only [S]
  rw [integral_finsetSum _ hI, vertexInner_integral hW hY, ← mul_assoc, mul_inv_cancel₀ (area_ne_zero U),
    one_mul]
  exact vertexWeight_sum_shift (fun x => ∫ b, W b x * massiveTest U y b x ∂law D)
    (fun x z hx hz => (he x hx).trans (he z hz).symm) i j hi hj

end
end SquareIce.FiniteCell.ShortInterval
