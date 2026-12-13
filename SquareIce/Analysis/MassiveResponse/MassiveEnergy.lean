import SquareIce.Analysis.MassiveResponse.MassivePairing
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Comparison of two massive energies on a fixed cell -/

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- The expected massive energy of a random function on the vertices. -/
def massiveEnergy (D : StationaryModel) (U : Rect) (m ν : ℝ) (W : Ω → Vertex U → ℝ) : ℝ :=
  m * (∫ b, vertexInner U (W b) (W b) ∂law D) + ν * (∫ b, ‖gradient U (W b)‖ ^ 2 ∂law D)

theorem vertexInner_nonneg (U : Rect) (w : Vertex U → ℝ) : 0 ≤ vertexInner U w w := by
  unfold vertexInner
  apply mul_nonneg (inv_nonneg.mpr (area_pos U).le)
  apply Finset.sum_nonneg
  intro x _
  rw [mul_assoc, ← sq]
  exact mul_nonneg (vertexWeight_pos U x).le (sq_nonneg _)

theorem massiveEnergy_nonneg (D : StationaryModel) (U : Rect) {W : Ω → Vertex U → ℝ}
    {m ν : ℝ} (hm : 0 < m) (hν : 0 < ν) :
    0 ≤ massiveEnergy D U m ν W :=
  add_nonneg (mul_nonneg hm.le (integral_nonneg fun _ => vertexInner_nonneg U _))
    (mul_nonneg hν.le (integral_nonneg fun _ => sq_nonneg _))

private theorem abs_mixed_le {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) :
    |b| ≤ Real.sqrt a * Real.sqrt c := by
  have hd : discrim c (2 * b) a ≤ 0 := discrim_le_zero fun t => by linarith only [h t]
  rw [discrim] at hd
  rw [← Real.sqrt_mul ha, Real.le_sqrt (abs_nonneg _) (mul_nonneg ha hc), sq_abs]
  linarith only [hd]

private theorem vertexInner_square (U : Rect) (v w : Vertex U → ℝ) (t : ℝ) :
    vertexInner U (v + t • w) (v + t • w) =
      vertexInner U v v + 2 * t * vertexInner U v w + t ^ 2 * vertexInner U w w := by
  simp only [vertexInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem gradient_square (U : Rect) (v w : Vertex U → ℝ) (t : ℝ) :
    ‖gradient U (v + t • w)‖ ^ 2 =
      ‖gradient U v‖ ^ 2 + 2 * t * inner ℝ (gradient U v) (gradient U w) +
        t ^ 2 * ‖gradient U w‖ ^ 2 := by
  rw [map_add, map_smul, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (gradient U w) (gradient U v), real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring

variable (D : StationaryModel) (U : Rect) {W Z : Ω → Vertex U → ℝ}

private theorem integral_vertex_square (hW : VertexL2 D U W) (hZ : VertexL2 D U Z) (t : ℝ) :
    (∫ b, vertexInner U (W b + t • Z b) (W b + t • Z b) ∂law D) =
      (∫ b, vertexInner U (W b) (W b) ∂law D) +
        2 * t * (∫ b, vertexInner U (W b) (Z b) ∂law D) +
        t ^ 2 * (∫ b, vertexInner U (Z b) (Z b) ∂law D) := by
  simp only [vertexInner_square]
  have hi : Integrable (fun b => vertexInner U (W b) (W b) +
      2 * t * vertexInner U (W b) (Z b)) (law D) :=
    (hW.pair hW).add ((hW.pair hZ).const_mul (2 * t))
  rw [integral_add hi ((hZ.pair hZ).const_mul (t ^ 2)),
    integral_add (hW.pair hW) ((hW.pair hZ).const_mul _), integral_const_mul, integral_const_mul]

theorem abs_integral_vertexInner_le_sqrt (hW : VertexL2 D U W) (hZ : VertexL2 D U Z) :
    |∫ b, vertexInner U (W b) (Z b) ∂law D| ≤
      Real.sqrt (∫ b, vertexInner U (W b) (W b) ∂law D) *
      Real.sqrt (∫ b, vertexInner U (Z b) (Z b) ∂law D) := by
  apply abs_mixed_le (integral_nonneg fun _ => vertexInner_nonneg _ _)
    (integral_nonneg fun _ => vertexInner_nonneg _ _)
  intro t
  rw [← integral_vertex_square D U hW hZ]
  exact integral_nonneg fun _ => vertexInner_nonneg _ _

private theorem massiveEnergy_square (m ν : ℝ) (hW : VertexL2 D U W) (hZ : VertexL2 D U Z)
    (t : ℝ) :
    massiveEnergy D U m ν (fun b => W b + t • Z b) = massiveEnergy D U m ν W +
      2 * t * (m * (∫ b, vertexInner U (W b) (Z b) ∂law D) +
        ν * (∫ b, inner ℝ (gradient U (W b)) (gradient U (Z b)) ∂law D)) +
      t ^ 2 * massiveEnergy D U m ν Z := by
  unfold massiveEnergy
  rw [integral_vertex_square D U hW hZ]
  simp only [gradient_square]
  have hi : Integrable (fun b => ‖gradient U (W b)‖ ^ 2 +
      2 * t * inner ℝ (gradient U (W b)) (gradient U (Z b))) (law D) :=
    hW.gradSq.add ((hW.gradPair hZ).const_mul (2 * t))
  rw [integral_add hi (hZ.gradSq.const_mul (t ^ 2)),
    integral_add hW.gradSq ((hW.gradPair hZ).const_mul _), integral_const_mul, integral_const_mul]
  ring

/-- We compare the two expected energies in terms of the energy of the
difference and the energy of the reference function. -/
theorem abs_massiveEnergy_sub_le {m ν : ℝ} (hm : 0 < m) (hν : 0 < ν)
    (hW : VertexL2 D U W) (hZ : VertexL2 D U Z) :
    |massiveEnergy D U m ν W - massiveEnergy D U m ν Z| ≤
      massiveEnergy D U m ν (fun b => W b - Z b) + 2 * Real.sqrt (massiveEnergy D U m ν Z) *
        Real.sqrt (massiveEnergy D U m ν (fun b => W b - Z b)) := by
  let V := fun b => W b - Z b
  have hV : VertexL2 D U V := hW.sub hZ
  let I := m * (∫ b, vertexInner U (Z b) (V b) ∂law D) +
    ν * (∫ b, inner ℝ (gradient U (Z b)) (gradient U (V b)) ∂law D)
  have h₀ := massiveEnergy_nonneg D U (W := Z) hm hν
  have h₁ := massiveEnergy_nonneg D U (W := V) hm hν
  have hI : |I| ≤ Real.sqrt (massiveEnergy D U m ν Z) * Real.sqrt (massiveEnergy D U m ν V) := by
    apply abs_mixed_le h₀ h₁
    intro t
    dsimp only [I]
    rw [← massiveEnergy_square D U m ν hZ hV]
    exact massiveEnergy_nonneg D U hm hν
  have he : massiveEnergy D U m ν W =
      massiveEnergy D U m ν Z + 2 * I + massiveEnergy D U m ν V := by
    simpa only [one_smul, V, add_sub_cancel, mul_one, one_pow, one_mul, I] using
      massiveEnergy_square D U m ν hZ hV 1
  change _ ≤ massiveEnergy D U m ν V + 2 * _ * Real.sqrt (massiveEnergy D U m ν V)
  exact abs_le.mpr ⟨by linarith only [he, h₁, (abs_le.mp hI).1],
    by linarith only [he, (abs_le.mp hI).2]⟩

end
end SquareIce.FiniteCell.ShortInterval
