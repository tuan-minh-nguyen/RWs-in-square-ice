import SquareIce.Analysis.Occupation.AugmentedField
import SquareIce.Analysis.Comparison.LongCorrectorInsertion

/-! # The normalized quadratic form and the cells incident to the origin -/

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.O3LocalDependence
open SquareIce.FiniteCell.Grid

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- For the datum of Proposition 6.12 we estimate the error by applying the
operator norm to the normalized four-vector. No symmetry assumption on
the law is needed. -/
theorem local_mean_energy_error {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {U : Rect}
    (g : FiniteRangeMap α (Face U → ℝ)) {s ε : ℝ} (hs : 0 < s)
    (p : EuclideanSpace ℝ (Fin 2)) :
    let B : Mat := fun i j => ∫ ω, normalizedCellMatrix4 U (g.toFun ω) 1 one_pos
      (Real.sqrt s)⁻¹ i j ∂μ
    let P := pair p (s • p)
    ‖B - 1‖ ≤ ε →
      |(∫ ω, inner ℝ P (CelisoDuality.cellCoarse U (g.toFun ω) 1 one_pos P) ∂μ) -
        2 * s * ‖p‖ ^ 2| ≤ s * (2 * ε * ‖p‖ ^ 2) := by
  intro B P hB
  let Z := normalizedTileDatum s P
  let x := Z.ofLp
  let A := fun ω => normalizedCellMatrix4 U (g.toFun ω) 1 one_pos (Real.sqrt s)⁻¹
  have hx : x = datum2Coordinates (datumDiagonalScale (Real.sqrt s) P) := by
    funext i
    simp [x, Z, normalizedTileDatum, datum2Coordinates]
  have hi : datumDiagonalScale (Real.sqrt s)⁻¹ (datumDiagonalScale (Real.sqrt s) P) = P := by
    apply pair_ext <;> simp [smul_smul, (Real.sqrt_pos.mpr hs).ne']
  have hval (ω : α) : inner ℝ P (CelisoDuality.cellCoarse U (g.toFun ω) 1 one_pos P) =
      star x ⬝ᵥ (A ω *ᵥ x) := by
    rw [hx, normalizedCellMatrix4_quadratic, normalizedCellCoarse_inner_self, hi]
  have hmean : (∫ ω, star x ⬝ᵥ (A ω *ᵥ x) ∂μ) =
      inner ℝ Z (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) B Z) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM,
      dotProduct_comm (B *ᵥ Z.ofLp)]
    change _ = star x ⬝ᵥ (B *ᵥ x)
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hij (i j : Fin 4) : Integrable (fun ω => star x i * (A ω i j * x j)) μ :=
      ((g.integrable_comp (fun f => normalizedCellMatrix4 U f 1 one_pos
        (Real.sqrt s)⁻¹ i j)).mul_const (x j)).const_mul (star x i)
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hij i j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hij i j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, integral_mul_const]
  have hnorm : ‖Z‖ ^ 2 = 2 * s * ‖p‖ ^ 2 := by
    rw [norm_normalizedTileDatum_sq hs.le]
    change s * ‖p‖ ^ 2 + s⁻¹ * ‖s • p‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    field_simp
    ring
  let T := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (B - 1)
  have hT : ‖T‖ ≤ ε := (Matrix.l2_opNorm_toEuclideanCLM _).trans_le hB
  have hcenter : inner ℝ Z (T Z) =
      inner ℝ Z (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) B Z) - 2 * s * ‖p‖ ^ 2 := by
    simp [T, map_sub, inner_sub_right, hnorm]
  simp_rw [hval]
  rw [hmean, ← hcenter, ← Real.norm_eq_abs]
  calc
    _ ≤ ‖Z‖ * ‖T Z‖ := norm_inner_le_norm _ _
    _ ≤ ‖Z‖ * (ε * ‖Z‖) := mul_le_mul_of_nonneg_left
      ((T.le_opNorm Z).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg Z))) (norm_nonneg Z)
    _ = ε * ‖Z‖ ^ 2 := by ring
    _ = _ := by rw [hnorm]; ring

/-- With phase fixed we determine the face data in any cell incident to
the origin from the arrows in a single box. -/
theorem planar_incident_cell_agreement (R : ℝ) (U : Rect) (hU : U.m = U.n)
    (hR : (U.m : ℝ) ≤ R) (σ : Phase) (v : Vertex U)
    {ω η : Environment} (h : BoxArrowAgreement (7 * ⌈R⌉₊) ω η) :
    let z : Lattice := 0 - ((v.1.val : ℤ), (v.2.val : ℤ))
    let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) U z
    g.toFun (ω, σ) = g.toFun (η, σ) := by
  intro z g
  apply cellData_eq_of_boxArrowAgreement
  intro y hy₁ hy₂
  have hceil : U.m ≤ ⌈R⌉₊ := by exact_mod_cast (hR.trans (Nat.le_ceil R))
  have hv₁ : v.1.val < U.m + 1 := v.1.isLt
  have hv₂ : v.2.val < U.n + 1 := v.2.isLt
  have hm := U.hm
  apply h (y + z) <;>
    simp only [z, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_zero, Prod.snd_zero, abs_le] at * <;> omega

end
end SquareIce.FiniteCell.ShortInterval
