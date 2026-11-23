import SquareIce.InfiniteVolume.TiledResidualEnergy

/-!
# Coercive dual residual bounds for the exact tiled residual
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.Analysis.DissipativeSkewPair

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- The mass/coercivity upper bound for the exact inverse-`H` quadratic form.
The normalization is `H = lambda I - S`, with no extra factor two. -/
theorem hMinusEnergy_le_inv_mass_norm_sq {lambda : ℝ} (hlambda : 0 < lambda) (q : E) :
    P.hMinusEnergy hlambda q ≤ lambda⁻¹ * ‖q‖ ^ 2 := by
  let d : E := (P.hEquiv hlambda).symm q
  have hHq : P.H lambda d = q := P.H_apply_inverse hlambda q
  have hlower : lambda * ‖d‖ ^ 2 ≤ re ⟪q, d⟫_ℂ := by
    have h := P.hEnergy_lower lambda d
    rw [hHq] at h
    exact h
  have hre_le : re ⟪q, d⟫_ℂ ≤ ‖q‖ * ‖d‖ := by
    exact (le_abs_self _).trans ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm q d))
  by_cases hd : d = 0
  · have hq : q = 0 := by
      rw [← hHq, hd]
      simp
    simp [hMinusEnergy, hq]
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hcancel : lambda * ‖d‖ ≤ ‖q‖ := by
    apply le_of_mul_le_mul_right ?_ hdn
    calc
      (lambda * ‖d‖) * ‖d‖ = lambda * ‖d‖ ^ 2 := by ring
      _ ≤ re ⟪q, d⟫_ℂ := hlower
      _ ≤ ‖q‖ * ‖d‖ := hre_le
  have hdle : ‖d‖ ≤ ‖q‖ / lambda := by
    apply (le_div_iff₀ hlambda).mpr
    simpa only [mul_comm] using hcancel
  calc
    P.hMinusEnergy hlambda q = re ⟪q, d⟫_ℂ := rfl
    _ ≤ ‖q‖ * ‖d‖ := hre_le
    _ ≤ ‖q‖ * (‖q‖ / lambda) := mul_le_mul_of_nonneg_left hdle (norm_nonneg q)
    _ = lambda⁻¹ * ‖q‖ ^ 2 := by field_simp [hlambda.ne']

end
end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis

noncomputable section

/-- Any dissipative-skew massive dual energy on the actual joint `L²` space is
bounded by the physical tiled residual moment with the exact mass factor. -/
theorem tiledResidualZL2_hMinusEnergy_le
    {D : StationaryModel} {U : Rect}
    (P : DissipativeSkewPair (Lp ℂ 2 (jointLaw D U)))
    (G : FiniteRangeFaceField) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) (i : Axis) (x : Lattice)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    P.hMinusEnergy hlambda (tiledResidualZL2 D G U ν hν Q i x) ≤
      lambda⁻¹ * (∫ a, (tiledResidualZValue G U ν hν Q i a x) ^ 2
        ∂jointLaw D U) := by
  rw [← norm_tiledResidualZL2_sq D G U ν hν Q i x]
  exact P.hMinusEnergy_le_inv_mass_norm_sq hlambda _

/-- Horizontal dual residual estimate from the same `celiso` input.  The
rectangle-area loss is explicit, and no `H⁻¹` divergence norm or small-mass
response estimate is asserted. -/
theorem tiledResidualZL2_zero_hMinusEnergy_le_of_celiso
    {D : StationaryModel} {U : Rect}
    (P : DissipativeSkewPair (Lp ℂ 2 (jointLaw D U)))
    (G : FiniteRangeFaceField) (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) (x : Lattice)
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    ν * P.hMinusEnergy hlambda
        (tiledResidualZL2 D G U ν hν (FiniteCell.pair p (s • p)) 0 x) ≤
      2 * lambda⁻¹ * Rect.area U * (s * d) := by
  have hz := integral_residualZ_zero_sq_le_of_celiso D G U ν hν p hp x hceliso
  have hdual := tiledResidualZL2_hMinusEnergy_le P G ν hν
    (FiniteCell.pair p (s • p)) 0 x hlambda
  have hi : 0 ≤ lambda⁻¹ := inv_nonneg.mpr hlambda.le
  calc
    ν * P.hMinusEnergy hlambda
        (tiledResidualZL2 D G U ν hν (FiniteCell.pair p (s • p)) 0 x)
        ≤ ν * (lambda⁻¹ * (∫ a, (tiledResidualZValue G U ν hν
            (FiniteCell.pair p (s • p)) 0 a x) ^ 2 ∂jointLaw D U)) :=
      mul_le_mul_of_nonneg_left hdual hν.le
    _ = lambda⁻¹ * (ν * (∫ a, (tiledResidualZValue G U ν hν
        (FiniteCell.pair p (s • p)) 0 a x) ^ 2 ∂jointLaw D U)) := by ring
    _ ≤ lambda⁻¹ * (2 * Rect.area U * (s * d)) :=
      mul_le_mul_of_nonneg_left hz hi
    _ = 2 * lambda⁻¹ * Rect.area U * (s * d) := by ring

/-- Vertical dual residual estimate from the same `celiso` input.  The
rectangle-area loss is explicit, and no `H⁻¹` divergence norm or small-mass
response estimate is asserted. -/
theorem tiledResidualZL2_one_hMinusEnergy_le_of_celiso
    {D : StationaryModel} {U : Rect}
    (P : DissipativeSkewPair (Lp ℂ 2 (jointLaw D U)))
    (G : FiniteRangeFaceField) (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) (x : Lattice)
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    ν * P.hMinusEnergy hlambda
        (tiledResidualZL2 D G U ν hν (FiniteCell.pair p (s • p)) 1 x) ≤
      2 * lambda⁻¹ * Rect.area U * (s * d) := by
  have hz := integral_residualZ_one_sq_le_of_celiso D G U ν hν p hp x hceliso
  have hdual := tiledResidualZL2_hMinusEnergy_le P G ν hν
    (FiniteCell.pair p (s • p)) 1 x hlambda
  have hi : 0 ≤ lambda⁻¹ := inv_nonneg.mpr hlambda.le
  calc
    ν * P.hMinusEnergy hlambda
        (tiledResidualZL2 D G U ν hν (FiniteCell.pair p (s • p)) 1 x)
        ≤ ν * (lambda⁻¹ * (∫ a, (tiledResidualZValue G U ν hν
            (FiniteCell.pair p (s • p)) 1 a x) ^ 2 ∂jointLaw D U)) :=
      mul_le_mul_of_nonneg_left hdual hν.le
    _ = lambda⁻¹ * (ν * (∫ a, (tiledResidualZValue G U ν hν
        (FiniteCell.pair p (s • p)) 1 a x) ^ 2 ∂jointLaw D U)) := by ring
    _ ≤ lambda⁻¹ * (2 * Rect.area U * (s * d)) :=
      mul_le_mul_of_nonneg_left hz hi
    _ = 2 * lambda⁻¹ * Rect.area U * (s * d) := by ring

end
end SquareIce.InfiniteVolume.StationaryCellTrial
