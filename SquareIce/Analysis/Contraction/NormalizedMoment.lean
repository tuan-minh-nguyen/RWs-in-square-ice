import SquareIce.Analysis.Contraction.FinalExpectation

/-!
# Normalized coarse-operator moment in the one-scale contraction

At the normalized datum the actual dual-cell energy is the normalized
coarse quadratic form minus `2*‖p‖²`.  Nonnegativity of that energy and
Cauchy--Schwarz therefore bound its second moment by the operator moment
`M_n` used in `celdec`, without replacing the coarse operator by its error
from the identity.
-/

namespace SquareIce.FiniteCell.Grid

open SquareIce.CellGrid SquareIce.CellGrid.Rect
open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal

noncomputable section

set_option warningAsError true

/-- The normalized dual energy plus `2*‖p‖²` is exactly the quadratic
form of the actual normalized coarse operator at `(p,p)`. -/
theorem dualCellEnergy_normalized_add (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : t ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    dualCellEnergy U g ν hν (datumDiagonalScale t (pair p p)) + 2*‖p‖^2 =
      inner ℝ (pair p p) (normalizedCellCoarse U g ν hν t (pair p p)) := by
  rw [dualCellEnergy, cellDualGradient_energy]
  have hcross :
      inner ℝ (WithLp.fst (datumDiagonalScale t (pair p p)))
        (WithLp.snd (datumDiagonalScale t (pair p p))) = ‖p‖^2 := by
    simp only [datumDiagonalScale_fst, datumDiagonalScale_snd, withLp_fst_pair,
      withLp_snd_pair, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  have hdiag (X : Datum2) :
      inner ℝ (datumDiagonalScale t (pair p p)) X =
        inner ℝ (pair p p) (datumDiagonalScale t X) := by
    rw [show datumDiagonalScale t (pair p p) = pair (t • p) (t⁻¹ • p) from rfl,
      show datumDiagonalScale t X =
        pair (t • WithLp.fst X) (t⁻¹ • WithLp.snd X) from rfl]
    simp only [inner_pair_left, pair_fst, pair_snd,
      real_inner_smul_left, real_inner_smul_right]
    rfl
  have hnorm : inner ℝ (datumDiagonalScale t (pair p p))
      (coarseOperator ν hν (streamOperator U g) (datumConstant U)
        (potZero U) (solZero U) (datumDiagonalScale t (pair p p))) =
      inner ℝ (pair p p) (normalizedCellCoarse U g ν hν t (pair p p)) := by
    rw [show normalizedCellCoarse U g ν hν t (pair p p) =
      datumDiagonalScale t (coarseOperator ν hν (streamOperator U g)
        (datumConstant U) (potZero U) (solZero U)
          (datumDiagonalScale t (pair p p))) from rfl]
    exact hdiag _
  rw [hcross, sub_add_cancel, hnorm]

/-- The manuscript's pointwise normalized-energy bound, with the operator
norm of the normalized coarse matrix rather than its distance to `id`. -/
theorem dualCellEnergy_normalized_le (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : t ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    dualCellEnergy U g ν hν (datumDiagonalScale t (pair p p)) ≤
      2*‖normalizedCellCoarse U g ν hν t‖*‖p‖^2 := by
  let B := normalizedCellCoarse U g ν hν t
  let u := pair p p
  have henergy := dualCellEnergy_normalized_add U g ν hν ht p
  have hquad : inner ℝ u (B u) ≤ ‖B‖*‖u‖^2 := by
    calc
      inner ℝ u (B u) ≤ |inner ℝ u (B u)| := le_abs_self _
      _ ≤ ‖u‖*‖B u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖*(‖B‖*‖u‖) :=
        mul_le_mul_of_nonneg_left (B.le_opNorm u) (norm_nonneg u)
      _ = ‖B‖*‖u‖^2 := by ring
  have hu : ‖u‖^2 = 2*‖p‖^2 := by simp [u, norm_pair_sq]; ring
  rw [hu] at hquad
  change dualCellEnergy U g ν hν (datumDiagonalScale t (pair p p)) ≤
    2*‖B‖*‖p‖^2
  change dualCellEnergy U g ν hν (datumDiagonalScale t (pair p p)) +
    2*‖p‖^2 = inner ℝ u (B u) at henergy
  nlinarith only [henergy, hquad, sq_nonneg ‖p‖]

/-- Square-integrability of the normalized operator norm controls the
second moment of the literal normalized dual energy by `2*‖p‖²*M`. -/
theorem sqrt_integral_dualCellEnergy_normalized_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (U : Rect) (g : Ω → Face U → ℝ) (ν : ℝ) (hν : 0 < ν)
    {t : ℝ} (ht : t ≠ 0) (p : EuclideanSpace ℝ (Fin 2))
    (hE2 : MemLp (fun ω => dualCellEnergy U (g ω) ν hν
      (datumDiagonalScale t (pair p p))) 2 μ)
    (hM2 : MemLp (fun ω => ‖normalizedCellCoarse U (g ω) ν hν t‖) 2 μ) :
    Real.sqrt (∫ ω, (dualCellEnergy U (g ω) ν hν
      (datumDiagonalScale t (pair p p)))^2 ∂μ) ≤
      (2*‖p‖^2)*Real.sqrt (∫ ω,
        ‖normalizedCellCoarse U (g ω) ν hν t‖^2 ∂μ) := by
  let E := fun ω => dualCellEnergy U (g ω) ν hν
    (datumDiagonalScale t (pair p p))
  let M := fun ω => ‖normalizedCellCoarse U (g ω) ν hν t‖
  have hE0 : ∀ ω, 0 ≤ E ω := fun ω => dualCellEnergy_nonneg U (g ω) ν hν _
  have hpoint (ω : Ω) : E ω^2 ≤ ((2*‖p‖^2)*M ω)^2 := by
    have h := dualCellEnergy_normalized_le U (g ω) ν hν ht p
    change E ω ≤ 2*M ω*‖p‖^2 at h
    have hnon : 0 ≤ 2*‖p‖^2*M ω := by positivity
    nlinarith only [h, hE0 ω, hnon]
  have hE2Int : Integrable (fun ω => E ω^2) μ :=
    (memLp_two_iff_integrable_sq hE2.aestronglyMeasurable).1 hE2
  have hM2Int : Integrable (fun ω => M ω^2) μ :=
    (memLp_two_iff_integrable_sq hM2.aestronglyMeasurable).1 hM2
  have hsqInt : Integrable (fun ω => ((2*‖p‖^2)*M ω)^2) μ := by
    have heq : (fun ω => ((2*‖p‖^2)*M ω)^2) =
        (fun ω => (2*‖p‖^2)^2*M ω^2) := by
      funext ω
      ring
    rw [heq]
    exact hM2Int.const_mul _
  have hint : (∫ ω, E ω^2 ∂μ) ≤ ∫ ω, ((2*‖p‖^2)*M ω)^2 ∂μ :=
    integral_mono hE2Int hsqInt hpoint
  have hright : (∫ ω, ((2*‖p‖^2)*M ω)^2 ∂μ) =
      ((2*‖p‖^2)*Real.sqrt (∫ ω, M ω^2 ∂μ))^2 := by
    rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun ω => sq_nonneg (M ω)))]
    simp_rw [mul_pow]
    exact integral_const_mul _ _
  change Real.sqrt (∫ ω, E ω^2 ∂μ) ≤
    (2*‖p‖^2)*Real.sqrt (∫ ω, M ω^2 ∂μ)
  calc
    _ ≤ Real.sqrt (((2*‖p‖^2)*Real.sqrt (∫ ω, M ω^2 ∂μ))^2) :=
      Real.sqrt_le_sqrt (hint.trans_eq hright)
    _ = _ := Real.sqrt_sq (by positivity)

end

end SquareIce.FiniteCell.Grid
