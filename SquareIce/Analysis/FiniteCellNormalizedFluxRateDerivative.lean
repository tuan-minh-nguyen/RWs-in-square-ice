/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.FiniteCellCoarsePolarizedDerivative
import SquareIce.Analysis.CellIsotropicFiniteTrial

/-!
# Differentiated coefficient-one normalization of a finite-cell rate

For a nonzero datum, strict positivity of the native coarse quadratic follows
from the mean-datum identity of the minimizing pair.  This makes the
reciprocal coarse rate legitimate rather than a formal inverse at zero.

If `q ν` is the coarse quadratic, its coefficient-one normalized rate is
`q 1 / q ν`.  We differentiate this rate at arbitrary positive mass and then
specialize to mass one, using the exact potential/raw-residual envelope
formula.  On a pure flux datum with zero stream, the normalized rate is
literally `ν`; this is a normalization check, not an isotropy assertion for
nonzero streams.
-/

namespace SquareIce.FiniteCell.NormalizedFluxRateDerivative

noncomputable section

open scoped BigOperators InnerProductSpace Topology
open Filter TopologicalSpace Set
open SquareIce SquareIce.FiniteCell SquareIce.CellGrid
open SquareIce.FiniteCell.MassDerivative
open SquareIce.FiniteCell.PositiveMassDerivative
open SquareIce.FiniteCell.CellIsotropy

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

/-- The coarse quadratic is strictly positive at every nonzero datum when
constant data are recovered by a mean map vanishing on the variation spaces.
No skew-adjointness, scalarity or isotropy is needed. -/
theorem coarseOperator_quadratic_pos_of_ne_zero (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D)
    (U S : Submodule ℝ E) (hmc : ∀ d, m (c d) = d)
    (hmU : ∀ u ∈ U, m u = 0) (hmS : ∀ j ∈ S, m j = 0)
    (Q : PairSpace D) (hQ : Q ≠ 0) :
    0 < inner ℝ Q (coarseOperator ν hν K c U S Q) := by
  rcases eq_or_lt_of_le (Response.coarseOperator_quadratic_nonneg
    ν hν K c U S Q) with heq | hpos
  · exfalso
    have henergy : streamEnergy ν K (primalMinimizer ν hν K c U S Q) = 0 := by
      rw [← coarseOperator_energy ν hν K c U S Q]
      exact heq.symm
    have hfirst : ν * ‖WithLp.fst (primalMinimizer ν hν K c U S Q)‖ ^ 2 = 0 := by
      have hfirst' : 0 ≤ ν * ‖WithLp.fst
          (primalMinimizer ν hν K c U S Q)‖ ^ 2 :=
        mul_nonneg hν.le (sq_nonneg _)
      have hsecond : 0 ≤ ν⁻¹ * ‖WithLp.snd
          (primalMinimizer ν hν K c U S Q) -
          K (WithLp.fst (primalMinimizer ν hν K c U S Q))‖ ^ 2 :=
        mul_nonneg (inv_nonneg.mpr hν.le) (sq_nonneg _)
      unfold streamEnergy at henergy
      linarith
    have hsecond : ν⁻¹ * ‖WithLp.snd (primalMinimizer ν hν K c U S Q) -
        K (WithLp.fst (primalMinimizer ν hν K c U S Q))‖ ^ 2 = 0 := by
      have hfirst' : 0 ≤ ν * ‖WithLp.fst
          (primalMinimizer ν hν K c U S Q)‖ ^ 2 :=
        mul_nonneg hν.le (sq_nonneg _)
      unfold streamEnergy at henergy
      linarith
    have hF : WithLp.fst (primalMinimizer ν hν K c U S Q) = 0 := by
      have hsq : ‖WithLp.fst (primalMinimizer ν hν K c U S Q)‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hfirst).resolve_left hν.ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hR : WithLp.snd (primalMinimizer ν hν K c U S Q) -
        K (WithLp.fst (primalMinimizer ν hν K c U S Q)) = 0 := by
      have hsq : ‖WithLp.snd (primalMinimizer ν hν K c U S Q) -
          K (WithLp.fst (primalMinimizer ν hν K c U S Q))‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hsecond).resolve_left (inv_ne_zero hν.ne')
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hJ : WithLp.snd (primalMinimizer ν hν K c U S Q) = 0 := by
      rw [hF, map_zero, sub_zero] at hR
      exact hR
    have hX : primalMinimizer ν hν K c U S Q = 0 := by
      apply pair_ext <;> simp [hF, hJ]
    have hm := meanMap_primalMinimizer ν hν K c m U S hmc hmU hmS Q
    rw [hX, map_zero] at hm
    exact hQ hm.symm
  · exact hpos

/-- Literal rectangular-grid strict positivity; every mean/datum premise is
 discharged by the native weighted-grid lemmas. -/
theorem grid_coarseQuadratic_pos_of_ne_zero (R : Rect) (h : R.Face → ℝ)
    {ν : ℝ} (hν : 0 < ν) (Q : PairSpace (EuclideanSpace ℝ (Fin 2)))
    (hQ : Q ≠ 0) :
    0 < inner ℝ Q (coarseOperator ν hν (Rect.streamOperator R h)
      (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q) := by
  exact coarseOperator_quadratic_pos_of_ne_zero ν hν (Rect.streamOperator R h)
    (FiniteCell.Grid.datumConstant R) (FiniteCell.Grid.datumMean R)
    (Rect.potZero R) (Rect.solZero R) (FiniteCell.Grid.datum_mean_constant R)
    (FiniteCell.Grid.datum_mean_potZero R) (FiniteCell.Grid.datum_mean_solZero R)
    Q hQ

/-- The rate normalized to one at coefficient one has an exact derivative at
every positive mass.  Both the minimizing potential and the raw residual at
that mass occur in the numerator; no minimizer derivative is assumed. -/
theorem hasDerivAt_grid_coefficientOneNormalizedRate_of_ne_zero
    (R : Rect) (h : R.Face → ℝ) (Q : PairSpace (EuclideanSpace ℝ (Fin 2)))
    (hQ : Q ≠ 0) {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    HasDerivAt (fun ν =>
      coarseQuadraticAtUnitExtension (Rect.streamOperator R h)
        (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q 1 *
      (coarseQuadraticAtUnitExtension (Rect.streamOperator R h)
        (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q ν)⁻¹)
      (coarseQuadraticAtUnitExtension (Rect.streamOperator R h)
        (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q 1 *
        (-(‖WithLp.fst (primalMinimizer ν₀ hν₀ (Rect.streamOperator R h)
          (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q)‖ ^ 2 -
        (ν₀ ^ 2)⁻¹ * ‖WithLp.snd (primalMinimizer ν₀ hν₀ (Rect.streamOperator R h)
          (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q) -
          (Rect.streamOperator R h) (WithLp.fst (primalMinimizer ν₀ hν₀
            (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
            (Rect.potZero R) (Rect.solZero R) Q))‖ ^ 2) /
        (coarseQuadraticAtUnitExtension (Rect.streamOperator R h)
          (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q ν₀) ^ 2))
      ν₀ := by
  have hpos := grid_coarseQuadratic_pos_of_ne_zero R h hν₀ Q hQ
  have hne : coarseQuadraticAtUnitExtension (Rect.streamOperator R h)
      (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q ν₀ ≠ 0 := by
    rw [MassDerivative.coarseQuadraticAtUnitExtension]
    simp only [dif_pos hν₀]
    exact ne_of_gt hpos
  exact (hasDerivAt_coarseQuadraticAtUnitExtension_of_pos
    (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
    (Rect.potZero R) (Rect.solZero R) Q hν₀).inv hne |>.const_mul _

/-- At coefficient one the normalized derivative is the negative envelope
derivative divided by the positive unit-mass coarse energy. -/
theorem hasDerivAt_grid_coefficientOneNormalizedRate_at_one_of_ne_zero
    (R : Rect) (h : R.Face → ℝ) (Q : PairSpace (EuclideanSpace ℝ (Fin 2)))
    (hQ : Q ≠ 0) :
    HasDerivAt (fun ν =>
      coarseQuadraticAtUnitExtension (Rect.streamOperator R h)
        (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q 1 *
      (coarseQuadraticAtUnitExtension (Rect.streamOperator R h)
        (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q ν)⁻¹)
      (-(‖WithLp.fst (primalMinimizer 1 one_pos (Rect.streamOperator R h)
          (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q)‖ ^ 2 -
        ‖WithLp.snd (primalMinimizer 1 one_pos (Rect.streamOperator R h)
          (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q) -
          (Rect.streamOperator R h) (WithLp.fst (primalMinimizer 1 one_pos
            (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
            (Rect.potZero R) (Rect.solZero R) Q) )‖ ^ 2) /
        coarseQuadraticAtUnitExtension (Rect.streamOperator R h)
          (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q 1) 1 := by
  have hd := hasDerivAt_grid_coefficientOneNormalizedRate_of_ne_zero
    R h Q hQ one_pos
  have hpos := grid_coarseQuadratic_pos_of_ne_zero R h one_pos Q hQ
  have hne : coarseQuadraticAtUnitExtension (Rect.streamOperator R h)
      (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q 1 ≠ 0 := by
    rw [MassDerivative.coarseQuadraticAtUnitExtension]
    simp only [dif_pos one_pos]
    exact ne_of_gt hpos
  convert hd using 1
  all_goals norm_num
  field_simp [hne]

/-- Zero-stream normalization check on a nonzero pure flux datum: the exact
coefficient-one normalized reciprocal rate is the mass itself. -/
theorem zeroStream_coefficientOneNormalizedRate (R : Rect)
    (q : EuclideanSpace ℝ (Fin 2)) (hq : q ≠ 0) {ν : ℝ} (hν : 0 < ν) :
    coarseQuadraticAtUnitExtension (Rect.streamOperator R (fun _ => 0))
        (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R)
        (pair 0 q) 1 *
      (coarseQuadraticAtUnitExtension (Rect.streamOperator R (fun _ => 0))
        (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R)
        (pair 0 q) ν)⁻¹ = ν := by
  have hnorm : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  rw [MassDerivative.coarseQuadraticAtUnitExtension,
    MassDerivative.coarseQuadraticAtUnitExtension]
  simp only [dif_pos hν, dif_pos one_pos]
  rw [grid_coarseQuadratic_zero R 1 one_pos, grid_coarseQuadratic_zero R ν hν]
  simp only [withLp_fst_pair, withLp_snd_pair, norm_zero, inv_one, one_mul]
  field_simp [hν.ne', hnorm]
  ring

end
end SquareIce.FiniteCell.NormalizedFluxRateDerivative
