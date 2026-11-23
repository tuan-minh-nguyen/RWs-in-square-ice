import SquareIce.InfiniteVolume.ActualTiledCorrectorSubstrate
import SquareIce.Probability.FullPlaneWalk

/-!
# Exact one-step bracket density of the tiled cellular corrector

The corrected scalar along the square-ice outgoing-edge skeleton uses the
literal zero-boundary tiled cell potential. Its forward and backward jumps
are respectively `F_i(x)` and `-F_i(x-e_i)`, where `F=p+∇u` is the actual
local minimizing field. Consequently the predictable quadratic-variation
density is the outgoing rate against the squared corrected jump, with no
extra symmetrization. The factor two below is the actual Poisson clock rate;
the skeleton weights are `currentRate / 2`.

This is the pointwise cellular input to `qbrack`. It does not construct the
continuous-time martingale, identify the residual cell-average error with
`d_r^p` and `g_r^p`, or take a diffusive limit.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.FullPlaneWalk

noncomputable section

local instance bracketOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The cell corrector on the augmented environment seen from lattice point
`x`. The grid offset is translated together with the arrows. -/
def tiledSeenCorrector (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  tiledPotentialValue G U ν hν P (jointTranslate U x a) 0

/-- Evaluation in the seen environment is the original tiled potential at
`x`; this uses its proved joint translation covariance. -/
theorem tiledSeenCorrector_eq (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) :
    tiledSeenCorrector G U ν hν P a x = tiledPotentialValue G U ν hν P a x := by
  have h := tiledPotentialValue_translate G U ν hν P x x a
  simpa [tiledSeenCorrector] using h

/-- One outgoing-edge jump of the actual scalar `p·X+u(η)`. The two signs
are those of the physical forward and backward spatial jumps. -/
def tiledCorrectedChoiceJump (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) : Choice → ℝ
  | (i, true) =>
      (WithLp.fst P).ofLp i + tiledSeenCorrector G U ν hν P a (x + step i) -
        tiledSeenCorrector G U ν hν P a x
  | (i, false) =>
      -(WithLp.fst P).ofLp i + tiledSeenCorrector G U ν hν P a (x - step i) -
        tiledSeenCorrector G U ν hν P a x

/-- A forward corrected jump is exactly the full minimizing field `F=p+∇u`. -/
theorem tiledCorrectedChoiceJump_forward (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) (i : Axis) :
    tiledCorrectedChoiceJump G U ν hν P a x (i, true) =
      tiledMinimizingValue G U ν hν P i a x := by
  rw [tiledMinimizingValue_eq_datum_add_gradient]
  simp only [tiledCorrectedChoiceJump, tiledSeenCorrector_eq, tiledGradientValue]
  ring

/-- A backward corrected jump is minus the full field at the tail of the edge. -/
theorem tiledCorrectedChoiceJump_backward (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) (i : Axis) :
    tiledCorrectedChoiceJump G U ν hν P a x (i, false) =
      -tiledMinimizingValue G U ν hν P i a (x - step i) := by
  rw [tiledMinimizingValue_eq_datum_add_gradient]
  simp only [tiledCorrectedChoiceJump, tiledSeenCorrector_eq, tiledGradientValue,
    sub_add_cancel]
  ring

/-- The pointwise predictable-bracket density for the corrected scalar. The
backward arrow and field are evaluated at the tail `x-e_i`, as in `qbrack`. -/
def tiledPredictableBracketDensity (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  ∑ i : Axis,
    (currentForwardRate a.1 x i * (tiledMinimizingValue G U ν hν P i a x) ^ 2 +
      currentBackwardRate a.1 x i *
        (tiledMinimizingValue G U ν hν P i a (x - step i)) ^ 2)

/-- Second moment of one corrected jump under the outgoing-square-ice
skeleton weights. -/
def tiledCorrectedChoiceSecondMoment (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  ∑ c : Choice, (currentRate a.1 x c / 2) *
    (tiledCorrectedChoiceJump G U ν hν P a x c) ^ 2

/-- The rate-two continuous-time bracket is twice the second moment under the
outgoing-edge skeleton weights `currentRate / 2`. -/
theorem two_mul_tiledCorrectedChoiceSecondMoment
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) :
    2 * tiledCorrectedChoiceSecondMoment G U ν hν P a x =
      tiledPredictableBracketDensity G U ν hν P a x := by
  classical
  unfold tiledCorrectedChoiceSecondMoment tiledPredictableBracketDensity
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  simp only [currentRate, tiledCorrectedChoiceJump_forward,
    tiledCorrectedChoiceJump_backward, neg_sq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

/-- Annealed form of the one-step bracket identity under the actual stationary
law and its independent grid-offset law. This is one time step only: it makes
no assertion about a time-integrated limit. -/
theorem annealed_two_mul_tiledCorrectedChoiceSecondMoment
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    2 * (∫ a, tiledCorrectedChoiceSecondMoment G U ν hν P a x ∂jointLaw D U) =
      ∫ a, tiledPredictableBracketDensity G U ν hν P a x ∂jointLaw D U := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  exact two_mul_tiledCorrectedChoiceSecondMoment G U ν hν P a x

/-- Ice-rule expansion of the bracket density, retaining the literal arrows
and the factors `1/2` in the outgoing rates. -/
theorem tiledPredictableBracketDensity_eq_ice
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) :
    tiledPredictableBracketDensity G U ν hν P a x =
      (1 / 2 : ℝ) * ∑ i : Axis,
        ((1 + (arrow i a.1 x : ℝ)) * (tiledMinimizingValue G U ν hν P i a x) ^ 2 +
          (1 - (arrow i a.1 (x - step i) : ℝ)) *
            (tiledMinimizingValue G U ν hν P i a (x - step i)) ^ 2) := by
  unfold tiledPredictableBracketDensity currentForwardRate currentBackwardRate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

/-- Split the bracket into its vertex-symmetric part and the stated negative
half backward-divergence of the arrow-weighted squared full field. -/
theorem tiledPredictableBracketDensity_eq_symmetric_sub_divergence
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) :
    tiledPredictableBracketDensity G U ν hν P a x =
      (1 / 2 : ℝ) * ∑ i : Axis,
        ((tiledMinimizingValue G U ν hν P i a x) ^ 2 +
          (tiledMinimizingValue G U ν hν P i a (x - step i)) ^ 2) -
      (1 / 2 : ℝ) * currentDivergenceData
        (fun i y => (arrow i a.1 y : ℝ) *
          (tiledMinimizingValue G U ν hν P i a y) ^ 2) x := by
  rw [tiledPredictableBracketDensity_eq_ice]
  simp only [currentDivergenceData, Fin.sum_univ_two]
  ring

/-- The cellular bracket density is nonnegative; neither ellipticity nor an
extra lower bound on the two active ice rates is assumed. -/
theorem tiledPredictableBracketDensity_nonneg
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) :
    0 ≤ tiledPredictableBracketDensity G U ν hν P a x := by
  unfold tiledPredictableBracketDensity
  apply Finset.sum_nonneg
  intro i _hi
  exact add_nonneg
    (mul_nonneg (currentForwardRate_nonneg a.1 x i) (sq_nonneg _))
    (mul_nonneg (currentBackwardRate_nonneg a.1 x i) (sq_nonneg _))

end

end SquareIce.InfiniteVolume.StationaryCellTrial
