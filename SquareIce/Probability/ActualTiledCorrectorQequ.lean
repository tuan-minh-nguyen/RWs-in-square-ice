import SquareIce.InfiniteVolume.ActualTiledResidualHdecomp

/-!
# Exact zero-mass corrector equation for the actual tiled trial

The existing scaled-stream residual has its symmetric-rate parameter `ν` in
`m I + ν D*D + B_h`.  Thus the original, unscaled square-ice generator occurs at
`m = 0`, `ν = 1`, not at `ν = 1/2`.  This module makes that normalization
explicit and specializes the accepted actual-tiled `hdecomp` identity to the
left side `-2 (Φ_ξ + 𝒢u)` occurring in `qequ`.

The right side contains the literal two-component tiled residual divergence
and the accepted full-minus-cutoff omitted residual.  No arbitrary banded
corrector is substituted.  The omitted residual is deliberately kept intact:
this file does not assert its still-separate decomposition into a scalar tail
`v_R` plus the divergence of an `L²` current `c_n`, nor any occupation or
asymptotic estimate.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

/-- At zero mass and symmetric rate one, the scaled stream equation error is
exactly `-2(Φ_ξ + 𝒢u)`.  This is operator algebra for the original generator;
there is no mass parameter left in the statement. -/
theorem scaledStreamResidual_zero_one_eq_neg_two_driftXi_add_generator
    (D : StationaryModel) (xi : Axis → ℝ) (u : D.H) :
    D.scaledStreamResidual 0 1 xi u =
      -(2 : ℂ) • (D.driftXi xi + D.G u) := by
  unfold StationaryModel.scaledStreamResidual
    StationaryModel.scaledStreamMassiveOperator
  norm_num only [Complex.ofReal_zero, Complex.ofReal_one, zero_smul, zero_add,
    one_smul]
  rw [D.faceMap_adjoint_comp_eq_neg_two_symmetricPart,
    D.fullStream_eq_neg_two_skewPart, D.fullForcing_eq_neg_two_driftXi]
  rw [← D.symmetricPart_add_skewPart]
  simp only [add_apply, smul_apply]
  module

/-- **Consolidated actual `qequ` identity.**  For the literal environment
marginal of the tiled cell corrector, the original generator residual is the
exact full-minus-cutoff omitted residual plus the divergence of the actual
two-component tiled residual.  The constant datum forcing is included in
`omittedResidual`, not discarded. -/
theorem environmentMarginalBridge_qequ_actualOmittedResidual
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect) (P : Datum2) :
    -(2 : ℂ) •
        (D.driftXi (fun i => (WithLp.fst P).ofLp i) +
          D.G (environmentMarginalBridge D G U 1 one_pos P).trial) =
      omittedResidual D (StationaryModel.cutoffFace D G)
          (fun i => (WithLp.fst P).ofLp i)
          (environmentMarginalTrialL4 D G U 1 one_pos P) +
        forwardDivergence D
          (environmentMarginalBridge D G U 1 one_pos P).residualZero
          (environmentMarginalBridge D G U 1 one_pos P).residualOne := by
  dsimp only
  have h := environmentMarginalBridge_scaledStreamResidual_hdecomp_omittedResidual
    D G U 1 one_pos P 0
  rw [scaledStreamResidual_zero_one_eq_neg_two_driftXi_add_generator] at h
  simpa only [Nat.cast_zero, Complex.ofReal_zero, zero_smul, zero_add,
    Nat.cast_one, Complex.ofReal_one, one_smul, add_comm] using h

/-- The coordinate-unit form of the actual local drift is precisely `Φ_i`. -/
theorem driftXi_unitVector (D : StationaryModel) (i : Axis) :
    D.driftXi (Rect.unitVector i) = D.phi i := by
  fin_cases i <;> simp [StationaryModel.driftXi, Rect.unitVector]

/-- The same identity with arbitrary scalar direction `xi`.  This form exposes
all four actual terms without requiring `xi` to agree with the cell datum.
The forcing and trial-stream tails remain separate and explicit. -/
theorem environmentMarginalBridge_qequ_actual_sub_cutoff
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (P : Datum2) (xi : Axis → ℝ) :
    -(2 : ℂ) •
        (D.driftXi xi + D.G (environmentMarginalBridge D G U 1 one_pos P).trial) =
      ((D.fullStream (environmentMarginalBridge D G U 1 one_pos P).trial -
          streamOperator D (cutoffFace D G)
            (environmentMarginalBridge D G U 1 one_pos P).trial) +
        (D.fullForcing xi - cutoffForcing D G
          (fun i => (WithLp.fst P).ofLp i))) +
        forwardDivergence D
          (environmentMarginalBridge D G U 1 one_pos P).residualZero
          (environmentMarginalBridge D G U 1 one_pos P).residualOne := by
  dsimp only
  have h := environmentMarginalBridge_scaledStreamResidual_actual_cutoff
    D G U 1 one_pos P 0 xi
  rw [scaledStreamResidual_zero_one_eq_neg_two_driftXi_add_generator] at h
  rw [tiledCutoffFace_eq_actualCutoffFace D G] at h
  simpa only [Nat.cast_zero, Complex.ofReal_zero, zero_smul, zero_add,
    Nat.cast_one, Complex.ofReal_one, one_smul, add_comm] using h

/-- Axis form of the zero-mass actual-cell equation.  The walk direction is
`unitVector i`, while the cell datum is kept independent and explicit in the
cutoff forcing. -/
theorem environmentMarginalBridge_qequ_axis_actual_sub_cutoff
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (P : Datum2) (i : Axis) :
    -(2 : ℂ) •
        (D.phi i + D.G (environmentMarginalBridge D G U 1 one_pos P).trial) =
      ((D.fullStream (environmentMarginalBridge D G U 1 one_pos P).trial -
          streamOperator D (cutoffFace D G)
            (environmentMarginalBridge D G U 1 one_pos P).trial) +
        (D.fullForcing (Rect.unitVector i) - cutoffForcing D G
          (fun j => (WithLp.fst P).ofLp j))) +
        forwardDivergence D
          (environmentMarginalBridge D G U 1 one_pos P).residualZero
          (environmentMarginalBridge D G U 1 one_pos P).residualOne := by
  rw [← driftXi_unitVector D i]
  exact environmentMarginalBridge_qequ_actual_sub_cutoff D G U P
    (Rect.unitVector i)

/-- If the exact omitted residual is subsequently split into a scalar tail and
an `L²` current divergence, the preceding identity becomes literally
`-2(Φ_ξ+𝒢u) = v + ∇*(z+c)`.  This corollary introduces no decomposition: its
single hypothesis is exactly the remaining current-representation input. -/
theorem environmentMarginalBridge_qequ_of_omittedResidual_split
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect) (P : Datum2)
    (v c0 c1 : D.H)
    (hsplit :
      omittedResidual D (StationaryModel.cutoffFace D G)
          (fun i => (WithLp.fst P).ofLp i)
          (environmentMarginalTrialL4 D G U 1 one_pos P) =
        v + forwardDivergence D c0 c1) :
    -(2 : ℂ) •
        (D.driftXi (fun i => (WithLp.fst P).ofLp i) +
          D.G (environmentMarginalBridge D G U 1 one_pos P).trial) =
      v + forwardDivergence D
        ((environmentMarginalBridge D G U 1 one_pos P).residualZero + c0)
        ((environmentMarginalBridge D G U 1 one_pos P).residualOne + c1) := by
  rw [environmentMarginalBridge_qequ_actualOmittedResidual D G U P, hsplit]
  have hdiv : forwardDivergence D
      ((environmentMarginalBridge D G U 1 one_pos P).residualZero + c0)
      ((environmentMarginalBridge D G U 1 one_pos P).residualOne + c1) =
      forwardDivergence D
        (environmentMarginalBridge D G U 1 one_pos P).residualZero
        (environmentMarginalBridge D G U 1 one_pos P).residualOne +
      forwardDivergence D c0 c1 := by
    simp only [D.forwardDivergence_eq, map_add]
    abel
  rw [hdiv]
  abel

end

end SquareIce.InfiniteVolume.StationaryCellTrial
