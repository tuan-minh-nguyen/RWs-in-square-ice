/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualDirectDefect

/-!
# Conditional scalar residual defect

Under an explicitly supplied exact phase-averaged cell evaluation and a unit
potential datum, the direct fair-phase residual estimate specializes to
`s * d / 2` on either axis.  The cell evaluation is an input, not a proof or
construction of `celiso`.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoDuality.AEFourfoldChangingCell
open SquareIce.CelisoReversal.AEPhaseResponse
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoTranspose.DihedralObservable

noncomputable section

local instance directDefectScalarOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- If an exact expected scalar cell evaluation is independently supplied, the
new direct bound becomes `s * d / 2` on either axis.  The evaluation is an
explicit hypothesis, not a proof or construction of physical `celiso`. -/
theorem integral_augmentedResidualZ_sq_le_s_mul_d_div_two_of_phaseCentreResponse_eq
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hceliso : (∫ σ, centreResponse D.π (phaseObservable B σ) hN ν hν
      (FiniteCell.pair p (s • p)) (FiniteCell.pair p (s • p)) ∂phaseLaw) =
        2 * s + s * d / 2)
    (i : Axis) (x : Lattice) :
    ν * (∫ a, (augmentedResidualZValue B (squareRect N hN) ν hν
        (FiniteCell.pair p (s • p)) i a x) ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) ≤ s * d / 2 := by
  have hpq : inner ℝ (WithLp.fst (FiniteCell.pair p (s • p)))
      (WithLp.snd (FiniteCell.pair p (s • p))) = s := by
    change inner ℝ p (s • p) = s
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    ring
  have h := augmentedResidualZ_sq_le_phaseCentreResponse
    B hs hN ν hν (FiniteCell.pair p (s • p)) i x
  rw [hceliso, hpq] at h
  calc
    _ ≤ 2 * s + s * d / 2 - 2 * s := h
    _ = s * d / 2 := by ring

end
end SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
