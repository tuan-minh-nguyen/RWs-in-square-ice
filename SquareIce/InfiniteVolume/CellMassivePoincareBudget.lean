import SquareIce.InfiniteVolume.ScaledResponseGate
import SquareIce.InfiniteVolume.TiledResidualAreaUniform
import SquareIce.Analysis.ActualSmallMassAssembly
import SquareIce.InfiniteVolume.CelenerLift

/-!
# Poincare and `celiso` budgets for the massive tiled response

This file combines three already proved, actual-statement ingredients:
`stationary_tiledPotential_sq_le_gradient`, the exact scaled residual gate,
and the area-uniform `celiso` estimate for the two physical residual moments.
The mass and residual-current terms are thereby controlled without a rectangle
area loss.  The omitted strong-stream term is deliberately left unevaluated.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.FullPlaneWalk

noncomputable section

variable {D : StationaryModel} {G : FiniteRangeFaceField} {U : Rect}
  {ν : ℝ} {hν : 0 < ν} {Q : Datum2}
  (B : TiledResidualArrowBridge D G U ν hν Q)

/-- Poincare eliminates the potential moment from the actual primal trial
energy.  The coefficient is exactly `2*lambda*U.m^2 + nu`. -/
theorem two_scaleSymmetric_hEnergy_trial_le_poincare_gradient
    {lambda : ℝ} (hlambda : 0 < lambda) :
    2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hEnergy lambda B.trial ≤
      (2 * lambda * (U.m : ℝ) ^ 2 + ν) *
        (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) Q)‖ ^ 2 ∂jointLaw D U) := by
  have h := B.two_scaleSymmetric_hEnergy_trial_le_offset
    (m := 2 * lambda) (by positivity)
  rw [show 2 * lambda / 2 = lambda by ring] at h
  have hp := stationary_tiledPotential_sq_le_gradient D G U ν hν Q
  rw [← integral_tiledGradient_energy D G U ν hν Q] at hp
  calc
    2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hEnergy lambda B.trial ≤
        2 * lambda * (∫ a, (tiledPotentialValue G U ν hν Q a 0) ^ 2
          ∂jointLaw D U) +
          ν * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
            (fieldCellFaceData G U a 0) Q)‖ ^ 2 ∂jointLaw D U) := h
    _ ≤ 2 * lambda * ((U.m : ℝ) ^ 2 *
          (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
            (fieldCellFaceData G U a 0) Q)‖ ^ 2 ∂jointLaw D U)) +
          ν * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
            (fieldCellFaceData G U a 0) Q)‖ ^ 2 ∂jointLaw D U) := by
      gcongr
    _ = _ := by ring

/-- Poincare also eliminates the potential moment from the exact dual
residual.  Both remaining nonnegative summands retain their gate constants. -/
theorem two_scaled_hMinusEnergy_actualResidual_le_poincare_gradient
    {lambda : ℝ} (hlambda : 0 < lambda) (xi : Axis → ℝ)
    (psi : StreamBoundedFace D) (u4 : Lp ℂ 4 D.π)
    (hdecomp : D.scaledStreamResidual (2 * lambda) ν xi B.trial =
        ((2 * lambda : ℝ) : ℂ) • B.trial +
          ((ν : ℂ) • forwardDivergence D B.residualZero B.residualOne +
            streamOperator D psi (fourToTwo D u4))) :
    2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hMinusEnergy hlambda
        ((D.dissipativeSkewPair.scaleSymmetric ν hν.le).minus lambda B.trial -
          D.driftXi xi) ≤
      4 * lambda * (U.m : ℝ) ^ 2 *
          (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
            (fieldCellFaceData G U a 0) Q)‖ ^ 2 ∂jointLaw D U) +
        8 * ν * ((∫ a, (tiledResidualZValue G U ν hν Q 0 a 0) ^ 2
            ∂jointLaw D U) + ∫ a, (tiledResidualZValue G U ν hν Q 1 a 0) ^ 2
            ∂jointLaw D U) +
        4 * (((16 * Real.sqrt 2 * streamDFaceNorm D psi * ‖u4‖) ^ 2) / ν) := by
  have h := B.two_scaled_hMinusEnergy_actualResidual_le_omittedStream
    hlambda xi psi u4 hdecomp
  have hp := stationary_tiledPotential_sq_le_gradient D G U ν hν Q
  rw [← integral_tiledGradient_energy D G U ν hν Q] at hp
  calc
    _ ≤ 2 * (2 * lambda) *
          (∫ a, (tiledPotentialValue G U ν hν Q a 0) ^ 2 ∂jointLaw D U) +
        8 * ν * ((∫ a, (tiledResidualZValue G U ν hν Q 0 a 0) ^ 2
            ∂jointLaw D U) + ∫ a, (tiledResidualZValue G U ν hν Q 1 a 0) ^ 2
            ∂jointLaw D U) +
        4 * (((16 * Real.sqrt 2 * streamDFaceNorm D psi * ‖u4‖) ^ 2) / ν) := h
    _ ≤ 2 * (2 * lambda) * ((U.m : ℝ) ^ 2 *
          (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
            (fieldCellFaceData G U a 0) Q)‖ ^ 2 ∂jointLaw D U)) +
        8 * ν * ((∫ a, (tiledResidualZValue G U ν hν Q 0 a 0) ^ 2
            ∂jointLaw D U) + ∫ a, (tiledResidualZValue G U ν hν Q 1 a 0) ^ 2
            ∂jointLaw D U) +
        4 * (((16 * Real.sqrt 2 * streamDFaceNorm D psi * ‖u4‖) ^ 2) / ν) := by
      gcongr
    _ = _ := by ring

end
end SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge


namespace SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.FullPlaneWalk

noncomputable section

variable {D : StationaryModel} {G : FiniteRangeFaceField} {U : Rect}
  {ν : ℝ} {hν : 0 < ν}

/-- With the actual area-uniform `celiso` input, the complete dual residual is
bounded by a Poincare mass term, `8*s*d`, and the unchanged omitted-stream
term.  There is no inverse-mass or rectangle-area factor on the `s*d` term. -/
theorem two_scaled_hMinusEnergy_actualResidual_le_celiso_poincare
    {s d : ℝ} (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (B : TiledResidualArrowBridge D G U ν hν (FiniteCell.pair p (s • p)))
    {lambda : ℝ} (hlambda : 0 < lambda) (xi : Axis → ℝ)
    (psi : StreamBoundedFace D) (u4 : Lp ℂ 4 D.π)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2)
    (hdecomp : D.scaledStreamResidual (2 * lambda) ν xi B.trial =
        ((2 * lambda : ℝ) : ℂ) • B.trial +
          ((ν : ℂ) • forwardDivergence D B.residualZero B.residualOne +
            streamOperator D psi (fourToTwo D u4))) :
    2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hMinusEnergy hlambda
        ((D.dissipativeSkewPair.scaleSymmetric ν hν.le).minus lambda B.trial -
          D.driftXi xi) ≤
      4 * lambda * (U.m : ℝ) ^ 2 *
          (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
            (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
            ∂jointLaw D U) + 8 * (s * d) +
        4 * (((16 * Real.sqrt 2 * streamDFaceNorm D psi * ‖u4‖) ^ 2) / ν) := by
  have h := B.two_scaled_hMinusEnergy_actualResidual_le_poincare_gradient
    hlambda xi psi u4 hdecomp
  have hz := integral_residualZ_sq_add_sq_le_of_celiso_areaUniform
    D G U ν hν p hp 0 hceliso
  have hz8 := mul_le_mul_of_nonneg_left hz (show (0 : ℝ) ≤ 8 by norm_num)
  calc
    _ ≤ 4 * lambda * (U.m : ℝ) ^ 2 *
          (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
            (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
            ∂jointLaw D U) +
        8 * ν * ((∫ a, (tiledResidualZValue G U ν hν
            (FiniteCell.pair p (s • p)) 0 a 0) ^ 2 ∂jointLaw D U) +
          ∫ a, (tiledResidualZValue G U ν hν
            (FiniteCell.pair p (s • p)) 1 a 0) ^ 2 ∂jointLaw D U) +
        4 * (((16 * Real.sqrt 2 * streamDFaceNorm D psi * ‖u4‖) ^ 2) / ν) := h
    _ ≤ _ := by nlinarith

/-- The source's common-scale choice makes the Poincare coefficient exactly
`4/s^2`, rather than merely `O(lambda*r^2)`. -/
theorem poincare_residual_coefficient_of_commonScale
    {lambda r s : ℝ} (hscale : lambda * r ^ 2 * s ^ 2 = 1) (X : ℝ) :
    4 * lambda * r ^ 2 * X = 4 * X / s ^ 2 := by
  have hs : s ≠ 0 := by
    intro hs
    subst s
    simp at hscale
  apply (eq_div_iff (pow_ne_zero 2 hs)).2
  calc
    4 * lambda * r ^ 2 * X * s ^ 2 =
        4 * X * (lambda * r ^ 2 * s ^ 2) := by ring
    _ = 4 * X := by rw [hscale]; ring

end
end SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge


namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis

noncomputable section

variable (D : StationaryModel)

/-- Optimized form of the scaled response comparison, with the same mass and
factor-two conventions as `scaledMassiveResponse`. -/
theorem abs_scaledMassiveResponse_sub_cellResponse_le_sqrt
    {nu : ℝ} (hnu : 0 ≤ nu) {lambda : ℝ} (hlambda : 0 < lambda)
    (V u : D.H) {a e M delta : ℝ} (hMpos : 0 < M) (hdeltapos : 0 < delta)
    (hcell : |2 * (D.dissipativeSkewPair.scaleSymmetric nu hnu).hEnergy
      lambda u - a| ≤ e)
    (hM : 2 * (D.dissipativeSkewPair.scaleSymmetric nu hnu).hEnergy
      lambda u ≤ M)
    (hdelta : 2 * (D.dissipativeSkewPair.scaleSymmetric nu hnu).hMinusEnergy
      hlambda ((D.dissipativeSkewPair.scaleSymmetric nu hnu).minus lambda u - V) ≤
        delta) :
    |D.scaledMassiveResponse hnu hlambda V - a| ≤
      e + 2 * Real.sqrt (M * delta) + delta := by
  let t : ℝ := Real.sqrt (M * delta)
  have ht : 0 < t := Real.sqrt_pos.mpr (mul_pos hMpos hdeltapos)
  have ht_sq : t ^ 2 = M * delta := Real.sq_sqrt (mul_nonneg hMpos.le hdeltapos.le)
  let epsilon : ℝ := t / M
  have hepsilon : 0 < epsilon := div_pos ht hMpos
  have hepsilonM : epsilon * M = t := by
    dsimp [epsilon]
    field_simp
  have hepsilon_inv : epsilon⁻¹ * delta = t := by
    dsimp [epsilon]
    rw [inv_div]
    calc
      M / t * delta = (M * delta) / t := by ring
      _ = t := by rw [← ht_sq]; field_simp
  have hlast : (1 + epsilon⁻¹) * delta = delta + t := by
    rw [add_mul, one_mul, hepsilon_inv]
  have h := D.abs_scaledMassiveResponse_sub_cellResponse_le hnu hlambda hepsilon
    V u a e M delta hcell hM hdelta
  rw [hepsilonM, hlast] at h
  calc
    |D.scaledMassiveResponse hnu hlambda V - a| ≤ e + t + (delta + t) := h
    _ = e + 2 * Real.sqrt (M * delta) + delta := by
      dsimp [t]
      ring

end
end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.FullPlaneWalk

noncomputable section

variable {D : StationaryModel} {G : FiniteRangeFaceField} {U : Rect}
  {ν : ℝ} {hν : 0 < ν}

/-- Poincare/`celiso` response comparison with no potential moment and no
separate physical residual moments left in the error. -/
theorem abs_scaledMassiveResponse_sub_cellResponse_le_celiso_poincare_sqrt
    {s d : ℝ} (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (B : TiledResidualArrowBridge D G U ν hν (FiniteCell.pair p (s • p)))
    {lambda : ℝ} (hlambda : 0 < lambda) (xi : Axis → ℝ)
    (psi : StreamBoundedFace D) (u4 : Lp ℂ 4 D.π)
    (a e : ℝ)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2)
    (hdecomp : D.scaledStreamResidual (2 * lambda) ν xi B.trial =
        ((2 * lambda : ℝ) : ℂ) • B.trial +
          ((ν : ℂ) • forwardDivergence D B.residualZero B.residualOne +
            streamOperator D psi (fourToTwo D u4)))
    (hcell : |2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hEnergy
      lambda B.trial - a| ≤ e)
    (hMpos : 0 < (2 * lambda * (U.m : ℝ) ^ 2 + ν) *
      (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
        ∂jointLaw D U))
    (hdeltapos : 0 <
      4 * lambda * (U.m : ℝ) ^ 2 *
          (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
            (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
            ∂jointLaw D U) + 8 * (s * d) +
        4 * (((16 * Real.sqrt 2 * streamDFaceNorm D psi * ‖u4‖) ^ 2) / ν)) :
    |D.scaledMassiveResponse hν.le hlambda (D.driftXi xi) - a| ≤
      e + 2 * Real.sqrt (
        ((2 * lambda * (U.m : ℝ) ^ 2 + ν) *
          (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
            (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
            ∂jointLaw D U)) *
        (4 * lambda * (U.m : ℝ) ^ 2 *
          (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
            (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
            ∂jointLaw D U) + 8 * (s * d) +
          4 * (((16 * Real.sqrt 2 * streamDFaceNorm D psi * ‖u4‖) ^ 2) / ν))) +
      (4 * lambda * (U.m : ℝ) ^ 2 *
          (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
            (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
            ∂jointLaw D U) + 8 * (s * d) +
        4 * (((16 * Real.sqrt 2 * streamDFaceNorm D psi * ‖u4‖) ^ 2) / ν)) := by
  apply D.abs_scaledMassiveResponse_sub_cellResponse_le_sqrt hν.le hlambda
    (D.driftXi xi) B.trial hMpos hdeltapos hcell
  · exact B.two_scaleSymmetric_hEnergy_trial_le_poincare_gradient hlambda
  · exact B.two_scaled_hMinusEnergy_actualResidual_le_celiso_poincare
      p hp hlambda xi psi u4 hceliso hdecomp

/-- The same residual budget after imposing the source's mass/cell/common-scale
relation.  `4*G/s^2` is the exact mass contribution, not an asymptotic claim. -/
theorem two_scaled_hMinusEnergy_actualResidual_le_celiso_commonScale
    {s d : ℝ} (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (B : TiledResidualArrowBridge D G U ν hν (FiniteCell.pair p (s • p)))
    {lambda : ℝ} (hlambda : 0 < lambda) (xi : Axis → ℝ)
    (psi : StreamBoundedFace D) (u4 : Lp ℂ 4 D.π)
    (hscale : lambda * (U.m : ℝ) ^ 2 * s ^ 2 = 1)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2)
    (hdecomp : D.scaledStreamResidual (2 * lambda) ν xi B.trial =
        ((2 * lambda : ℝ) : ℂ) • B.trial +
          ((ν : ℂ) • forwardDivergence D B.residualZero B.residualOne +
            streamOperator D psi (fourToTwo D u4))) :
    2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hMinusEnergy hlambda
        ((D.dissipativeSkewPair.scaleSymmetric ν hν.le).minus lambda B.trial -
          D.driftXi xi) ≤
      4 * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
          ∂jointLaw D U) / s ^ 2 + 8 * (s * d) +
        4 * (((16 * Real.sqrt 2 * streamDFaceNorm D psi * ‖u4‖) ^ 2) / ν) := by
  have h := B.two_scaled_hMinusEnergy_actualResidual_le_celiso_poincare
    p hp hlambda xi psi u4 hceliso hdecomp
  rw [poincare_residual_coefficient_of_commonScale hscale] at h
  exact h

end
end SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge


#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge.two_scaleSymmetric_hEnergy_trial_le_poincare_gradient
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge.two_scaled_hMinusEnergy_actualResidual_le_poincare_gradient
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge.two_scaled_hMinusEnergy_actualResidual_le_celiso_poincare
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge.poincare_residual_coefficient_of_commonScale
#print axioms SquareIce.InfiniteVolume.StationaryModel.abs_scaledMassiveResponse_sub_cellResponse_le_sqrt
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge.abs_scaledMassiveResponse_sub_cellResponse_le_celiso_poincare_sqrt
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge.two_scaled_hMinusEnergy_actualResidual_le_celiso_commonScale


namespace SquareIce.FullPlaneWalk

open InfiniteVolume InfiniteVolume.StationaryModel

noncomputable section

/-- The existing coercive estimate evaluated on the actual dyadic ladder. -/
lemma massiveResponseTrace_dyadic_le_coarse (D : StationaryModel) (n : ℕ) :
    massiveResponseTrace D (dyadicResponseMass_pos n) ≤ 2 + 4 * (2 : ℝ) ^ n := by
  have h := massiveResponseTrace_le_coarse D (dyadicResponseMass_pos n)
  simpa [dyadicResponseMass, inv_pow] using h

/-- The coercive upper bound is exponentially too large on the dyadic ladder:
no fixed `C` works eventually against the required square-root logarithm.
This concerns only that upper estimate, not the actual response itself. -/
theorem exists_dyadic_coarseBound_gt_sqrtLog (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧
      C * Real.sqrt ((n : ℝ) * Real.log 2) < 2 + 4 * (2 : ℝ) ^ n := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (N : ℝ) (max C 1))
  have hkN : N ≤ k := by
    have hlt : (N : ℝ) < (k : ℝ) :=
      (le_max_left (N : ℝ) (max C 1)).trans_lt hk
    exact_mod_cast hlt.le
  have hkC : C < (k : ℝ) :=
    ((le_max_left C 1).trans (le_max_right (N : ℝ) (max C 1))).trans_lt hk
  have hk1 : (1 : ℝ) < (k : ℝ) :=
    ((le_max_right C 1).trans (le_max_right (N : ℝ) (max C 1))).trans_lt hk
  have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  have hk2 : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
  have hsqrt : Real.sqrt (((2 * k : ℕ) : ℝ) * Real.log 2) ≤ 2 * (k : ℝ) := by
    apply (Real.sqrt_le_left hk2).2
    push_cast
    nlinarith
  have hCsqrt : C * Real.sqrt (((2 * k : ℕ) : ℝ) * Real.log 2) ≤
      2 * (k : ℝ) ^ 2 := by
    calc
      C * Real.sqrt (((2 * k : ℕ) : ℝ) * Real.log 2) ≤
          (k : ℝ) * Real.sqrt (((2 * k : ℕ) : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_right hkC.le (Real.sqrt_nonneg _)
      _ ≤ (k : ℝ) * (2 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = 2 * (k : ℝ) ^ 2 := by ring
  have hpowNat := Nat.two_mul_sq_add_one_le_two_pow_two_mul k
  have hpow : 2 * (k : ℝ) ^ 2 + 1 ≤ (2 : ℝ) ^ (2 * k) := by
    exact_mod_cast hpowNat
  refine ⟨2 * k, by omega, ?_⟩
  push_cast at hCsqrt ⊢
  nlinarith

/-- Consequently, an eventual square-root-log bound cannot be proved by
inserting the coercive dyadic estimate into `hdisc`. -/
theorem not_eventually_dyadicCoarseBound_le_sqrtLog (C : ℝ) (N : ℕ) :
    ¬ (∀ n : ℕ, N ≤ n →
      2 + 4 * (2 : ℝ) ^ n ≤ C * Real.sqrt ((n : ℝ) * Real.log 2)) := by
  intro h
  obtain ⟨n, hn, hlt⟩ := exists_dyadic_coarseBound_gt_sqrtLog C N
  exact (not_lt_of_ge (h n hn)) hlt

end
end SquareIce.FullPlaneWalk

#print axioms SquareIce.FullPlaneWalk.massiveResponseTrace_dyadic_le_coarse
#print axioms SquareIce.FullPlaneWalk.exists_dyadic_coarseBound_gt_sqrtLog
#print axioms SquareIce.FullPlaneWalk.not_eventually_dyadicCoarseBound_le_sqrtLog


namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge

noncomputable section

/-- The ideal offset massive-energy comparison on the source's common scale.
The Poincare contribution is exactly twice the corrector-gradient energy
divided by `s^2`. -/
theorem abs_tiledOffsetMassiveEnergy_sub_celiso_le_commonScale
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ} (hνs : ν ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) {lambda : ℝ}
    (hlambda : 0 < lambda) (hscale : lambda * (U.m : ℝ) ^ 2 * s ^ 2 = 1)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    |2 * lambda * (∫ a, (tiledPotentialValue G U ν hν
          (FiniteCell.pair p (s • p)) a 0) ^ 2 ∂jointLaw D U) +
        ν * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
          ∂jointLaw D U) - (s - ν)| ≤
      2 * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
          ∂jointLaw D U) / s ^ 2 + s * Real.sqrt d := by
  have h := abs_tiledOffsetMassiveEnergy_sub_celiso_le
    D G U ν hν hνs hd hd1 p hp hlambda hceliso
  have h4 := poincare_residual_coefficient_of_commonScale hscale
    (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
      (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2 ∂jointLaw D U)
  have h2 : 2 * lambda * (U.m : ℝ) ^ 2 *
      (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
        ∂jointLaw D U) =
      2 * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
        ∂jointLaw D U) / s ^ 2 := by linear_combination h4 / 2
  rw [h2] at h
  exact h

end
end SquareIce.InfiniteVolume.StationaryCellTrial

#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.abs_tiledOffsetMassiveEnergy_sub_celiso_le_commonScale
