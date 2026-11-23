import SquareIce.InfiniteVolume.CelenerLift
import SquareIce.InfiniteVolume.TiledResidualArrowBridgeConstruction

/-!
# Exact projection defect in the tiled trial energy

The environment-marginal bridge integrates out the independent grid offset.
It is the adjoint of an isometric inclusion, so its orthogonal complement has
an explicit residual `v - inclusion (marginal v)`.  This file computes the
corresponding exact energy loss for the actual tiled potential and all four
face components.

The source's `celmass2` argument applies `celener` to the stationary potential
on the augmented environment/offset space.  Passing to the offset marginal is
not an identity: it costs the defect below.  Thus the final `hcell` comparison
contains both the established joint-cell `celener` error and this exact
projection defect.  No vanishing or smallness of the defect is asserted.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel

noncomputable section

local instance projectedTrialOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Distance of a joint observable from its environment-marginal fiber. -/
noncomputable def offsetFiberError (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) : Lp ℂ 2 (jointLaw D U) :=
  v - environmentInclusion D U (offsetMarginal D U v)

/-- On representatives, the fiber error is precisely centering over the
independent offset. -/
lemma coeFn_offsetFiberError (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) :
    offsetFiberError D U v =ᵐ[jointLaw D U] fun a =>
      v a - ∫ θ, v (a.1, θ) ∂offsetLaw U := by
  filter_upwards [Lp.coeFn_sub v
      (environmentInclusion D U (offsetMarginal D U v)),
    coeFn_environmentInclusion D U (offsetMarginal D U v),
    (Auxiliary.measurePreserving_fst D (offsetLaw U)).quasiMeasurePreserving.ae
      (coeFn_offsetMarginal D U v)] with a hsub hinc hmarginal
  change (v - environmentInclusion D U (offsetMarginal D U v)) a = _
  rw [hsub]
  change v a - environmentInclusion D U (offsetMarginal D U v) a = _
  rw [hinc, hmarginal]

/-- The squared fiber-error norm is the exact offset-fiber variance. -/
theorem norm_sq_offsetFiberError_eq_integral (D : StationaryModel)
    (U : Rect) (v : Lp ℂ 2 (jointLaw D U)) :
    ‖offsetFiberError D U v‖ ^ 2 = ∫ a,
      ‖v a - ∫ θ, v (a.1, θ) ∂offsetLaw U‖ ^ 2 ∂jointLaw D U := by
  let e := offsetFiberError D U v
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) e, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) e e)]
  apply integral_congr_ae
  filter_upwards [coeFn_offsetFiberError D U v] with a ha
  rw [ha]
  simp [pow_two]

/-- The marginal of the fiber error vanishes exactly. -/
lemma offsetMarginal_offsetFiberError (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) :
    offsetMarginal D U (offsetFiberError D U v) = 0 := by
  unfold offsetFiberError
  rw [map_sub, offsetMarginal_environmentInclusion, sub_self]

/-- Every environment-only observable is orthogonal to every fiber error. -/
lemma environmentInclusion_inner_offsetFiberError (D : StationaryModel)
    (U : Rect) (w : D.H) (v : Lp ℂ 2 (jointLaw D U)) :
    inner ℂ (environmentInclusion D U w) (offsetFiberError D U v) = 0 := by
  unfold offsetFiberError
  rw [inner_sub_right,
    ← (environmentInclusion D U).adjoint_inner_right,
    ← (environmentInclusion D U).adjoint_inner_right]
  change inner ℂ w (offsetMarginal D U v) -
    inner ℂ w (offsetMarginal D U
      (environmentInclusion D U (offsetMarginal D U v))) = 0
  rw [offsetMarginal_environmentInclusion, sub_self]

/-- Orthogonal conditional-expectation decomposition of the joint `L²` norm. -/
theorem norm_sq_eq_offsetMarginal_sq_add_offsetFiberError_sq
    (D : StationaryModel) (U : Rect) (v : Lp ℂ 2 (jointLaw D U)) :
    ‖v‖ ^ 2 = ‖offsetMarginal D U v‖ ^ 2 + ‖offsetFiberError D U v‖ ^ 2 := by
  have hdecomp : environmentInclusion D U (offsetMarginal D U v) +
      offsetFiberError D U v = v := by
    simp [offsetFiberError]
  calc
    ‖v‖ ^ 2 = ‖environmentInclusion D U (offsetMarginal D U v) +
        offsetFiberError D U v‖ ^ 2 := by rw [hdecomp]
    _ = ‖environmentInclusion D U (offsetMarginal D U v)‖ ^ 2 +
        ‖offsetFiberError D U v‖ ^ 2 := by
      simpa only [pow_two] using
        (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
          (environmentInclusion_inner_offsetFiberError D U
            (offsetMarginal D U v) v))
    _ = _ := by rw [norm_environmentInclusion_apply]

/-- Fiber error of the literal tiled potential at the origin. -/
noncomputable def tiledPotentialFiberError (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) : Lp ℂ 2 (jointLaw D U) :=
  offsetFiberError D U (tiledPotentialL2 D G U ν hν Q 0)

/-- Fiber errors of the four literal joint face components. -/
noncomputable def tiledFaceFiberError (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) (k : Fin 4) : Lp ℂ 2 (jointLaw D U) :=
  offsetFiberError D U
    (jointFaceMap D U (tiledPotentialL2 D G U ν hν Q 0) k)

/-- Exact massive-energy loss caused by integrating out the grid offset. -/
noncomputable def tiledTrialProjectionDefect (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) (lambda : ℝ) : ℝ :=
  2 * lambda * ‖tiledPotentialFiberError D G U ν hν Q‖ ^ 2 +
    ν * ∑ k, ‖tiledFaceFiberError D G U ν hν Q k‖ ^ 2

/-- The joint potential moment is its environment-marginal moment plus the
potential fiber error. -/
theorem norm_tiledPotentialL2_sq_eq_environmentMarginalBridge_add_error
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    ‖tiledPotentialL2 D G U ν hν Q 0‖ ^ 2 =
      ‖(environmentMarginalBridge D G U ν hν Q).trial‖ ^ 2 +
        ‖tiledPotentialFiberError D G U ν hν Q‖ ^ 2 := by
  exact norm_sq_eq_offsetMarginal_sq_add_offsetFiberError_sq D U _

/-- The four-component face identity is summed without any area factor or
constant-factor loss. -/
theorem jointFaceMap_tiledPotential_norm_sq_eq_environmentMarginalBridge_add_error
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    ‖jointFaceMap D U (tiledPotentialL2 D G U ν hν Q 0)‖ ^ 2 =
      ‖D.faceMap (environmentMarginalBridge D G U ν hν Q).trial‖ ^ 2 +
        ∑ k, ‖tiledFaceFiberError D G U ν hν Q k‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [(environmentMarginalBridge D G U ν hν Q).faceMap_trial_apply]
  exact norm_sq_eq_offsetMarginal_sq_add_offsetFiberError_sq D U _

/-- **Exact projected-trial-energy formula.**  The actual scaled `hEnergy` of
the environment-marginal trial is the ideal joint massive cell energy minus
the explicit orthogonal-projection defect. -/
theorem two_scaleSymmetric_hEnergy_environmentMarginalBridge_trial_eq_offset_sub_defect
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) (lambda : ℝ) :
    2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hEnergy lambda
        (environmentMarginalBridge D G U ν hν Q).trial =
      (2 * lambda * (∫ a, (tiledPotentialValue G U ν hν Q a 0) ^ 2
          ∂jointLaw D U) +
        ν * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) Q)‖ ^ 2 ∂jointLaw D U)) -
      tiledTrialProjectionDefect D G U ν hν Q lambda := by
  have henergy := D.two_scaleSymmetric_hEnergy_half_mass
    (nu := ν) (m := 2 * lambda) hν.le
    (environmentMarginalBridge D G U ν hν Q).trial
  have hm : 2 * lambda / 2 = lambda := by ring
  rw [hm] at henergy
  have hpotential :=
    norm_tiledPotentialL2_sq_eq_environmentMarginalBridge_add_error
      D G U ν hν Q
  have hface :=
    jointFaceMap_tiledPotential_norm_sq_eq_environmentMarginalBridge_add_error
      D G U ν hν Q
  rw [norm_tiledPotentialL2_sq] at hpotential
  rw [← integral_tiledGradient_energy_eq_jointFaceMap_norm_sq] at hface
  have hpotential' :
      ‖(environmentMarginalBridge D G U ν hν Q).trial‖ ^ 2 =
        (∫ a, (tiledPotentialValue G U ν hν Q a 0) ^ 2 ∂jointLaw D U) -
          ‖tiledPotentialFiberError D G U ν hν Q‖ ^ 2 := by
    linarith
  have hface' :
      ‖D.faceMap (environmentMarginalBridge D G U ν hν Q).trial‖ ^ 2 =
        (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) Q)‖ ^ 2 ∂jointLaw D U) -
          ∑ k, ‖tiledFaceFiberError D G U ν hν Q k‖ ^ 2 := by
    linarith
  rw [henergy, hpotential', hface']
  unfold tiledTrialProjectionDefect
  ring

/-- At nonnegative mass the projection defect is nonnegative. -/
theorem tiledTrialProjectionDefect_nonneg (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) {lambda : ℝ} (hlambda : 0 ≤ lambda) :
    0 ≤ tiledTrialProjectionDefect D G U ν hν Q lambda := by
  unfold tiledTrialProjectionDefect
  positivity

/-- **Two-sided actual `hcell` comparison.**  The new last summand is exactly
the offset-fiber energy omitted by the environment-marginal projection.  A
small response error therefore requires, sharply, a bound on this summand;
contraction and Poincaré alone cannot supply it. -/
theorem abs_two_scaleSymmetric_hEnergy_environmentMarginalBridge_trial_sub_celiso_le
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ} (hνs : ν ≤ s) (hd : 0 ≤ d)
    (hd1 : d ≤ 1) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    |2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hEnergy lambda
        (environmentMarginalBridge D G U ν hν
          (FiniteCell.pair p (s • p))).trial - (s - ν)| ≤
      (2 * lambda * (U.m : ℝ) ^ 2 *
        (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
          ∂jointLaw D U) + s * Real.sqrt d) +
      tiledTrialProjectionDefect D G U ν hν
        (FiniteCell.pair p (s • p)) lambda := by
  have henergy :=
    two_scaleSymmetric_hEnergy_environmentMarginalBridge_trial_eq_offset_sub_defect
      D G U ν hν (FiniteCell.pair p (s • p)) lambda
  have hcell := abs_tiledOffsetMassiveEnergy_sub_celiso_le
    D G U ν hν hνs hd hd1 p hp hlambda hceliso
  have hdefect := tiledTrialProjectionDefect_nonneg
    D G U ν hν (FiniteCell.pair p (s • p)) hlambda.le
  calc
    |2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hEnergy lambda
        (environmentMarginalBridge D G U ν hν
          (FiniteCell.pair p (s • p))).trial - (s - ν)| =
        |((2 * lambda * (∫ a, (tiledPotentialValue G U ν hν
            (FiniteCell.pair p (s • p)) a 0) ^ 2 ∂jointLaw D U) +
          ν * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
            (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
            ∂jointLaw D U)) - (s - ν)) -
          tiledTrialProjectionDefect D G U ν hν
            (FiniteCell.pair p (s • p)) lambda| := by
      rw [henergy]
      congr 1
      ring
    _ ≤ |(2 * lambda * (∫ a, (tiledPotentialValue G U ν hν
            (FiniteCell.pair p (s • p)) a 0) ^ 2 ∂jointLaw D U) +
          ν * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
            (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
            ∂jointLaw D U)) - (s - ν)| +
        |tiledTrialProjectionDefect D G U ν hν
          (FiniteCell.pair p (s • p)) lambda| := abs_sub _ _
    _ = |(2 * lambda * (∫ a, (tiledPotentialValue G U ν hν
            (FiniteCell.pair p (s • p)) a 0) ^ 2 ∂jointLaw D U) +
          ν * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
            (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
            ∂jointLaw D U)) - (s - ν)| +
        tiledTrialProjectionDefect D G U ν hν
          (FiniteCell.pair p (s • p)) lambda := by rw [abs_of_nonneg hdefect]
    _ ≤ _ := add_le_add hcell (le_refl _)

end
end SquareIce.InfiniteVolume.StationaryCellTrial

#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.offsetFiberError
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.tiledPotentialFiberError
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.tiledFaceFiberError
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.tiledTrialProjectionDefect
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.coeFn_offsetFiberError
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.norm_sq_offsetFiberError_eq_integral
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.offsetMarginal_offsetFiberError
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.environmentInclusion_inner_offsetFiberError
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.norm_sq_eq_offsetMarginal_sq_add_offsetFiberError_sq
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.norm_tiledPotentialL2_sq_eq_environmentMarginalBridge_add_error
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.jointFaceMap_tiledPotential_norm_sq_eq_environmentMarginalBridge_add_error
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.two_scaleSymmetric_hEnergy_environmentMarginalBridge_trial_eq_offset_sub_defect
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.tiledTrialProjectionDefect_nonneg
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.abs_two_scaleSymmetric_hEnergy_environmentMarginalBridge_trial_sub_celiso_le
