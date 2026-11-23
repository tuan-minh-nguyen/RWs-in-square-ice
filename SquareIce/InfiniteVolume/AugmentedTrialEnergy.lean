import SquareIce.InfiniteVolume.ProjectedTrialEnergy

/-!
# The unprojected tiled trial on the actual joint law

The tiled potential is already a stationary observable for the environment and
its independent grid offset.  This file keeps that offset instead of applying
`offsetMarginal`.  Its massive energy is defined by the literal four-component
joint face map.  We identify this energy with the nearest-neighbour Dirichlet
form, prove the direct two-sided `hcell` comparison, and record the exact
relation to the projected trial energy.  Thus the joint-space comparison has
no offset-fiber defect.  We do not construct a joint skew resolvent or claim a
small-mass response estimate.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel

noncomputable section

local instance augmentedTrialOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The actual nearest-neighbour Dirichlet form on the joint environment/grid
offset Hilbert space, with the same normalization as
`StationaryModel.dirichletEnergy`. -/
noncomputable def jointDirichletEnergy (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : Axis,
    (‖jointTranslateL D U (step i) v - v‖ ^ 2 +
      ‖jointTranslateL D U (-step i) v - v‖ ^ 2)

/-- Joint stationarity identifies the backward and forward difference norms.
Only the proved invariance of `jointLaw` under `jointTranslate` is used. -/
lemma norm_jointBackwardDifference (D : StationaryModel) (U : Rect)
    (z : Lattice) (v : Lp ℂ 2 (jointLaw D U)) :
    ‖jointTranslateL D U (-z) v - v‖ = ‖jointTranslateL D U z v - v‖ := by
  have h := norm_jointTranslateL D U z (jointTranslateL D U (-z) v - v)
  rw [map_sub, jointTranslateL_apply_neg] at h
  rw [← h, norm_sub_rev]

/-- The two-sided Dirichlet form is one half of the two forward-difference
squares.  There is no bound and no omitted factor in this identity. -/
theorem jointDirichletEnergy_eq_half_forward (D : StationaryModel)
    (U : Rect) (v : Lp ℂ 2 (jointLaw D U)) :
    jointDirichletEnergy D U v =
      (1 / 2 : ℝ) * (‖jointTranslateL D U (step 0) v - v‖ ^ 2 +
        ‖jointTranslateL D U (step 1) v - v‖ ^ 2) := by
  unfold jointDirichletEnergy
  rw [Fin.sum_univ_two, norm_jointBackwardDifference,
    norm_jointBackwardDifference]
  ring

/-- The literal joint face-map energy is exactly twice the joint Dirichlet
form.  This is the joint-space analogue of `faceMap_norm_sq`, proved directly
from the four components without introducing a symmetric-generator axiom. -/
theorem jointFaceMap_norm_sq_eq_two_jointDirichletEnergy
    (D : StationaryModel) (U : Rect) (v : Lp ℂ 2 (jointLaw D U)) :
    ‖jointFaceMap D U v‖ ^ 2 = 2 * jointDirichletEnergy D U v := by
  rw [jointFaceMap_norm_sq, jointDirichletEnergy_eq_half_forward]
  simp only [jointDifference, sub_apply,
    ContinuousLinearMap.id_apply]
  ring

/-- Twice the coefficient-`ν`, mass-`lambda` energy of a joint observable.
The second form in `twoJointMassiveEnergy_eq_faceEnergy` is the normalization
used by the scaled response gate. -/
noncomputable def twoJointMassiveEnergy (D : StationaryModel) (U : Rect)
    (ν lambda : ℝ) (v : Lp ℂ 2 (jointLaw D U)) : ℝ :=
  2 * lambda * ‖v‖ ^ 2 + 2 * ν * jointDirichletEnergy D U v

/-- Exact massive energy in terms of the literal joint face map. -/
theorem twoJointMassiveEnergy_eq_faceEnergy (D : StationaryModel)
    (U : Rect) (ν lambda : ℝ) (v : Lp ℂ 2 (jointLaw D U)) :
    twoJointMassiveEnergy D U ν lambda v =
      2 * lambda * ‖v‖ ^ 2 + ν * ‖jointFaceMap D U v‖ ^ 2 := by
  unfold twoJointMassiveEnergy
  rw [jointFaceMap_norm_sq_eq_two_jointDirichletEnergy]
  ring

/-- The actual tiled trial with its independent grid offset retained. -/
noncomputable abbrev augmentedTiledTrial (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) : Lp ℂ 2 (jointLaw D U) :=
  tiledPotentialL2 D G U ν hν Q 0

/-- The unprojected trial energy is the literal offset-averaged massive cell
energy, including both axis face components and the original mass factor. -/
theorem twoJointMassiveEnergy_augmentedTiledTrial_eq_offset
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) (lambda : ℝ) :
    twoJointMassiveEnergy D U ν lambda (augmentedTiledTrial D G U ν hν Q) =
      2 * lambda * (∫ a, (tiledPotentialValue G U ν hν Q a 0) ^ 2
          ∂jointLaw D U) +
        ν * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) Q)‖ ^ 2 ∂jointLaw D U) := by
  rw [twoJointMassiveEnergy_eq_faceEnergy, norm_tiledPotentialL2_sq,
    integral_tiledGradient_energy_eq_jointFaceMap_norm_sq]

/-- Poincaré controls the complete unprojected energy by its joint face energy.
The coefficient `2*lambda*U.m^2 + ν` is exact. -/
theorem twoJointMassiveEnergy_augmentedTiledTrial_le_poincare_gradient
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) {lambda : ℝ} (hlambda : 0 < lambda) :
    twoJointMassiveEnergy D U ν lambda (augmentedTiledTrial D G U ν hν Q) ≤
      (2 * lambda * (U.m : ℝ) ^ 2 + ν) *
        (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) Q)‖ ^ 2 ∂jointLaw D U) := by
  have hp := stationary_tiledPotential_sq_le_gradient D G U ν hν Q
  rw [← integral_tiledGradient_energy] at hp
  rw [twoJointMassiveEnergy_eq_faceEnergy,
    ← integral_tiledGradient_energy_eq_jointFaceMap_norm_sq]
  calc
    2 * lambda * ‖augmentedTiledTrial D G U ν hν Q‖ ^ 2 +
        ν * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) Q)‖ ^ 2 ∂jointLaw D U) ≤
      2 * lambda * ((U.m : ℝ) ^ 2 *
          (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
            (fieldCellFaceData G U a 0) Q)‖ ^ 2 ∂jointLaw D U)) +
        ν * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) Q)‖ ^ 2 ∂jointLaw D U) := by
      gcongr
      rw [norm_tiledPotentialL2_sq]
      exact hp
    _ = _ := by ring

/-- **Direct two-sided `hcell` comparison for the unprojected trial.**  The
error is only the source cell/Poincaré error; no offset-fiber projection
summand occurs. -/
theorem abs_twoJointMassiveEnergy_augmentedTiledTrial_sub_celiso_le
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ} (hνs : ν ≤ s) (hd : 0 ≤ d)
    (hd1 : d ≤ 1) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    |twoJointMassiveEnergy D U ν lambda
        (augmentedTiledTrial D G U ν hν (FiniteCell.pair p (s • p))) -
      (s - ν)| ≤
      2 * lambda * (U.m : ℝ) ^ 2 *
        (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
          ∂jointLaw D U) + s * Real.sqrt d := by
  rw [twoJointMassiveEnergy_augmentedTiledTrial_eq_offset]
  exact abs_tiledOffsetMassiveEnergy_sub_celiso_le
    D G U ν hν hνs hd hd1 p hp hlambda hceliso

/-- The same comparison displayed as explicit lower and upper energy bounds. -/
theorem twoJointMassiveEnergy_augmentedTiledTrial_mem_cellInterval
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ} (hνs : ν ≤ s) (hd : 0 ≤ d)
    (hd1 : d ≤ 1) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    twoJointMassiveEnergy D U ν lambda
        (augmentedTiledTrial D G U ν hν (FiniteCell.pair p (s • p))) ∈
      Set.Icc ((s - ν) -
        (2 * lambda * (U.m : ℝ) ^ 2 *
          (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
            (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
            ∂jointLaw D U) + s * Real.sqrt d))
        ((s - ν) +
        (2 * lambda * (U.m : ℝ) ^ 2 *
          (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
            (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
            ∂jointLaw D U) + s * Real.sqrt d)) := by
  have h := abs_twoJointMassiveEnergy_augmentedTiledTrial_sub_celiso_le
    D G U ν hν hνs hd hd1 p hp hlambda hceliso
  rw [abs_le] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- At the source's common scale, the Poincaré contribution is exactly
`2*X/s^2`, with no logarithmic or area factor. -/
theorem two_mass_radius_coefficient_of_commonScale
    {lambda r s : ℝ} (hscale : lambda * r ^ 2 * s ^ 2 = 1) (X : ℝ) :
    2 * lambda * r ^ 2 * X = 2 * X / s ^ 2 := by
  have hs : s ≠ 0 := by
    intro hs
    subst s
    simp at hscale
  apply (eq_div_iff (pow_ne_zero 2 hs)).2
  calc
    2 * lambda * r ^ 2 * X * s ^ 2 =
        2 * X * (lambda * r ^ 2 * s ^ 2) := by ring
    _ = 2 * X := by rw [hscale]; ring

/-- The exact projected-trial relation, read in the other direction: retaining
the offset gives the projected arrow-only energy plus its nonnegative defect.
This identifies precisely what a return to `D.H` would still have to control. -/
theorem twoJointMassiveEnergy_augmentedTiledTrial_eq_projected_add_defect
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) (lambda : ℝ) :
    twoJointMassiveEnergy D U ν lambda (augmentedTiledTrial D G U ν hν Q) =
      2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hEnergy lambda
        (environmentMarginalBridge D G U ν hν Q).trial +
        tiledTrialProjectionDefect D G U ν hν Q lambda := by
  rw [twoJointMassiveEnergy_augmentedTiledTrial_eq_offset,
    two_scaleSymmetric_hEnergy_environmentMarginalBridge_trial_eq_offset_sub_defect]
  ring

end
end SquareIce.InfiniteVolume.StationaryCellTrial
