import SquareIce.InfiniteVolume.ActualTiledCorrectorSubstrate
import SquareIce.InfiniteVolume.ActualOmittedStream

/-!
# Actual tiled residual decomposition with the accepted omitted residual

This module closes the datum-forcing and strong-trial identification left by the
local tiled-corrector calculation.  The trial is the environment marginal of
the literal tiled potential.  Its explicit `L⁴` representative is constructed
from the finite-range bound, not postulated.  At the common cell/datum drive,
the omitted term is the accepted full-minus-cutoff stream plus forcing.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial.StationaryModel.StreamEstimates

noncomputable section

local instance actualResidualOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The literal offset-fiber average of the tiled potential at the origin. -/
def environmentMarginalTrialValue (_D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (ω : Environment) : ℂ :=
  ∫ θ, tiledPotentialComplex G U ν hν P (ω, θ) 0 ∂offsetLaw U

lemma measurable_environmentMarginalTrialValue (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Measurable (environmentMarginalTrialValue D G U ν hν P) := by
  let f : Environment × GridOffset U → ℂ := fun a =>
    tiledPotentialComplex G U ν hν P a 0
  have hf : Measurable f := (fieldOffsetMap G U).measurable_comp (fun Hθ =>
    (((localPotential U ν hν (cellFaceData U Hθ.2 0 Hθ.1) P).1
      (gridVertex U Hθ.2 0) : ℝ) : ℂ))
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := offsetLaw U)).measurable

/-- A finite-range uniform bound for the joint tiled potential. -/
noncomputable def tiledPotentialJointBound (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : ℝ :=
  Classical.choose ((fieldOffsetMap G U).bound_comp (fun Hθ =>
    (((localPotential U ν hν (cellFaceData U Hθ.2 0 Hθ.1) P).1
      (gridVertex U Hθ.2 0) : ℝ) : ℂ)))

lemma norm_tiledPotentialComplex_le_jointBound (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) :
    ‖tiledPotentialComplex G U ν hν P a 0‖ ≤
      tiledPotentialJointBound G U ν hν P := by
  exact Classical.choose_spec ((fieldOffsetMap G U).bound_comp (fun Hθ =>
    (((localPotential U ν hν (cellFaceData U Hθ.2 0 Hθ.1) P).1
      (gridVertex U Hθ.2 0) : ℝ) : ℂ))) a

lemma norm_environmentMarginalTrialValue_le (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (ω : Environment) :
    ‖environmentMarginalTrialValue D G U ν hν P ω‖ ≤
      tiledPotentialJointBound G U ν hν P := by
  unfold environmentMarginalTrialValue
  have h := norm_integral_le_of_norm_le_const
    (μ := offsetLaw U) (C := tiledPotentialJointBound G U ν hν P)
    (f := fun θ => tiledPotentialComplex G U ν hν P (ω, θ) 0)
    (ae_of_all _ fun θ => norm_tiledPotentialComplex_le_jointBound G U ν hν P (ω, θ))
  simpa [measureReal_def, measure_univ] using h

/-- A genuine `L⁴` representative of the environment-marginal tiled trial. -/
noncomputable def environmentMarginalTrialL4 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) : Lp ℂ 4 D.π :=
  D.boundedLp 4 (measurable_environmentMarginalTrialValue D G U ν hν P)
    (tiledPotentialJointBound G U ν hν P)
    (norm_environmentMarginalTrialValue_le D G U ν hν P)

lemma coeFn_environmentMarginalTrialL4 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    environmentMarginalTrialL4 D G U ν hν P =ᵐ[D.π]
      environmentMarginalTrialValue D G U ν hν P := by
  exact D.coeFn_boundedLp 4 (measurable_environmentMarginalTrialValue D G U ν hν P)
    (tiledPotentialJointBound G U ν hν P)
    (norm_environmentMarginalTrialValue_le D G U ν hν P)

/-- The constructed `L⁴` representative has exactly the tiled trial as its
canonical `L²` image. -/
theorem fourToTwo_environmentMarginalTrialL4 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    fourToTwo D (environmentMarginalTrialL4 D G U ν hν P) =
      (environmentMarginalBridge D G U ν hν P).trial := by
  apply Lp.ext
  filter_upwards [coeFn_fourToTwo D (environmentMarginalTrialL4 D G U ν hν P),
    coeFn_environmentMarginalTrialL4 D G U ν hν P,
    coeFn_environmentMarginalBridge_trial D G U ν hν P] with ω h42 h4 htrial
  rw [h42]
  rw [h4, htrial]
  rfl

end
end SquareIce.InfiniteVolume.StationaryCellTrial

#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.measurable_environmentMarginalTrialValue
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.norm_environmentMarginalTrialValue_le
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.fourToTwo_environmentMarginalTrialL4


namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

/-- The local finite-cutoff face and the accepted actual-stream cutoff face are
literally the same bounded observable. -/
theorem tiledCutoffFace_eq_actualCutoffFace (D : StationaryModel)
    (E : FiniteRangeFaceField) :
    SquareIce.InfiniteVolume.StationaryCellTrial.StationaryModel.StreamEstimates.cutoffFace
        D E = StationaryModel.cutoffFace D E := by
  rfl

lemma coeFn_actualCutoffFace_increment_toLp (D : StationaryModel)
    (E : FiniteRangeFaceField) (z : Lattice) :
    ((StationaryModel.cutoffFace D E).increment z).toLp 2 =ᵐ[D.π]
      fun ω => (E.data.toFun ω z : ℂ) - E.data.toFun ω 0 := by
  filter_upwards [((StationaryModel.cutoffFace D E).increment z).coeFn_toLp 2]
    with ω hω
  rw [hω]
  simp [StreamBoundedFace.complex_increment, FiniteRangeFaceField.covariant]

/-- The raw datum-current forcing from the tiled calculation is the accepted
strong forcing, with both axis weights and both signs retained. -/
theorem cutoffForcing_eq_actualStreamForcing (D : StationaryModel)
    (E : FiniteRangeFaceField) (xi : Axis → ℝ) :
    cutoffForcing D E xi =
      streamForcing D (StationaryModel.cutoffFace D E) xi := by
  rw [streamForcing_eq_increments]
  apply Lp.ext
  filter_upwards [coeFn_cutoffForcing D E xi,
    Lp.coeFn_add
      (((xi 0 + xi 1 : ℝ) : ℂ) •
        (((StationaryModel.cutoffFace D E).increment (-step 1)).toLp 2 -
          ((StationaryModel.cutoffFace D E).increment (-step 0)).toLp 2))
      (((xi 0 - xi 1 : ℝ) : ℂ) •
        ((StationaryModel.cutoffFace D E).increment (-(step 0 + step 1))).toLp 2),
    Lp.coeFn_smul (((xi 0 + xi 1 : ℝ) : ℂ))
      (((StationaryModel.cutoffFace D E).increment (-step 1)).toLp 2 -
        ((StationaryModel.cutoffFace D E).increment (-step 0)).toLp 2),
    Lp.coeFn_smul (((xi 0 - xi 1 : ℝ) : ℂ))
      (((StationaryModel.cutoffFace D E).increment (-(step 0 + step 1))).toLp 2),
    Lp.coeFn_sub
      (((StationaryModel.cutoffFace D E).increment (-step 1)).toLp 2)
      (((StationaryModel.cutoffFace D E).increment (-step 0)).toLp 2),
    coeFn_actualCutoffFace_increment_toLp D E (-step 1),
    coeFn_actualCutoffFace_increment_toLp D E (-step 0),
    coeFn_actualCutoffFace_increment_toLp D E (-(step 0 + step 1))]
    with ω hraw hadd hplus hminus hsub hY hX hdiag
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hplus, hminus]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hraw, hY, hX, hdiag]
  unfold rawHeightForcingC
  push_cast
  ring_nf

/-- The compound tail from the actual tiled calculation is exactly the
accepted omitted residual on the constructed `L⁴` trial representative. -/
theorem environmentMarginalTail_eq_omittedResidual (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (xi : Axis → ℝ) :
    let B := environmentMarginalBridge D G U ν hν P
    ((D.fullStream B.trial -
          streamOperator D
            (SquareIce.InfiniteVolume.StationaryCellTrial.StationaryModel.StreamEstimates.cutoffFace
              D G) B.trial) +
        (D.fullForcing xi - cutoffForcing D G xi)) =
      omittedResidual D (StationaryModel.cutoffFace D G) xi
        (environmentMarginalTrialL4 D G U ν hν P) := by
  dsimp only
  rw [tiledCutoffFace_eq_actualCutoffFace, cutoffForcing_eq_actualStreamForcing,
    ← fourToTwo_environmentMarginalTrialL4]
  exact (omittedResidual_eq_actual_sub_cutoff D (StationaryModel.cutoffFace D G) xi
    (environmentMarginalTrialL4 D G U ν hν P)).symm

/-- **Actual tiled residual `hdecomp` at the common cell datum.**
The finite-cell minimizer flux balance supplies the truncated equation; the
actual stream dictionary identifies its tail with the accepted full-minus-cutoff
stream and forcing.  The last two terms therefore keep the trial stream and the
separately weighted datum forcing intact. -/
theorem environmentMarginalBridge_scaledStreamResidual_hdecomp_omittedResidual
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (m : ℝ) :
    D.scaledStreamResidual m ν (fun i => (WithLp.fst P).ofLp i)
        (environmentMarginalBridge D G U ν hν P).trial =
      (m : ℂ) • (environmentMarginalBridge D G U ν hν P).trial +
        ((ν : ℂ) • forwardDivergence D
          (environmentMarginalBridge D G U ν hν P).residualZero
          (environmentMarginalBridge D G U ν hν P).residualOne +
        omittedResidual D (StationaryModel.cutoffFace D G)
          (fun i => (WithLp.fst P).ofLp i)
          (environmentMarginalTrialL4 D G U ν hν P)) := by
  rw [environmentMarginalBridge_scaledStreamResidual_actual_cutoff D G U ν hν P m
    (fun i => (WithLp.fst P).ofLp i),
    environmentMarginalTail_eq_omittedResidual]

/-- The same exact identity at the mass expected by `ScaledResponseGate`. -/
theorem environmentMarginalBridge_scaledStreamResidual_hdecomp_two_lambda
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (lambda : ℝ) :
    D.scaledStreamResidual (2 * lambda) ν (fun i => (WithLp.fst P).ofLp i)
        (environmentMarginalBridge D G U ν hν P).trial =
      ((2 * lambda : ℝ) : ℂ) •
          (environmentMarginalBridge D G U ν hν P).trial +
        ((ν : ℂ) • forwardDivergence D
          (environmentMarginalBridge D G U ν hν P).residualZero
          (environmentMarginalBridge D G U ν hν P).residualOne +
        omittedResidual D (StationaryModel.cutoffFace D G)
          (fun i => (WithLp.fst P).ofLp i)
          (environmentMarginalTrialL4 D G U ν hν P)) := by
  exact environmentMarginalBridge_scaledStreamResidual_hdecomp_omittedResidual
    D G U ν hν P (2 * lambda)

end
end SquareIce.InfiniteVolume.StationaryCellTrial

#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.tiledCutoffFace_eq_actualCutoffFace
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.cutoffForcing_eq_actualStreamForcing
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.environmentMarginalTail_eq_omittedResidual
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.environmentMarginalBridge_scaledStreamResidual_hdecomp_omittedResidual
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.environmentMarginalBridge_scaledStreamResidual_hdecomp_two_lambda
