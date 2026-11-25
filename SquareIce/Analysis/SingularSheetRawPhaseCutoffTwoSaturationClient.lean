import SquareIce.Analysis.SingularSheetRawPhaseCutoffTwoSaturation
import SquareIce.Analysis.SingularSheetRawPhaseDictionaryClient

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# A nonzero saturating client on the four-torus defect orbit

On the existing period-four defect-orbit model, fourth horizontal translation
fixes every square-integrable observable.  The two-step antisymmetric part of
the vertical origin arrow is nonzero because its literal value at the base
orbit environment is `-2`.  It therefore gives a nonzero input for which the
actual cutoff-two phase-pair energy equals the universal `8 * ‖v‖²` budget.
This is a fixed finite translation orbit, not the full-plane Gibbs law.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoSaturation.Client

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoEnergy
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoSaturation
open DiscreteMikhlin.SingularSheetRawPhaseDictionary.Client
open SquareIce SquareIce.MassiveMultiplier SquareIce.FiniteOrbitExample
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryModel SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.TorusLimit

noncomputable section

set_option maxRecDepth 10000

/-- The two-step antisymmetric vertical-arrow observable on the actual
period-four defect-orbit Hilbert space. -/
noncomputable def twoStepAntiperiodicVertical : model.H :=
  verticalOriginArrowL2 model -
    model.translateL ((2 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 model)

private lemma translate_sampleEnv_sat (w : Lattice) (z : Vertex 4) :
    SquareIce.translate w (sampleEnv z) = sampleEnv (vertexMod 4 w + z) := by
  simpa only [sampleEnv, add_vadd] using
    (periodicLift_translate 4 (z +ᵥ torusHeightIceEnvironment 4 defectHeight) w).symm

private lemma translate_four_sampleEnv_sat (z : Vertex 4) :
    SquareIce.translate ((4 : ℤ) • InfiniteVolume.step 0) (sampleEnv z) = sampleEnv z := by
  rw [translate_sampleEnv_sat]
  have hz : vertexMod 4 ((4 : ℤ) • InfiniteVolume.step 0) = 0 := by decide
  rw [hz, zero_add]

private lemma translate_four_env_ae_sat :
    ∀ᵐ η ∂model.π, SquareIce.translate ((4 : ℤ) • InfiniteVolume.step 0) η = η := by
  change ∀ᵐ η ∂orbitMeasure, SquareIce.translate ((4 : ℤ) • InfiniteVolume.step 0) η = η
  rw [orbitMeasure]
  have hsource : ∀ᵐ z ∂orbitUniform,
      SquareIce.translate ((4 : ℤ) • InfiniteVolume.step 0) (sampleEnv z) = sampleEnv z :=
    ae_of_all _ translate_four_sampleEnv_sat
  have hmap := (ae_map_iff (μ := orbitUniform) measurable_sampleEnv.aemeasurable
    (measurableSet_eq_fun
      (InfiniteVolume.measurable_translate ((4 : ℤ) • InfiniteVolume.step 0)) measurable_id)).2
    hsource
  simpa only [id_eq] using hmap

/-- Fourth horizontal translation fixes the vertical origin arrow on this
period-four translation orbit. -/
theorem translate_four_verticalOriginArrowL2 :
    model.translateL ((4 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 model) =
      verticalOriginArrowL2 model := by
  apply Lp.ext
  filter_upwards [model.coeFn_translateL ((4 : ℤ) • InfiniteVolume.step 0)
      (verticalOriginArrowL2 model), translate_four_env_ae_sat] with η htranslate hη
  rw [htranslate, hη]

/-- The explicit two-step antisymmetric arrow lies in the cutoff-two control
kernel. -/
theorem cutoffTwoControl_twoStepAntiperiodicVertical :
    cutoffTwoControl model twoStepAntiperiodicVertical = 0 := by
  exact cutoffTwoControl_sub_translate_two_of_translate_four model
    (verticalOriginArrowL2 model) translate_four_verticalOriginArrowL2

/-- Its actual pair of cutoff-two phase energies saturates the eight-times
budget, with no dropped defect term. -/
theorem norm_sq_phase_pair_twoStepAntiperiodicVertical :
    ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 2)
        (evenLift model 2 twoStepAntiperiodicVertical)‖ ^ 2 +
      ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 2)
        (oddLift model twoStepAntiperiodicVertical)‖ ^ 2 =
      8 * ‖twoStepAntiperiodicVertical‖ ^ 2 :=
  (norm_sq_phase_pair_eq_eight_iff_control_eq_zero model _).2
    cutoffTwoControl_twoStepAntiperiodicVertical

private lemma coeFn_twoStepAntiperiodicVertical :
    twoStepAntiperiodicVertical =ᵐ[model.π]
      fun η => verticalOriginArrow η -
        verticalOriginArrow (SquareIce.translate ((2 : ℤ) • InfiniteVolume.step 0) η) := by
  filter_upwards [Lp.coeFn_sub (verticalOriginArrowL2 model)
      (model.translateL ((2 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 model)),
    model.coeFn_translateL ((2 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 model),
    coeFn_verticalOriginArrowL2 model,
    model.ae_translate ((2 : ℤ) • InfiniteVolume.step 0)
      (coeFn_verticalOriginArrowL2 model)] with η hsub htranslate hv hvt
  change (verticalOriginArrowL2 model -
    model.translateL ((2 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 model)) η = _
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [htranslate, hv, hvt]

/-- The integer two-step difference at the base orbit point is literally `-2`. -/
theorem verticalOriginArrow_twoStep_difference_sampleEnv_zero :
    arrow 1 (sampleEnv 0) 0 -
      arrow 1 (SquareIce.translate ((2 : ℤ) • InfiniteVolume.step 0) (sampleEnv 0)) 0 = -2 := by
  decide

private lemma verticalOriginArrow_twoStep_sampleEnv_zero_ne_zero :
    verticalOriginArrow (sampleEnv 0) -
      verticalOriginArrow (SquareIce.translate ((2 : ℤ) • InfiniteVolume.step 0) (sampleEnv 0)) ≠ 0 := by
  intro h
  unfold verticalOriginArrow at h
  have hz : arrow 1 (sampleEnv 0) 0 -
      arrow 1 (SquareIce.translate ((2 : ℤ) • InfiniteVolume.step 0) (sampleEnv 0)) 0 = 0 := by
    exact_mod_cast h
  have htwo := verticalOriginArrow_twoStep_difference_sampleEnv_zero
  omega

/-- The concrete antisymmetric arrow is genuinely nonzero. -/
theorem twoStepAntiperiodicVertical_ne_zero : twoStepAntiperiodicVertical ≠ 0 := by
  intro hzero
  have hw0 : (twoStepAntiperiodicVertical : Environment → ℂ) =ᵐ[model.π]
      (fun _ => (0 : ℂ)) := by
    rw [show (twoStepAntiperiodicVertical : model.H) = 0 from hzero]
    exact Lp.coeFn_zero ℂ 2 model.π
  have hae := coeFn_twoStepAntiperiodicVertical.symm.trans hw0
  change ∀ᵐ η ∂orbitMeasure, verticalOriginArrow η -
    verticalOriginArrow (SquareIce.translate ((2 : ℤ) • InfiniteVolume.step 0) η) = 0 at hae
  have htorus : (fun z : Vertex 4 => verticalOriginArrow (sampleEnv z) -
      verticalOriginArrow (SquareIce.translate ((2 : ℤ) • InfiniteVolume.step 0) (sampleEnv z))) =ᵐ[orbitUniform]
      (fun _ => (0 : ℂ)) :=
    ae_of_ae_map measurable_sampleEnv.aemeasurable hae
  change ∀ᵐ z ∂orbitUniform, verticalOriginArrow (sampleEnv z) -
    verticalOriginArrow (SquareIce.translate ((2 : ℤ) • InfiniteVolume.step 0) (sampleEnv z)) = 0 at htorus
  rw [ae_iff] at htorus
  have hsingleton : orbitUniform {0} = 0 := by
    apply measure_mono_null (Set.singleton_subset_iff.mpr ?_) htorus
    exact verticalOriginArrow_twoStep_sampleEnv_zero_ne_zero
  rw [orbitUniform, PMF.toMeasure_uniformOfFintype_apply _
    (measurableSet_singleton (0 : Vertex 4))] at hsingleton
  simp at hsingleton

/-- The saturating finite-orbit phase pair has strictly positive energy. -/
theorem norm_sq_phase_pair_twoStepAntiperiodicVertical_pos :
    0 < ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 2)
        (evenLift model 2 twoStepAntiperiodicVertical)‖ ^ 2 +
      ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 2)
        (oddLift model twoStepAntiperiodicVertical)‖ ^ 2 := by
  rw [norm_sq_phase_pair_twoStepAntiperiodicVertical]
  have hn : 0 < ‖twoStepAntiperiodicVertical‖ :=
    norm_pos_iff.mpr twoStepAntiperiodicVertical_ne_zero
  nlinarith [sq_nonneg ‖twoStepAntiperiodicVertical‖]

end

end DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoSaturation.Client
