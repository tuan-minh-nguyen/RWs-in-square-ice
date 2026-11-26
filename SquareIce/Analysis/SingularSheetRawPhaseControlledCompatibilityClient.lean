import SquareIce.Analysis.SingularSheetRawPhaseControlledCompatibility
import SquareIce.Analysis.SingularSheetRawPhaseCutoffThreeClient
import SquareIce.Analysis.SingularSheetRawPhaseCutoffTwoClient

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Nonzero clients and a cutoff-three mismatch for controlled compatibility

The existing period-four vertical arrow is a nonzero vector in the controlled
four-step fixed subspace.  Its cutoff-three self inner products have real part
`4/9` and its odd-displacement part is nonzero.  Independently, the existing
period-six column model has nonzero cutoff-three phase-sector norm squares `6`
and `2/3`.  Thus the controlled compatibility cannot be asserted universally,
even at cutoff three.  These are fixed finite stationary models, not the
full-plane Gibbs law and not untruncated approximations.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawPhaseControlledCompatibility.Client

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetRawBridge
open DiscreteMikhlin.SingularSheetRawPhaseControlledCompatibility
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwo
open DiscreteMikhlin.SingularSheetRawPhaseCutoffThree
open DiscreteMikhlin.SingularSheetRawPhaseCutoffThree.Client
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwo.Client
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoSaturation.Client
open DiscreteMikhlin.SingularSheetRawPhaseDictionary.Client
open SquareIce SquareIce.MassiveMultiplier SquareIce.FiniteOrbitExample
open SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryModel SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.TorusLimit

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

/-- The controlled four-periodic subspace contains a nonzero square-ice
observable on the existing defect-orbit model. -/
theorem periodFour_controlled_subspace_nonempty :
    ∃ v : model.H, model.translateL ((4 : ℤ) • InfiniteVolume.step 0) v = v ∧ v ≠ 0 := by
  refine ⟨verticalOriginArrowL2 model, translate_four_verticalOriginArrowL2, ?_⟩
  intro hv
  have h := norm_sq_periodFourVerticalOriginArrowL2
  rw [hv] at h
  norm_num at h

/-- Exact nonzero even-sector self inner product on the controlled client. -/
theorem periodFour_cutoffThree_even_inner_re :
    (inner ℂ
      (RowTransferenceL2.phaseSeries model (truncatedSheetKernel 3)
        (evenLift model 2 (verticalOriginArrowL2 model)))
      (RowTransferenceL2.phaseSeries model (truncatedSheetKernel 3)
        (evenLift model 2 (verticalOriginArrowL2 model)))).re = 4 / 9 := by
  have hself : (inner ℂ
      (RowTransferenceL2.phaseSeries model (truncatedSheetKernel 3)
        (evenLift model 2 (verticalOriginArrowL2 model)))
      (RowTransferenceL2.phaseSeries model (truncatedSheetKernel 3)
        (evenLift model 2 (verticalOriginArrowL2 model)))).re =
      ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 3)
        (evenLift model 2 (verticalOriginArrowL2 model))‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  exact hself.trans phase_cutoffThree_even_periodFourVertical_norm_sq

/-- The general controlled inner-product theorem specializes to the nonzero
period-four square-ice client. -/
theorem periodFour_cutoffThree_controlled_inner_compatibility :
    inner ℂ
      (RowTransferenceL2.phaseSeries model (truncatedSheetKernel 3)
        (evenLift model 2 (verticalOriginArrowL2 model)))
      (RowTransferenceL2.phaseSeries model (truncatedSheetKernel 3)
        (evenLift model 2 (verticalOriginArrowL2 model))) =
    inner ℂ
      (RowTransferenceL2.phaseSeries model (truncatedSheetKernel 3)
        (oddLift model (verticalOriginArrowL2 model)))
      (RowTransferenceL2.phaseSeries model (truncatedSheetKernel 3)
        (oddLift model (verticalOriginArrowL2 model))) :=
  inner_phaseSeries_truncatedSheetKernel_compatibility_of_translate_four
    model 3 (verticalOriginArrowL2 model) (verticalOriginArrowL2 model)
      translate_four_verticalOriginArrowL2 translate_four_verticalOriginArrowL2

/-- The odd-displacement sum itself is nonzero on the controlled client. -/
theorem periodFour_cutoffThree_oddHorizontalPart_ne_zero :
    cutoffOddHorizontalPart model 3 (verticalOriginArrowL2 model) ≠ 0 := by
  intro hv
  have h := phase_cutoffThree_even_periodFourVertical_norm_sq
  rw [phaseSeries_truncatedSheetKernel_evenLift_of_translate_four model 3
    (verticalOriginArrowL2 model) translate_four_verticalOriginArrowL2, hv] at h
  norm_num at h

private lemma translate_six_sampleEnv_control (z : Vertex 6) :
    SquareIce.translate ((6 : ℤ) • InfiniteVolume.step 0) (sixColumnSampleEnv z) =
      sixColumnSampleEnv z := by
  rw [translate_sixColumnSampleEnv]
  have hz : vertexMod 6 ((6 : ℤ) • InfiniteVolume.step 0) = 0 := by decide
  rw [hz, zero_add]

private lemma translate_six_env_ae_control :
    ∀ᵐ η ∂sixColumnModel.π,
      SquareIce.translate ((6 : ℤ) • InfiniteVolume.step 0) η = η := by
  change ∀ᵐ η ∂sixColumnOrbitMeasure,
    SquareIce.translate ((6 : ℤ) • InfiniteVolume.step 0) η = η
  rw [sixColumnOrbitMeasure]
  have hsource : ∀ᵐ z ∂sixColumnOrbitUniform,
      SquareIce.translate ((6 : ℤ) • InfiniteVolume.step 0) (sixColumnSampleEnv z) =
        sixColumnSampleEnv z := ae_of_all _ translate_six_sampleEnv_control
  have hmap := (ae_map_iff (μ := sixColumnOrbitUniform)
    measurable_sixColumnSampleEnv.aemeasurable
    (measurableSet_eq_fun
      (InfiniteVolume.measurable_translate ((6 : ℤ) • InfiniteVolume.step 0)) measurable_id)).2 hsource
  simpa only [id_eq] using hmap

/-- Sixth horizontal translation fixes the nonzero column observable used in
the sharp mismatch calculation. -/
theorem translate_six_sixColumnOriginArrowL2 :
    sixColumnModel.translateL ((6 : ℤ) • InfiniteVolume.step 0) sixColumnOriginArrowL2 =
      sixColumnOriginArrowL2 := by
  apply Lp.ext
  filter_upwards [sixColumnModel.coeFn_translateL ((6 : ℤ) • InfiniteVolume.step 0)
    sixColumnOriginArrowL2, translate_six_env_ae_control] with η htranslate hη
  rw [htranslate, hη]

/-- For this six-periodic vector, the actual cutoff-three even output is the
actual cutoff-two even output; the new three-step difference vanishes. -/
theorem phase_cutoffThree_even_sixColumn_eq_cutoffTwo :
    RowTransferenceL2.phaseSeries sixColumnModel (truncatedSheetKernel 3)
      (evenLift sixColumnModel 2 sixColumnOriginArrowL2) =
    RowTransferenceL2.phaseSeries sixColumnModel (truncatedSheetKernel 2)
      (evenLift sixColumnModel 2 sixColumnOriginArrowL2) := by
  rw [phaseSeries_truncatedSheetKernel_three_evenLift,
    phaseSeries_truncatedSheetKernel_two_evenLift]
  simp only [cutoffThreeNear,
    cutoffThreeThird_eq_zero_of_translate_six sixColumnModel sixColumnOriginArrowL2
      translate_six_sixColumnOriginArrowL2, zero_add]

/-- The same exact cutoff-three/cutoff-two identification on the odd lift. -/
theorem phase_cutoffThree_odd_sixColumn_eq_cutoffTwo :
    RowTransferenceL2.phaseSeries sixColumnModel (truncatedSheetKernel 3)
      (oddLift sixColumnModel sixColumnOriginArrowL2) =
    RowTransferenceL2.phaseSeries sixColumnModel (truncatedSheetKernel 2)
      (oddLift sixColumnModel sixColumnOriginArrowL2) := by
  rw [phaseSeries_truncatedSheetKernel_three_oddLift,
    phaseSeries_truncatedSheetKernel_two_oddLift]
  simp only [cutoffThreeNear,
    cutoffThreeThird_eq_zero_of_translate_six sixColumnModel sixColumnOriginArrowL2
      translate_six_sixColumnOriginArrowL2, zero_add]

/-- Exact nonzero cutoff-three even-sector energy on the period-six model. -/
theorem phase_cutoffThree_even_sixColumn_norm_sq :
    ‖RowTransferenceL2.phaseSeries sixColumnModel (truncatedSheetKernel 3)
      (evenLift sixColumnModel 2 sixColumnOriginArrowL2)‖ ^ 2 = 6 := by
  rw [phase_cutoffThree_even_sixColumn_eq_cutoffTwo]
  exact phase_cutoffTwo_even_sixColumnOriginArrow_norm_sq

/-- Exact nonzero cutoff-three odd-sector energy on the period-six model. -/
theorem phase_cutoffThree_odd_sixColumn_norm_sq :
    ‖RowTransferenceL2.phaseSeries sixColumnModel (truncatedSheetKernel 3)
      (oddLift sixColumnModel sixColumnOriginArrowL2)‖ ^ 2 = 2 / 3 := by
  rw [phase_cutoffThree_odd_sixColumn_eq_cutoffTwo]
  exact phase_cutoffTwo_odd_sixColumnOriginArrow_norm_sq

/-- The cutoff-three sector norms are strictly separated on a nonzero input. -/
theorem phase_cutoffThree_sixColumn_norm_lt :
    ‖RowTransferenceL2.phaseSeries sixColumnModel (truncatedSheetKernel 3)
      (oddLift sixColumnModel sixColumnOriginArrowL2)‖ <
    ‖RowTransferenceL2.phaseSeries sixColumnModel (truncatedSheetKernel 3)
      (evenLift sixColumnModel 2 sixColumnOriginArrowL2)‖ := by
  have hnodd : 0 ≤ ‖RowTransferenceL2.phaseSeries sixColumnModel
      (truncatedSheetKernel 3) (oddLift sixColumnModel sixColumnOriginArrowL2)‖ :=
    norm_nonneg _
  have hneven : 0 ≤ ‖RowTransferenceL2.phaseSeries sixColumnModel
      (truncatedSheetKernel 3) (evenLift sixColumnModel 2 sixColumnOriginArrowL2)‖ :=
    norm_nonneg _
  nlinarith [phase_cutoffThree_even_sixColumn_norm_sq,
    phase_cutoffThree_odd_sixColumn_norm_sq]

/-- Universal phase-sector norm compatibility fails at cutoff three as well. -/
theorem cutoffThree_sector_norm_compatibility_fails :
    ¬ (∀ (D : StationaryModel) (v : D.H),
      ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 3) (evenLift D 2 v)‖ =
        ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 3) (oddLift D v)‖) := by
  intro h
  have hlt := phase_cutoffThree_sixColumn_norm_lt
  have heq := h sixColumnModel sixColumnOriginArrowL2
  rw [heq] at hlt
  exact lt_irrefl _ hlt

end

end DiscreteMikhlin.SingularSheetRawPhaseControlledCompatibility.Client
