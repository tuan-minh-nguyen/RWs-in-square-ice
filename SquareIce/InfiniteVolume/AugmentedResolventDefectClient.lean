import SquareIce.InfiniteVolume.AugmentedResolventDefect
import SquareIce.Analysis.AugmentedCutoffSpectralClient

/-!
# Nonconstant `L⁴` clients of the augmented resolvent defect

The lifted two-torus stationary law and the fair checkerboard sign give an
actual nonzero, nonconstant observable. At masses one and two, the Green
resolvent defect has numerical upper bound `1/2`. The second stream corrector
at the reversed pair of masses has the explicit upper bound `4 * sqrt π`.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect.Client

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open SquareIce.MassiveHeat SquareIce.TorusLimit
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect

noncomputable section

instance clientFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The checkerboard sign lies in `L⁴` of every actual augmented law. -/
lemma memLp_clientPhaseSignFour (D : StationaryModel) :
    MemLp SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign 4 (law D) := by
  apply MemLp.of_bound
    SquareIce.Analysis.AugmentedCutoffSpectral.measurable_phaseSign.aestronglyMeasurable 1
  exact ae_of_all _ fun a => by
    rw [SquareIce.Analysis.AugmentedCutoffSpectral.norm_phaseSign]

/-- The nonconstant checkerboard observable as an actual `L⁴` vector. -/
noncomputable def clientPhaseSignFour (D : StationaryModel) : Lp ℂ 4 (law D) :=
  (memLp_clientPhaseSignFour D).toLp
    SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign

/-- Its norm is exactly one, not merely bounded by one. -/
@[simp] theorem norm_clientPhaseSignFour (D : StationaryModel) :
    ‖clientPhaseSignFour D‖ = 1 := by
  unfold clientPhaseSignFour
  rw [Lp.norm_toLp]
  have he : eLpNorm SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign 4
      (law D) = 1 := by
    calc
      eLpNorm SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign 4 (law D) =
          eLpNorm (fun _ : PhaseAugmented.Ω => (1 : ℂ)) 4 (law D) := by
        apply eLpNorm_congr_norm_ae
        exact ae_of_all _ fun a => by
          simp [SquareIce.Analysis.AugmentedCutoffSpectral.norm_phaseSign]
      _ = 1 := by
        rw [eLpNorm_const (1 : ℂ) (by norm_num : (4 : ℝ≥0∞) ≠ 0)
          (NeZero.ne (law D))]
        simp [measure_univ]
  rw [he]
  exact ENNReal.toReal_one

/-- Non-vacuity in the Banach space. -/
theorem clientPhaseSignFour_ne_zero (D : StationaryModel) :
    clientPhaseSignFour D ≠ 0 := by
  intro h
  have hn := norm_clientPhaseSignFour D
  rw [h, norm_zero] at hn
  norm_num at hn

/-- Nonconstancy already holds before taking the `L⁴` equivalence class. -/
theorem phaseSign_nonconstant_witness :
    ∃ a b : PhaseAugmented.Ω,
      SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign a ≠
        SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign b := by
  let ω : Environment :=
    { omega1 := fun _ => 1
      omega2 := fun _ => 1
      omega1_pm := fun _ => Or.inl rfl
      omega2_pm := fun _ => Or.inl rfl
      ice := fun _ => by norm_num }
  refine ⟨(ω, 0), (ω, 1), ?_⟩
  simp only [SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign_zero,
    SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign_one]
  norm_num

/-- Numerical Green-defect client on the lifted two-torus law. -/
theorem twoTorus_clientPhaseSignFour_greenDefect :
    ‖walkResolvent (finiteVolumeStationaryModel 2) 4 1
        (clientPhaseSignFour (finiteVolumeStationaryModel 2)) -
      walkResolvent (finiteVolumeStationaryModel 2) 4 2
        (clientPhaseSignFour (finiteVolumeStationaryModel 2))‖ ≤ (1 / 2 : ℝ) := by
  have h := norm_walkResolvent_sub_resolvent_le
    (finiteVolumeStationaryModel 2) 4 (μ := 1) (ν := 2)
    (by norm_num) (by norm_num) (clientPhaseSignFour (finiteVolumeStationaryModel 2))
  rw [norm_clientPhaseSignFour] at h
  norm_num at h
  exact h

/-- Exact sign and composition in the same nonconstant `L⁴` client. -/
theorem twoTorus_clientPhaseSignFour_greenDefect_identity :
    walkResolvent (finiteVolumeStationaryModel 2) 4 1
        (clientPhaseSignFour (finiteVolumeStationaryModel 2)) -
      walkResolvent (finiteVolumeStationaryModel 2) 4 2
        (clientPhaseSignFour (finiteVolumeStationaryModel 2)) =
      (((2 - 1 : ℝ) : ℂ)) •
        walkResolvent (finiteVolumeStationaryModel 2) 4 1
          (walkResolvent (finiteVolumeStationaryModel 2) 4 2
            (clientPhaseSignFour (finiteVolumeStationaryModel 2))) := by
  exact walkResolvent_sub_resolvent (finiteVolumeStationaryModel 2) 4
    (by norm_num) (by norm_num) (clientPhaseSignFour (finiteVolumeStationaryModel 2))

/-- A nonconstant client of the second-corrector mass defect. -/
theorem twoTorus_clientPhaseSignFour_correctorTwoDefect :
    ‖streamCorrectorTwo (finiteVolumeStationaryModel 2) 4 2
        (clientPhaseSignFour (finiteVolumeStationaryModel 2)) -
      streamCorrectorTwo (finiteVolumeStationaryModel 2) 4 1
        (clientPhaseSignFour (finiteVolumeStationaryModel 2))‖ ≤
      4 * Real.sqrt Real.pi := by
  have h := norm_streamCorrectorTwo_sub_resolvent_le
    (finiteVolumeStationaryModel 2) 4 (μ := 2) (ν := 1)
    (by norm_num) (by norm_num) (clientPhaseSignFour (finiteVolumeStationaryModel 2))
  rw [norm_clientPhaseSignFour] at h
  norm_num at h
  calc
    _ ≤ (1 / 2 : ℝ) * (8 * Real.sqrt Real.pi) := h
    _ = 4 * Real.sqrt Real.pi := by ring

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect.Client
