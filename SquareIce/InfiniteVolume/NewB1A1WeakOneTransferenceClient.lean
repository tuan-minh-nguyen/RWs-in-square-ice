import SquareIce.InfiniteVolume.NewB1A1WeakOneTransference
import SquareIce.Analysis.AugmentedCutoffSpectralClient

/-!
# A nonconstant client of the augmented B1A1 weak endpoint

The fair checkerboard sign is a nonconstant unit observable in `L¹` of every
actual augmented law.  Both new B1A1 row estimates are specialized to that
observable on the lifted two-torus law at unit mass.  This is a client of the
analytic endpoint, not a square-ice cell statistic.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.B1A1WeakOneTransference.Client

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open SquareIce.TorusLimit
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.StreamGradientAssembly
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.InfiniteVolume.PhaseAugmented.B1A1WeakOneTransference
open InfiniteVolume.PhaseAugmented.StreamResolvent

noncomputable section

/-- The checkerboard sign belongs to `L¹` of every actual augmented law. -/
theorem memLp_clientPhaseSign_one (D : StationaryModel) :
    MemLp SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign 1 (law D) := by
  apply MemLp.of_bound SquareIce.Analysis.AugmentedCutoffSpectral.measurable_phaseSign.aestronglyMeasurable 1
  exact ae_of_all _ fun a => by rw [SquareIce.Analysis.AugmentedCutoffSpectral.norm_phaseSign]

/-- The exact counting-free `L¹` norm of the phase client on its probability
carrier is one. -/
@[simp] theorem eLpNorm_clientPhaseSign_one (D : StationaryModel) :
    eLpNorm SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign 1 (law D) = 1 := by
  calc
    eLpNorm SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign 1 (law D) =
        eLpNorm (fun _ : PhaseAugmented.Ω => (1 : ℂ)) 1 (law D) := by
      apply eLpNorm_congr_norm_ae
      exact ae_of_all _ fun a => by simp [SquareIce.Analysis.AugmentedCutoffSpectral.norm_phaseSign]
    _ = 1 := by
      rw [eLpNorm_const (1 : ℂ) (by norm_num : (1 : ℝ≥0∞) ≠ 0)
        (NeZero.ne (law D))]
      simp [measure_univ]

/-- The client is genuinely nonzero in the `L¹` seminorm. -/
theorem clientPhaseSign_eLpNorm_ne_zero (D : StationaryModel) :
    eLpNorm SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign 1 (law D) ≠ 0 := by
  rw [eLpNorm_clientPhaseSign_one]
  norm_num

/-- Nonconstancy holds before taking any almost-everywhere equivalence class. -/
theorem clientPhaseSign_nonconstant_witness :
    ∃ a b : PhaseAugmented.Ω, SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign a ≠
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

/-- Unit-mass B1A1 east-row client on the lifted two-torus law. -/
theorem twoTorus_clientPhaseSign_b1A1East_weak_one :
    wnorm (fun x => ∑' z : Lattice, streamGradientKernelOne 1 0 z *
      SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign (augTranslate z x)) 1 (law (finiteVolumeStationaryModel 2)) ≤
      (2 * (‖-(SquareIce.Stream.faceScale : ℂ)‖ₑ *
        (2 * (ENNReal.ofReal b2A2TightHighL1Bound + b2A2LowWeakConstant)))) * 1 := by
  have h := wnorm_streamGradientKernelOne_zero_weak_one
    (finiteVolumeStationaryModel 2) (μ := 1) (by norm_num)
    (memLp_clientPhaseSign_one (finiteVolumeStationaryModel 2))
  rwa [eLpNorm_clientPhaseSign_one] at h

/-- Unit-mass B1A1 diagonal-row client on the same nonconstant observable. -/
theorem twoTorus_clientPhaseSign_b1A1Diagonal_weak_one :
    wnorm (fun x => ∑' z : Lattice, streamGradientKernelOne 1 2 z *
      SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign (augTranslate z x)) 1 (law (finiteVolumeStationaryModel 2)) ≤
      (2 * (‖(SquareIce.Stream.faceScale : ℂ)‖ₑ *
        (2 * (ENNReal.ofReal b2A2TightHighL1Bound + b2A2LowWeakConstant)))) * 1 := by
  have h := wnorm_streamGradientKernelOne_two_weak_one
    (finiteVolumeStationaryModel 2) (μ := 1) (by norm_num)
    (memLp_clientPhaseSign_one (finiteVolumeStationaryModel 2))
  rwa [eLpNorm_clientPhaseSign_one] at h

end

end SquareIce.InfiniteVolume.PhaseAugmented.B1A1WeakOneTransference.Client
