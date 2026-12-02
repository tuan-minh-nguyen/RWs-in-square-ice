import SquareIce.Analysis.B2A2MassZeroAugmentedAction
import SquareIce.Analysis.AugmentedCutoffSpectralClient

set_option warningAsError true

/-!
# Nonconstant square-ice clients of the mass-zero augmented cutoffs

The nonconstant checkerboard sign is evaluated on the lifted two-torus law.
The formulas retain the raw reflection, cutoff coefficients, displacement
signs and actual `augTranslate`, including its checkerboard-phase update.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier.MassZeroAugmentedAction.Client

noncomputable section

open SquareIce InfiniteVolume MassiveMultiplier Transverse DiscreteMikhlin
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.RowTransferenceL2
open SquareIce.InfiniteVolume.PhaseAugmented.UntruncatedL2
open SquareIce.MassiveMultiplier.StreamGradientAssembly
open SquareIce.MassiveMultiplier.MassZeroAugmentedAction
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.TorusLimit
open SquareIce.Transference SquareIce.Transference.Untruncated

/-- Mass-zero southwest B2A2 cutoff evaluated on the genuine nonconstant
checkerboard observable of the lifted two-torus model. -/
theorem twoTorus_massZero_southwest_cutoff_phaseSign
    (s : Finset TwoIndex) :
    (phaseCutoff (finiteVolumeStationaryModel 2)
        (fun n => streamGradientKernelTwo 0 1 (finTwoArrowEquiv ℤ n)) s
        (phaseObservable (finiteVolumeStationaryModel 2)) :
        PhaseAugmented.Ω → ℂ) =ᵐ[law (finiteVolumeStationaryModel 2)]
      fun x => ∑ z ∈ s, cutoffCoefficient s
        (rawReflect (fun n => streamGradientKernelTwo 0 1 (finTwoArrowEquiv ℤ n))) z *
        phaseSign (augTranslate (-twoIndexLattice z) x) := by
  have hobs := coeFn_phaseObservable (finiteVolumeStationaryModel 2)
  have ht : ∀ z : TwoIndex, ∀ᵐ x ∂law (finiteVolumeStationaryModel 2),
      phaseObservable (finiteVolumeStationaryModel 2)
        (augTranslate (-twoIndexLattice z) x) =
        phaseSign (augTranslate (-twoIndexLattice z) x) := by
    intro z
    exact ae_comp (measurePreserving_augTranslate
      (finiteVolumeStationaryModel 2) (-twoIndexLattice z)) hobs
  filter_upwards [coeFn_phaseCutoff (finiteVolumeStationaryModel 2)
      (fun n => streamGradientKernelTwo 0 1 (finTwoArrowEquiv ℤ n)) s
      (phaseObservable (finiteVolumeStationaryModel 2)),
    ae_all_iff.mpr ht] with x hx ht
  rw [hx]
  unfold Transference.finiteActionConvolution
  apply Finset.sum_congr rfl
  intro z hz
  change cutoffCoefficient s
      (rawReflect (fun n => streamGradientKernelTwo 0 1 (finTwoArrowEquiv ℤ n))) z *
      phaseObservable (finiteVolumeStationaryModel 2)
        (augTranslate (-twoIndexLattice z) x) = _
  rw [ht z]

/-- Mass-zero north B2A2 cutoff on the same model and nonconstant observable. -/
theorem twoTorus_massZero_north_cutoff_phaseSign
    (s : Finset TwoIndex) :
    (phaseCutoff (finiteVolumeStationaryModel 2)
        (fun n => streamGradientKernelTwo 0 3 (finTwoArrowEquiv ℤ n)) s
        (phaseObservable (finiteVolumeStationaryModel 2)) :
        PhaseAugmented.Ω → ℂ) =ᵐ[law (finiteVolumeStationaryModel 2)]
      fun x => ∑ z ∈ s, cutoffCoefficient s
        (rawReflect (fun n => streamGradientKernelTwo 0 3 (finTwoArrowEquiv ℤ n))) z *
        phaseSign (augTranslate (-twoIndexLattice z) x) := by
  have hobs := coeFn_phaseObservable (finiteVolumeStationaryModel 2)
  have ht : ∀ z : TwoIndex, ∀ᵐ x ∂law (finiteVolumeStationaryModel 2),
      phaseObservable (finiteVolumeStationaryModel 2)
        (augTranslate (-twoIndexLattice z) x) =
        phaseSign (augTranslate (-twoIndexLattice z) x) := by
    intro z
    exact ae_comp (measurePreserving_augTranslate
      (finiteVolumeStationaryModel 2) (-twoIndexLattice z)) hobs
  filter_upwards [coeFn_phaseCutoff (finiteVolumeStationaryModel 2)
      (fun n => streamGradientKernelTwo 0 3 (finTwoArrowEquiv ℤ n)) s
      (phaseObservable (finiteVolumeStationaryModel 2)),
    ae_all_iff.mpr ht] with x hx ht
  rw [hx]
  unfold Transference.finiteActionConvolution
  apply Finset.sum_congr rfl
  intro z hz
  change cutoffCoefficient s
      (rawReflect (fun n => streamGradientKernelTwo 0 3 (finTwoArrowEquiv ℤ n))) z *
      phaseObservable (finiteVolumeStationaryModel 2)
        (augTranslate (-twoIndexLattice z) x) = _
  rw [ht z]

/-- The input in both clients is nonzero in the physical `L²` norm. -/
theorem twoTorus_phaseObservable_ne_zero :
    phaseObservable (finiteVolumeStationaryModel 2) ≠ 0 :=
  phaseObservable_ne_zero _

end

end SquareIce.MassiveMultiplier.MassZeroAugmentedAction.Client
