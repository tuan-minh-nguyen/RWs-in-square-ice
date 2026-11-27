import SquareIce.InfiniteVolume.WeakActionTransference

/-!
# The augmented B1A1 weak-`(1,1)` rows

The raw B1A1 endpoint and generic untruncated action transference are already
available.  This file instantiates them on the two literal first-corrector
rows which use B1A1, retaining their face signs and raw spatial offsets.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.B1A1WeakOneTransference

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePRows
open SquareIce.InfiniteVolume.PhaseAugmented.WeakOneTransference
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.StreamGradientAssembly
open SquareIce.Transverse DiscreteMikhlin

noncomputable section

/-- Untruncated B1A1 east phase-gradient row at weak `(1,1)`. -/
theorem wnorm_streamGradientKernelOne_zero_weak_one
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    {f : Ω → ℂ} (hf : MemLp f 1 (law D)) :
    wnorm (fun x => ∑' z : Lattice, streamGradientKernelOne μ 0 z *
      f (augTranslate z x)) 1 (law D) ≤
      (2 * (‖-(SquareIce.Stream.faceScale : ℂ)‖ₑ *
        (2 * (ENNReal.ofReal b2A2TightHighL1Bound + b2A2LowWeakConstant)))) *
        eLpNorm f 1 (law D) :=
  wnorm_phaseRow_of_scaledReflectedRaw D
    (summable_streamGradientKernelOne hμ 0) massiveB1A1WeakConstant_ne_top
    (hasWeakType_one_one_massiveB1A1Kernel_mass_uniform hμ)
    (-(SquareIce.Stream.faceScale : ℂ)) rawStepZero
    (streamGradientKernelOne_zero_reindex_finiteP hμ) hf

/-- Untruncated B1A1 diagonal phase-gradient row at weak `(1,1)`. -/
theorem wnorm_streamGradientKernelOne_two_weak_one
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    {f : Ω → ℂ} (hf : MemLp f 1 (law D)) :
    wnorm (fun x => ∑' z : Lattice, streamGradientKernelOne μ 2 z *
      f (augTranslate z x)) 1 (law D) ≤
      (2 * (‖(SquareIce.Stream.faceScale : ℂ)‖ₑ *
        (2 * (ENNReal.ofReal b2A2TightHighL1Bound + b2A2LowWeakConstant)))) *
        eLpNorm f 1 (law D) :=
  wnorm_phaseRow_of_scaledReflectedRaw D
    (summable_streamGradientKernelOne hμ 2) massiveB1A1WeakConstant_ne_top
    (hasWeakType_one_one_massiveB1A1Kernel_mass_uniform hμ)
    (SquareIce.Stream.faceScale : ℂ) rawStepZeroOne
    (streamGradientKernelOne_two_reindex_finiteP hμ) hf

/-- Operator-form weak endpoint for the literal B1A1 east row. -/
theorem hasWeakType_streamGradientKernelOne_zero_weak_one
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (fun f x => ∑' z : Lattice, streamGradientKernelOne μ 0 z *
      f (augTranslate z x)) 1 1 (law D) (law D)
      (2 * (‖-(SquareIce.Stream.faceScale : ℂ)‖ₑ *
        (2 * (ENNReal.ofReal b2A2TightHighL1Bound + b2A2LowWeakConstant)))) :=
  hasWeakType_phaseRow_of_scaledReflectedRaw D
    (summable_streamGradientKernelOne hμ 0) massiveB1A1WeakConstant_ne_top
    (hasWeakType_one_one_massiveB1A1Kernel_mass_uniform hμ)
    (-(SquareIce.Stream.faceScale : ℂ)) rawStepZero
    (streamGradientKernelOne_zero_reindex_finiteP hμ)

/-- Operator-form weak endpoint for the literal B1A1 diagonal row. -/
theorem hasWeakType_streamGradientKernelOne_two_weak_one
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (fun f x => ∑' z : Lattice, streamGradientKernelOne μ 2 z *
      f (augTranslate z x)) 1 1 (law D) (law D)
      (2 * (‖(SquareIce.Stream.faceScale : ℂ)‖ₑ *
        (2 * (ENNReal.ofReal b2A2TightHighL1Bound + b2A2LowWeakConstant)))) :=
  hasWeakType_phaseRow_of_scaledReflectedRaw D
    (summable_streamGradientKernelOne hμ 2) massiveB1A1WeakConstant_ne_top
    (hasWeakType_one_one_massiveB1A1Kernel_mass_uniform hμ)
    (SquareIce.Stream.faceScale : ℂ) rawStepZeroOne
    (streamGradientKernelOne_two_reindex_finiteP hμ)

end

end SquareIce.InfiniteVolume.PhaseAugmented.B1A1WeakOneTransference
