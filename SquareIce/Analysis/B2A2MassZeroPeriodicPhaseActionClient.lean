import SquareIce.Analysis.B2A2MassZeroPeriodicPhaseAction
import SquareIce.Analysis.AugmentedCutoffSpectralClient

set_option warningAsError true

/-!
# Concrete two-torus client of the nontruncated mass-zero phase action

The input is the genuine nonconstant checkerboard observable on the lifted
period-two law.  The client records the nontruncated contraction, adjoint and
literal-row cutoff compatibility.  It makes no nonperiodic or cutoff-limit
claim.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier.MassZeroPeriodicPhaseAction.Client

noncomputable section

open SquareIce InfiniteVolume MassiveMultiplier Transverse DiscreteMikhlin
open SquareIce.TorusLimit
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.RowTransferenceL2
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveMultiplier.StreamGradientAssembly
open SquareIce.MassiveMultiplier.MassZeroAugmentedAction
open SquareIce.MassiveMultiplier.MassZeroDuality
open SquareIce.MassiveMultiplier.MassZeroPeriodicPhaseAction
open SquareIce.Analysis.PeriodicPhysicalSpectral
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod

local notation "D₂" => finiteVolumeStationaryModel 2

/-- The existing period proof for the actual lifted period-two law. -/
theorem twoTorusTranslationPeriod :
    SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D₂ 2 :=
  finiteVolumeTranslationPeriod_of_even (by decide)

/-- The nontruncated literal mass-zero operator contracts on the actual law. -/
theorem twoTorus_massZeroPhaseMultiplier_norm_le_one :
    ‖massZeroPhaseMultiplier (n := 2) D₂‖ ≤ 1 :=
  norm_massZeroPhaseMultiplier_le_one D₂ twoTorusTranslationPeriod

/-- Its action on the nonconstant checkerboard observable has norm at most its
unit input norm.  The input is nonzero by `twoTorus_phaseObservable_ne_zero`. -/
theorem twoTorus_massZeroPhaseMultiplier_phaseObservable_norm_le :
    ‖massZeroPhaseMultiplier (n := 2) D₂
      (phaseObservable D₂)‖ ≤ 1 := by
  calc
    ‖massZeroPhaseMultiplier (n := 2) D₂ (phaseObservable D₂)‖ ≤
        ‖phaseObservable D₂‖ :=
      norm_massZeroPhaseMultiplier_apply_le D₂ twoTorusTranslationPeriod _
    _ = 1 := norm_phaseObservable D₂

/-- The concrete adjoint uses the raw reversed-conjugate mass-zero symbol. -/
theorem twoTorus_massZeroPhaseMultiplier_adjoint :
    (massZeroPhaseMultiplier (n := 2) D₂).adjoint =
      massZeroAdjointPhaseMultiplier (n := 2) D₂ :=
  adjoint_massZeroPhaseMultiplier D₂ twoTorusTranslationPeriod

/-- Every mode of the concrete nontruncated operator has the literal raw
mass-zero symbol as its eigenvalue. -/
theorem twoTorus_massZeroPhaseMultiplier_modeOperator
    (q : Freq 2) (V : H D₂) :
    massZeroPhaseMultiplier (n := 2) D₂ (modeOperator D₂ q V) =
      b2A2SymbolTorus 0 (frequencyTorus q) • modeOperator D₂ q V :=
  massZeroPhaseMultiplier_modeOperator D₂ twoTorusTranslationPeriod q V


/-- The explicit nontruncated southwest row has the physical face-scale bound. -/
theorem twoTorus_massZeroSouthwestPhaseRow_norm_le :
    ‖massZeroSouthwestPhaseRow (n := 2) D₂‖ ≤ SquareIce.Stream.faceScale :=
  norm_massZeroSouthwestPhaseRow_le D₂ twoTorusTranslationPeriod

/-- The explicit nontruncated north row has the same physical bound. -/
theorem twoTorus_massZeroNorthPhaseRow_norm_le :
    ‖massZeroNorthPhaseRow (n := 2) D₂‖ ≤ SquareIce.Stream.faceScale :=
  norm_massZeroNorthPhaseRow_le D₂ twoTorusTranslationPeriod

/-- The concrete southwest modal formula retains the reflected symbol, negative
face scale and diagonal translation character. -/
theorem twoTorus_massZeroSouthwestPhaseRow_modeOperator
    (q : Freq 2) (V : H D₂) :
    massZeroSouthwestPhaseRow (n := 2) D₂ (modeOperator D₂ q V) =
      ((-(SquareIce.Stream.faceScale : ℂ)) *
        frequencyCharacter q (vertexMod 2 (twoIndexLattice rawStepZeroOne)) *
        b2A2SymbolTorus 0 (frequencyTorus (-q))) • modeOperator D₂ q V :=
  massZeroSouthwestPhaseRow_modeOperator D₂ twoTorusTranslationPeriod q V

/-- The actual southwest augmented cutoff commutes with the nontruncated
operator.  No convergence of those cutoffs is asserted. -/
theorem twoTorus_massZeroPhaseMultiplier_southwest_augmentedCutoff
    (s : Finset TwoIndex) (V : H D₂) :
    massZeroPhaseMultiplier (n := 2) D₂
        (augmentedLatticeCutoff D₂ (streamGradientKernelTwo 0 1) s V) =
      augmentedLatticeCutoff D₂ (streamGradientKernelTwo 0 1) s
        (massZeroPhaseMultiplier (n := 2) D₂ V) :=
  massZeroPhaseMultiplier_southwest_augmentedLatticeCutoff D₂ s V

/-- The actual north augmented cutoff enjoys the same compatibility. -/
theorem twoTorus_massZeroPhaseMultiplier_north_augmentedCutoff
    (s : Finset TwoIndex) (V : H D₂) :
    massZeroPhaseMultiplier (n := 2) D₂
        (augmentedLatticeCutoff D₂ (streamGradientKernelTwo 0 3) s V) =
      augmentedLatticeCutoff D₂ (streamGradientKernelTwo 0 3) s
        (massZeroPhaseMultiplier (n := 2) D₂ V) :=
  massZeroPhaseMultiplier_north_augmentedLatticeCutoff D₂ s V

end

end SquareIce.MassiveMultiplier.MassZeroPeriodicPhaseAction.Client
