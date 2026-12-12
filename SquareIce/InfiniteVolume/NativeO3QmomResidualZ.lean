import SquareIce.InfiniteVolume.NativeO3QmomFourth

/-! Fourth moments of the two components of the residual current. -/

open scoped BigOperators ENNReal NNReal InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.NativeO3QmomResidualZ

open SquareIce SquareIce.Environment SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.O3QuantitativeBandMoments
open SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.NativeO3LocalMoments
open SquareIce.InfiniteVolume.NativeO3MaximumMoments
open SquareIce.InfiniteVolume.NativeO3EdgeExtension
open SquareIce.InfiniteVolume.NativeO3QmomFourth
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance residualZQmomNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance residualZQmomNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance residualZQmomOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The already-defined coefficient-one physical residual is the weighted
extension of the actual local primal-minus-residual field. -/
theorem augmentedLocalEdgeValue_localDifference_eq_residualZ
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (P : Datum2)
    (i : Axis) (a : Ω × GridOffset U) (x : Lattice) :
    augmentedLocalEdgeValue G U (fun g => localDifference U 1 one_pos g P) i a x =
      augmentedResidualZValue G U 1 one_pos P i a x := by
  rw [augmentedResidualZValue_eq_glued]
  rfl

/-- Convexity for the literal local difference, retaining all cell weights. -/
theorem fourthEnergy_localDifference_le (U : Rect) (g : Face U → ℝ) (P : Datum2) :
    fourthEnergy U (localDifference U 1 one_pos g P) ≤
      8 * (fourthEnergy U (nativePrimalField U g P) +
        fourthEnergy U (nativeResidualField U g P)) := by
  have h := fourthEnergy_add_le_eight U (nativePrimalField U g P)
    (-nativeResidualField U g P)
  have hneg : fourthEnergy U (-nativeResidualField U g P) =
      fourthEnergy U (nativeResidualField U g P) := by
    have hnegEdge (e : Edge U) : (-nativeResidualField U g P) e =
        -nativeResidualField U g P e := rfl
    unfold fourthEnergy horizontalFourthEnergy verticalFourthEnergy
    simp only [hnegEdge]
    ring_nf
  rw [← hneg]
  exact h

/-- The two directional fourth moments of the literal coefficient-one
physical residual are bounded by eight times its two cell fourth energies. -/
theorem integral_augmentedResidualZ_one_fourth_sum_le_cell
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (P : Datum2) (x : Lattice) :
    (∫ a, augmentedResidualZValue G U 1 one_pos P 0 a x ^ 4
        ∂(law D).prod (offsetLaw U)) +
      (∫ a, augmentedResidualZValue G U 1 one_pos P 1 a x ^ 4
        ∂(law D).prod (offsetLaw U)) ≤
      8 * ∫ a, (fourthEnergy U (nativePrimalField U
          (augmentedCellFaceData G U a 0) P) +
        fourthEnergy U (nativeResidualField U (augmentedCellFaceData G U a 0) P))
        ∂(law D).prod (offsetLaw U) := by
  let μ := (law D).prod (offsetLaw U)
  let A := augmentedJointCellDataMapOfFiniteRange G hrange U 0
  let F : (Face U → ℝ) → EdgeField U := fun g => nativePrimalField U g P
  let R : (Face U → ℝ) → EdgeField U := fun g => nativeResidualField U g P
  let Z : (Face U → ℝ) → EdgeField U := fun g => localDifference U 1 one_pos g P
  have h := integral_augmentedLocalEdgeValue_fourth_sum_le D G hrange U Z x
  have hmaj : Integrable (fun a => 8 * (fourthEnergy U (F (A.toFun a)) +
      fourthEnergy U (R (A.toFun a)))) μ :=
    (A.integrable_comp (fun g => 8 * (fourthEnergy U (F g) + fourthEnergy U (R g))))
  simp_rw [← augmentedLocalEdgeValue_localDifference_eq_residualZ]
  change (∫ a, augmentedLocalEdgeValue G U Z 0 a x ^ 4 ∂μ) +
      (∫ a, augmentedLocalEdgeValue G U Z 1 a x ^ 4 ∂μ) ≤ _
  calc
    _ ≤ ∫ a, fourthEnergy U (Z (A.toFun a)) ∂μ := h
    _ ≤ ∫ a, 8 * (fourthEnergy U (F (A.toFun a)) +
        fourthEnergy U (R (A.toFun a))) ∂μ := by
      apply integral_mono_of_nonneg
        (ae_of_all _ (fun a => fourthEnergy_nonneg U (Z (A.toFun a)))) hmaj
      exact ae_of_all _ (fun a => fourthEnergy_localDifference_le U (A.toFun a) P)
    _ = 8 * ∫ a, (fourthEnergy U (F (A.toFun a)) +
        fourthEnergy U (R (A.toFun a))) ∂μ := by rw [integral_const_mul]

end

end SquareIce.InfiniteVolume.NativeO3QmomResidualZ
