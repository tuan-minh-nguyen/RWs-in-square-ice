import SquareIce.InfiniteVolume.NativeO3PotentialMoments

/-!
# Weighted extension of arbitrary local edge observables

Reuse the native physical edge gluing and the exact fair-phase incidence
averaging. The local field is an arbitrary function of the finite cell face
data, so the result applies to both canonical currents without imposing
a solenoidal condition on them.
-/

open scoped BigOperators ENNReal NNReal InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.NativeO3EdgeExtension

open SquareIce SquareIce.Environment SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.O3QuantitativeBandMoments
open SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.NativeO3LocalMoments
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

open SquareIce.InfiniteVolume.NativeO3MaximumMoments

open SquareIce.InfiniteVolume.NativeO3PotentialMoments

noncomputable section

local instance o3NeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance o3NeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance o3OffsetProbability (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Use precisely the existing weighted extension on the physical grid. -/
def augmentedLocalEdgeValue (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → EdgeField U) (i : Axis) (a : Ω × GridOffset U)
    (x : Lattice) : ℝ :=
  gluedCellData U (fun θ y => Φ (augmentedCellFaceData G U (a.1,θ) y)) i a.2 x

/-- Pointwise Jensen inequality for the horizontal weighted extension,
including the half weights on edges shared by two cells. -/
theorem augmentedLocalEdgeValue_horizontal_sq_le
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → EdgeField U) (a : Ω × GridOffset U) (x : Lattice) :
    augmentedLocalEdgeValue G U Φ 0 a x ^ 2 ≤
      coordWeight U.n (gridHEdge U a.2 x).2 *
        (Φ (augmentedCellFaceData G U a x) (Sum.inl (gridHEdge U a.2 x))) ^ 2 +
      (if localCoordinate a.2.2 x.2 = 0 then
        coordWeight U.n (cellTopHEdge U a.2 x).2 *
          (Φ (augmentedCellFaceData G U a (x - step 1)) (Sum.inl (cellTopHEdge U a.2 x))) ^ 2
      else 0) := by
  by_cases hb : localCoordinate a.2.2 x.2 = 0
  · have hw : coordWeight U.n (gridHEdge U a.2 x).2 = 1/2 := by
      simp [coordWeight, gridHEdge, localVertexCoordinate, hb]
    have ht : coordWeight U.n (cellTopHEdge U a.2 x).2 = 1/2 := by
      simp [coordWeight, cellTopHEdge]
    simp only [augmentedLocalEdgeValue, gluedCellData, gluedCellHorizontalData, hb, if_pos, hw, ht]
    nlinarith [sq_nonneg
      (Φ (augmentedCellFaceData G U a x) (Sum.inl (gridHEdge U a.2 x)) -
        Φ (augmentedCellFaceData G U a (x-step 1)) (Sum.inl (cellTopHEdge U a.2 x)))]
  · have hw : coordWeight U.n (gridHEdge U a.2 x).2 = 1 :=
      coordWeight_localVertex_eq_one a.2.2 x.2 hb
    simp [augmentedLocalEdgeValue, gluedCellData, gluedCellHorizontalData, hb, hw]

/-- The horizontal directional second moment is bounded by the actual
normalized horizontal cell energy, with its exact boundary weights. -/
theorem integral_augmentedLocalEdgeValue_horizontal_sq_le
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite)
    (U : Rect) (Φ : (Face U → ℝ) → EdgeField U) (x : Lattice) :
    (∫ a, augmentedLocalEdgeValue G U Φ 0 a x ^ 2 ∂(law D).prod (offsetLaw U)) ≤
      ∫ a, (area U)⁻¹ * horizontalEnergy U (Φ (augmentedCellFaceData G U a 0))
        ∂(law D).prod (offsetLaw U) := by
  let μ := (law D).prod (offsetLaw U)
  let A := augmentedCellDataFixedMapOfFiniteRange G hrange U 0 0
  let I : Ω × GridOffset U → ℝ := fun a =>
    coordWeight U.n (gridHEdge U a.2 x).2 *
      (Φ (augmentedCellFaceData G U a x) (Sum.inl (gridHEdge U a.2 x))) ^ 2 +
    (if localCoordinate a.2.2 x.2 = 0 then
      coordWeight U.n (cellTopHEdge U a.2 x).2 *
        (Φ (augmentedCellFaceData G U a (x-step 1)) (Sum.inl (cellTopHEdge U a.2 x))) ^ 2
    else 0)
  have hiC := ((augmentedJointCellDataMapOfFiniteRange G hrange U x).prodSnd).integrable_comp
    (μ := μ) (fun gθ => coordWeight U.n (gridHEdge U gθ.2 x).2 *
      (Φ gθ.1 (Sum.inl (gridHEdge U gθ.2 x))) ^ 2)
  have hiP := ((augmentedJointCellDataMapOfFiniteRange G hrange U (x-step 1)).prodSnd).integrable_comp
    (μ := μ) (fun gθ => if localCoordinate gθ.2.2 x.2 = 0 then
      coordWeight U.n (cellTopHEdge U gθ.2 x).2 *
        (Φ gθ.1 (Sum.inl (cellTopHEdge U gθ.2 x))) ^ 2 else 0)
  have hiI : Integrable I μ := hiC.add hiP
  have hinc := integral_augmented_horizontalCellIncidence_of_finiteRange D G hrange U
    (fun g e => (Φ g (Sum.inl e))^2) x hiI
  change (∫ a, I a ∂μ) = _ at hinc
  calc
    _ ≤ ∫ a, I a ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ (fun a => sq_nonneg _)) hiI
        (ae_of_all _ (fun a => augmentedLocalEdgeValue_horizontal_sq_le G U Φ a x))
    _ = (area U)⁻¹ * ∑ e : HEdge U, coordWeight U.n e.2 *
        (∫ a, (Φ (A.toFun a) (Sum.inl e))^2 ∂law D) := hinc
    _ = (area U)⁻¹ * ∫ a, horizontalEnergy U (Φ (A.toFun a)) ∂law D := by
      congr 1
      calc
        _ = ∫ a, ∑ e : HEdge U, coordWeight U.n e.2 *
            (Φ (A.toFun a) (Sum.inl e))^2 ∂law D := by
          rw [integral_finsetSum]
          · simp_rw [integral_const_mul]
          · intro e _
            exact (A.integrable_comp (fun g => (Φ g (Sum.inl e))^2)).const_mul _
        _ = _ := by
          apply integral_congr_ae
          exact ae_of_all _ (fun a => by simp only [horizontalEnergy,pow_two,mul_assoc])
    _ = ∫ a, (area U)⁻¹ * horizontalEnergy U (Φ (A.toFun a)) ∂law D := by
      rw [integral_const_mul]
    _ = _ := (integral_augmentedCellObservable_atZero_eq_fixedOffset D G hrange U
      (fun g => (area U)⁻¹ * horizontalEnergy U (Φ g))).symm

/-- Pointwise Jensen inequality for the vertical weighted extension,
including the half weights on edges shared by two cells. -/
theorem augmentedLocalEdgeValue_vertical_sq_le
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → EdgeField U) (a : Ω × GridOffset U) (x : Lattice) :
    augmentedLocalEdgeValue G U Φ 1 a x ^ 2 ≤
      coordWeight U.m (gridVEdge U a.2 x).1 *
        (Φ (augmentedCellFaceData G U a x) (Sum.inr (gridVEdge U a.2 x))) ^ 2 +
      (if localCoordinate a.2.1 x.1 = 0 then
        coordWeight U.m (cellRightVEdge U a.2 x).1 *
          (Φ (augmentedCellFaceData G U a (x - step 0)) (Sum.inr (cellRightVEdge U a.2 x))) ^ 2
      else 0) := by
  by_cases hb : localCoordinate a.2.1 x.1 = 0
  · have hw : coordWeight U.m (gridVEdge U a.2 x).1 = 1/2 := by
      simp [coordWeight, gridVEdge, localVertexCoordinate, hb]
    have ht : coordWeight U.m (cellRightVEdge U a.2 x).1 = 1/2 := by
      simp [coordWeight, cellRightVEdge]
    simp only [augmentedLocalEdgeValue, gluedCellData, gluedCellVerticalData, hb, if_pos, hw, ht]
    nlinarith [sq_nonneg
      (Φ (augmentedCellFaceData G U a x) (Sum.inr (gridVEdge U a.2 x)) -
        Φ (augmentedCellFaceData G U a (x-step 0)) (Sum.inr (cellRightVEdge U a.2 x)))]
  · have hw : coordWeight U.m (gridVEdge U a.2 x).1 = 1 :=
      coordWeight_localVertex_eq_one a.2.1 x.1 hb
    simp [augmentedLocalEdgeValue, gluedCellData, gluedCellVerticalData, hb, hw]

/-- The vertical directional second moment is bounded by the actual
normalized vertical cell energy, with its exact boundary weights. -/
theorem integral_augmentedLocalEdgeValue_vertical_sq_le
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite)
    (U : Rect) (Φ : (Face U → ℝ) → EdgeField U) (x : Lattice) :
    (∫ a, augmentedLocalEdgeValue G U Φ 1 a x ^ 2 ∂(law D).prod (offsetLaw U)) ≤
      ∫ a, (area U)⁻¹ * verticalEnergy U (Φ (augmentedCellFaceData G U a 0))
        ∂(law D).prod (offsetLaw U) := by
  let μ := (law D).prod (offsetLaw U)
  let A := augmentedCellDataFixedMapOfFiniteRange G hrange U 0 0
  let I : Ω × GridOffset U → ℝ := fun a =>
    coordWeight U.m (gridVEdge U a.2 x).1 *
      (Φ (augmentedCellFaceData G U a x) (Sum.inr (gridVEdge U a.2 x))) ^ 2 +
    (if localCoordinate a.2.1 x.1 = 0 then
      coordWeight U.m (cellRightVEdge U a.2 x).1 *
        (Φ (augmentedCellFaceData G U a (x-step 0)) (Sum.inr (cellRightVEdge U a.2 x))) ^ 2
    else 0)
  have hiC := ((augmentedJointCellDataMapOfFiniteRange G hrange U x).prodSnd).integrable_comp
    (μ := μ) (fun gθ => coordWeight U.m (gridVEdge U gθ.2 x).1 *
      (Φ gθ.1 (Sum.inr (gridVEdge U gθ.2 x))) ^ 2)
  have hiP := ((augmentedJointCellDataMapOfFiniteRange G hrange U (x-step 0)).prodSnd).integrable_comp
    (μ := μ) (fun gθ => if localCoordinate gθ.2.1 x.1 = 0 then
      coordWeight U.m (cellRightVEdge U gθ.2 x).1 *
        (Φ gθ.1 (Sum.inr (cellRightVEdge U gθ.2 x))) ^ 2 else 0)
  have hiI : Integrable I μ := hiC.add hiP
  have hinc := integral_augmented_verticalCellIncidence_of_finiteRange D G hrange U
    (fun g e => (Φ g (Sum.inr e))^2) x hiI
  change (∫ a, I a ∂μ) = _ at hinc
  calc
    _ ≤ ∫ a, I a ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ (fun a => sq_nonneg _)) hiI
        (ae_of_all _ (fun a => augmentedLocalEdgeValue_vertical_sq_le G U Φ a x))
    _ = (area U)⁻¹ * ∑ e : VEdge U, coordWeight U.m e.1 *
        (∫ a, (Φ (A.toFun a) (Sum.inr e))^2 ∂law D) := hinc
    _ = (area U)⁻¹ * ∫ a, verticalEnergy U (Φ (A.toFun a)) ∂law D := by
      congr 1
      calc
        _ = ∫ a, ∑ e : VEdge U, coordWeight U.m e.1 *
            (Φ (A.toFun a) (Sum.inr e))^2 ∂law D := by
          rw [integral_finsetSum]
          · simp_rw [integral_const_mul]
          · intro e _
            exact (A.integrable_comp (fun g => (Φ g (Sum.inr e))^2)).const_mul _
        _ = _ := by
          apply integral_congr_ae
          exact ae_of_all _ (fun a => by simp only [verticalEnergy,pow_two,mul_assoc])
    _ = ∫ a, (area U)⁻¹ * verticalEnergy U (Φ (A.toFun a)) ∂law D := by
      rw [integral_const_mul]
    _ = _ := (integral_augmentedCellObservable_atZero_eq_fixedOffset D G hrange U
      (fun g => (area U)⁻¹ * verticalEnergy U (Φ g))).symm

/-- Both directional bounds sum to the original full normalized cell
energy. No factor is lost at a shared edge. -/
theorem integral_augmentedLocalEdgeValue_sq_sum_le
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite)
    (U : Rect) (Φ : (Face U → ℝ) → EdgeField U) (x : Lattice) :
    (∫ a, augmentedLocalEdgeValue G U Φ 0 a x ^ 2 ∂(law D).prod (offsetLaw U)) +
      (∫ a, augmentedLocalEdgeValue G U Φ 1 a x ^ 2 ∂(law D).prod (offsetLaw U)) ≤
      ∫ a, ‖Φ (augmentedCellFaceData G U a 0)‖ ^ 2 ∂(law D).prod (offsetLaw U) := by
  let A := augmentedJointCellDataMapOfFiniteRange G hrange U 0
  have h₀ := integral_augmentedLocalEdgeValue_horizontal_sq_le D G hrange U Φ x
  have h₁ := integral_augmentedLocalEdgeValue_vertical_sq_le D G hrange U Φ x
  calc
    _ ≤ _ := add_le_add h₀ h₁
    _ = _ := by
      rw [← integral_add
        (A.integrable_comp (fun g => (area U)⁻¹ * horizontalEnergy U (Φ g)))
        (A.integrable_comp (fun g => (area U)⁻¹ * verticalEnergy U (Φ g)))]
      apply integral_congr_ae
      exact ae_of_all _ (fun a => by
        rw [norm_sq_eq_unnormalizedEnergy,unnormalizedEnergy_eq,mul_add])

end
end SquareIce.InfiniteVolume.NativeO3EdgeExtension
