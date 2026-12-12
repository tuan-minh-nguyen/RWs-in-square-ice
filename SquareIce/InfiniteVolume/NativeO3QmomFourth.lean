import SquareIce.InfiniteVolume.NativeO3EdgeExtension

/-!
# Fourth moments of the native weighted cell extension

The second-moment incidence estimate in `NativeO3EdgeExtension` does not by
itself control a fourth power of a weighted average. This file proves the
corresponding fourth-power Jensen estimate, retains the two half-weight
copies on a shared edge, and applies the exact finite-cell incidence sums.
The resulting stationary fourth moments are controlled by the literal
area-normalized cell fourth energy. No boundary term or source term is
removed.
-/

open scoped BigOperators ENNReal NNReal InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.NativeO3QmomFourth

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
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.NativeO3LocalMoments
open SquareIce.InfiniteVolume.NativeO3MaximumMoments
open SquareIce.InfiniteVolume.NativeO3EdgeExtension
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance qmomFourthNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance qmomFourthNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance qmomFourthOffsetProbability (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Fourth-power Jensen inequality for the horizontal weighted extension.
At a cell interface the two copies have weight `1/2`; away from an interface
the unique copy has weight one. -/
theorem augmentedLocalEdgeValue_horizontal_fourth_le
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → EdgeField U) (a : Ω × GridOffset U) (x : Lattice) :
    augmentedLocalEdgeValue G U Φ 0 a x ^ 4 ≤
      coordWeight U.n (gridHEdge U a.2 x).2 *
        (Φ (augmentedCellFaceData G U a x) (Sum.inl (gridHEdge U a.2 x))) ^ 4 +
      (if localCoordinate a.2.2 x.2 = 0 then
        coordWeight U.n (cellTopHEdge U a.2 x).2 *
          (Φ (augmentedCellFaceData G U a (x - step 1))
            (Sum.inl (cellTopHEdge U a.2 x))) ^ 4
      else 0) := by
  by_cases hb : localCoordinate a.2.2 x.2 = 0
  · have hw : coordWeight U.n (gridHEdge U a.2 x).2 = 1 / 2 := by
      simp [coordWeight, gridHEdge, localVertexCoordinate, hb]
    have ht : coordWeight U.n (cellTopHEdge U a.2 x).2 = 1 / 2 := by
      simp [coordWeight, cellTopHEdge]
    let A := Φ (augmentedCellFaceData G U a x) (Sum.inl (gridHEdge U a.2 x))
    let B := Φ (augmentedCellFaceData G U a (x - step 1))
      (Sum.inl (cellTopHEdge U a.2 x))
    have hAB := add_pow_four_le_eight_real A B
    simp only [augmentedLocalEdgeValue, gluedCellData, gluedCellHorizontalData,
      hb, if_pos, hw, ht]
    dsimp only [A, B] at hAB
    nlinarith
  · have hw : coordWeight U.n (gridHEdge U a.2 x).2 = 1 :=
      coordWeight_localVertex_eq_one a.2.2 x.2 hb
    simp [augmentedLocalEdgeValue, gluedCellData, gluedCellHorizontalData, hb, hw]

/-- Fourth-power Jensen inequality for the vertical weighted extension, with
exactly the same interface weights as the native second-moment extension. -/
theorem augmentedLocalEdgeValue_vertical_fourth_le
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → EdgeField U) (a : Ω × GridOffset U) (x : Lattice) :
    augmentedLocalEdgeValue G U Φ 1 a x ^ 4 ≤
      coordWeight U.m (gridVEdge U a.2 x).1 *
        (Φ (augmentedCellFaceData G U a x) (Sum.inr (gridVEdge U a.2 x))) ^ 4 +
      (if localCoordinate a.2.1 x.1 = 0 then
        coordWeight U.m (cellRightVEdge U a.2 x).1 *
          (Φ (augmentedCellFaceData G U a (x - step 0))
            (Sum.inr (cellRightVEdge U a.2 x))) ^ 4
      else 0) := by
  by_cases hb : localCoordinate a.2.1 x.1 = 0
  · have hw : coordWeight U.m (gridVEdge U a.2 x).1 = 1 / 2 := by
      simp [coordWeight, gridVEdge, localVertexCoordinate, hb]
    have ht : coordWeight U.m (cellRightVEdge U a.2 x).1 = 1 / 2 := by
      simp [coordWeight, cellRightVEdge]
    let A := Φ (augmentedCellFaceData G U a x) (Sum.inr (gridVEdge U a.2 x))
    let B := Φ (augmentedCellFaceData G U a (x - step 0))
      (Sum.inr (cellRightVEdge U a.2 x))
    have hAB := add_pow_four_le_eight_real A B
    simp only [augmentedLocalEdgeValue, gluedCellData, gluedCellVerticalData,
      hb, if_pos, hw, ht]
    dsimp only [A, B] at hAB
    nlinarith
  · have hw : coordWeight U.m (gridVEdge U a.2 x).1 = 1 :=
      coordWeight_localVertex_eq_one a.2.1 x.1 hb
    simp [augmentedLocalEdgeValue, gluedCellData, gluedCellVerticalData, hb, hw]

/-- Exact offset averaging controls the horizontal fourth moment by the
normalized horizontal cell fourth energy. -/
theorem integral_augmentedLocalEdgeValue_horizontal_fourth_le
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (Φ : (Face U → ℝ) → EdgeField U) (x : Lattice) :
    (∫ a, augmentedLocalEdgeValue G U Φ 0 a x ^ 4
        ∂(law D).prod (offsetLaw U)) ≤
      ∫ a, (area U)⁻¹ * horizontalFourthEnergy U
        (Φ (augmentedCellFaceData G U a 0)) ∂(law D).prod (offsetLaw U) := by
  let μ := (law D).prod (offsetLaw U)
  let A := augmentedCellDataFixedMapOfFiniteRange G hrange U 0 0
  let I : Ω × GridOffset U → ℝ := fun a =>
    coordWeight U.n (gridHEdge U a.2 x).2 *
      (Φ (augmentedCellFaceData G U a x) (Sum.inl (gridHEdge U a.2 x))) ^ 4 +
    (if localCoordinate a.2.2 x.2 = 0 then
      coordWeight U.n (cellTopHEdge U a.2 x).2 *
        (Φ (augmentedCellFaceData G U a (x - step 1))
          (Sum.inl (cellTopHEdge U a.2 x))) ^ 4
    else 0)
  have hiC := ((augmentedJointCellDataMapOfFiniteRange G hrange U x).prodSnd).integrable_comp
    (μ := μ) (fun gθ => coordWeight U.n (gridHEdge U gθ.2 x).2 *
      (Φ gθ.1 (Sum.inl (gridHEdge U gθ.2 x))) ^ 4)
  have hiP := ((augmentedJointCellDataMapOfFiniteRange G hrange U (x - step 1)).prodSnd).integrable_comp
    (μ := μ) (fun gθ => if localCoordinate gθ.2.2 x.2 = 0 then
      coordWeight U.n (cellTopHEdge U gθ.2 x).2 *
        (Φ gθ.1 (Sum.inl (cellTopHEdge U gθ.2 x))) ^ 4 else 0)
  have hiI : Integrable I μ := hiC.add hiP
  have hinc := integral_augmented_horizontalCellIncidence_of_finiteRange D G hrange U
    (fun g e => (Φ g (Sum.inl e)) ^ 4) x hiI
  change (∫ a, I a ∂μ) = _ at hinc
  calc
    _ ≤ ∫ a, I a ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ (fun a => by positivity)) hiI
        (ae_of_all _ (fun a => augmentedLocalEdgeValue_horizontal_fourth_le G U Φ a x))
    _ = (area U)⁻¹ * ∑ e : HEdge U, coordWeight U.n e.2 *
        (∫ a, (Φ (A.toFun a) (Sum.inl e)) ^ 4 ∂law D) := hinc
    _ = (area U)⁻¹ * ∫ a, horizontalFourthEnergy U (Φ (A.toFun a)) ∂law D := by
      congr 1
      calc
        _ = ∫ a, ∑ e : HEdge U, coordWeight U.n e.2 *
            (Φ (A.toFun a) (Sum.inl e)) ^ 4 ∂law D := by
          rw [integral_finsetSum]
          · simp_rw [integral_const_mul]
          · intro e _
            exact (A.integrable_comp (fun g => (Φ g (Sum.inl e)) ^ 4)).const_mul _
        _ = _ := by
          apply integral_congr_ae
          exact ae_of_all _ (fun a => by simp only [horizontalFourthEnergy])
    _ = ∫ a, (area U)⁻¹ * horizontalFourthEnergy U (Φ (A.toFun a)) ∂law D := by
      rw [integral_const_mul]
    _ = _ := (integral_augmentedCellObservable_atZero_eq_fixedOffset D G hrange U
      (fun g => (area U)⁻¹ * horizontalFourthEnergy U (Φ g))).symm

/-- The vertical fourth-moment incidence estimate; no edge is counted twice
at an interface beyond its two original half weights. -/
theorem integral_augmentedLocalEdgeValue_vertical_fourth_le
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (Φ : (Face U → ℝ) → EdgeField U) (x : Lattice) :
    (∫ a, augmentedLocalEdgeValue G U Φ 1 a x ^ 4
        ∂(law D).prod (offsetLaw U)) ≤
      ∫ a, (area U)⁻¹ * verticalFourthEnergy U
        (Φ (augmentedCellFaceData G U a 0)) ∂(law D).prod (offsetLaw U) := by
  let μ := (law D).prod (offsetLaw U)
  let A := augmentedCellDataFixedMapOfFiniteRange G hrange U 0 0
  let I : Ω × GridOffset U → ℝ := fun a =>
    coordWeight U.m (gridVEdge U a.2 x).1 *
      (Φ (augmentedCellFaceData G U a x) (Sum.inr (gridVEdge U a.2 x))) ^ 4 +
    (if localCoordinate a.2.1 x.1 = 0 then
      coordWeight U.m (cellRightVEdge U a.2 x).1 *
        (Φ (augmentedCellFaceData G U a (x - step 0))
          (Sum.inr (cellRightVEdge U a.2 x))) ^ 4
    else 0)
  have hiC := ((augmentedJointCellDataMapOfFiniteRange G hrange U x).prodSnd).integrable_comp
    (μ := μ) (fun gθ => coordWeight U.m (gridVEdge U gθ.2 x).1 *
      (Φ gθ.1 (Sum.inr (gridVEdge U gθ.2 x))) ^ 4)
  have hiP := ((augmentedJointCellDataMapOfFiniteRange G hrange U (x - step 0)).prodSnd).integrable_comp
    (μ := μ) (fun gθ => if localCoordinate gθ.2.1 x.1 = 0 then
      coordWeight U.m (cellRightVEdge U gθ.2 x).1 *
        (Φ gθ.1 (Sum.inr (cellRightVEdge U gθ.2 x))) ^ 4 else 0)
  have hiI : Integrable I μ := hiC.add hiP
  have hinc := integral_augmented_verticalCellIncidence_of_finiteRange D G hrange U
    (fun g e => (Φ g (Sum.inr e)) ^ 4) x hiI
  change (∫ a, I a ∂μ) = _ at hinc
  calc
    _ ≤ ∫ a, I a ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ (fun a => by positivity)) hiI
        (ae_of_all _ (fun a => augmentedLocalEdgeValue_vertical_fourth_le G U Φ a x))
    _ = (area U)⁻¹ * ∑ e : VEdge U, coordWeight U.m e.1 *
        (∫ a, (Φ (A.toFun a) (Sum.inr e)) ^ 4 ∂law D) := hinc
    _ = (area U)⁻¹ * ∫ a, verticalFourthEnergy U (Φ (A.toFun a)) ∂law D := by
      congr 1
      calc
        _ = ∫ a, ∑ e : VEdge U, coordWeight U.m e.1 *
            (Φ (A.toFun a) (Sum.inr e)) ^ 4 ∂law D := by
          rw [integral_finsetSum]
          · simp_rw [integral_const_mul]
          · intro e _
            exact (A.integrable_comp (fun g => (Φ g (Sum.inr e)) ^ 4)).const_mul _
        _ = _ := by
          apply integral_congr_ae
          exact ae_of_all _ (fun a => by simp only [verticalFourthEnergy])
    _ = ∫ a, (area U)⁻¹ * verticalFourthEnergy U (Φ (A.toFun a)) ∂law D := by
      rw [integral_const_mul]
    _ = _ := (integral_augmentedCellObservable_atZero_eq_fixedOffset D G hrange U
      (fun g => (area U)⁻¹ * verticalFourthEnergy U (Φ g))).symm

/-- The two directional fourth moments sum to the literal normalized cell
fourth energy, including both coordinate-boundary weights. -/
theorem integral_augmentedLocalEdgeValue_fourth_sum_le
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (Φ : (Face U → ℝ) → EdgeField U) (x : Lattice) :
    (∫ a, augmentedLocalEdgeValue G U Φ 0 a x ^ 4 ∂(law D).prod (offsetLaw U)) +
      (∫ a, augmentedLocalEdgeValue G U Φ 1 a x ^ 4 ∂(law D).prod (offsetLaw U)) ≤
      ∫ a, fourthEnergy U (Φ (augmentedCellFaceData G U a 0))
        ∂(law D).prod (offsetLaw U) := by
  let A := augmentedJointCellDataMapOfFiniteRange G hrange U 0
  have h₀ := integral_augmentedLocalEdgeValue_horizontal_fourth_le D G hrange U Φ x
  have h₁ := integral_augmentedLocalEdgeValue_vertical_fourth_le D G hrange U Φ x
  calc
    _ ≤ _ := add_le_add h₀ h₁
    _ = _ := by
      change (∫ a, (area U)⁻¹ * horizontalFourthEnergy U (Φ (A.toFun a))
          ∂(law D).prod (offsetLaw U)) +
        (∫ a, (area U)⁻¹ * verticalFourthEnergy U (Φ (A.toFun a))
          ∂(law D).prod (offsetLaw U)) =
        ∫ a, fourthEnergy U (Φ (A.toFun a)) ∂(law D).prod (offsetLaw U)
      rw [← integral_add
        (A.integrable_comp (fun g => (area U)⁻¹ * horizontalFourthEnergy U (Φ g)))
        (A.integrable_comp (fun g => (area U)⁻¹ * verticalFourthEnergy U (Φ g)))]
      apply integral_congr_ae
      exact ae_of_all _ (fun a => by dsimp only; unfold fourthEnergy; rw [mul_add])


/-- The primal component of the actual native finite-cell minimizer. -/
def nativePrimalField (U : Rect) (g : Face U → ℝ) (P : Datum2) : EdgeField U :=
  WithLp.fst (localPrimalMinimizer U 1 one_pos g P)

/-- The residual component of the same native finite-cell minimizer. -/
def nativeResidualField (U : Rect) (g : Face U → ℝ) (P : Datum2) : EdgeField U :=
  FiniteCell.residual 1 (streamOperator U g) (localPrimalMinimizer U 1 one_pos g P)

end

end SquareIce.InfiniteVolume.NativeO3QmomFourth
