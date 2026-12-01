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
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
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
      change (∫ a, (area U)⁻¹ * horizontalEnergy U (Φ (A.toFun a))
          ∂(law D).prod (offsetLaw U)) +
        (∫ a, (area U)⁻¹ * verticalEnergy U (Φ (A.toFun a))
          ∂(law D).prod (offsetLaw U)) =
        ∫ a, ‖Φ (A.toFun a)‖ ^ 2 ∂(law D).prod (offsetLaw U)
      rw [← integral_add
        (A.integrable_comp (fun g => (area U)⁻¹ * horizontalEnergy U (Φ g)))
        (A.integrable_comp (fun g => (area U)⁻¹ * verticalEnergy U (Φ g)))]
      apply integral_congr_ae
      exact ae_of_all _ (fun a => by
        dsimp only
        rw [norm_sq_eq_unnormalizedEnergy,unnormalizedEnergy_eq,mul_add])


/-- Covariance of the extension with the offset translated along with the
environment and the checkerboard phase. -/
theorem augmentedLocalEdgeValue_translate
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → EdgeField U) (i : Axis)
    (z x : Lattice) (a : Ω × GridOffset U) :
    augmentedLocalEdgeValue G U Φ i (augmentedJointTranslate U z a) (x-z) =
      augmentedLocalEdgeValue G U Φ i a x := by
  let S : CellIndexedField U := fun θ y =>
    Φ (augmentedCellFaceData G U (augTranslate z a.1,θ) y)
  let T : CellIndexedField U := fun θ y =>
    Φ (augmentedCellFaceData G U (a.1,θ) y)
  have hST (y : Lattice) :
      S (a.2-offsetCast U z) (y-z) = T a.2 y := by
    exact congrArg Φ (augmentedCellFaceData_translate G U z y a)
  change gluedCellData U S i (a.2-offsetCast U z) (x-z) =
    gluedCellData U T i a.2 x
  fin_cases i
  · exact gluedCellHorizontalData_translate_of_eq U S T z x (a.1.1,a.2) hST
  · exact gluedCellVerticalData_translate_of_eq U S T z x (a.1.1,a.2) hST

/-- The two current fields used by qdens, as functions of the actual
local face configuration. -/
def canonicalEnergyCurrent (U : Rect) (g : Face U → ℝ) (P : Datum2) :
    EdgeField U :=
  cellEnergyCurrent U g (datumConstant U (WithLp.fst P))
    (datumConstant U (WithLp.snd P))
    (WithLp.fst (localPrimalMinimizer U 1 one_pos g P))
    (localFlux U 1 one_pos g P)
    (FiniteCell.residual 1 (streamOperator U g) (localPrimalMinimizer U 1 one_pos g P))
    (localPotential U 1 one_pos g P).1 (canonicalCellResidual U g P)

def canonicalResidualCurrent (U : Rect) (g : Face U → ℝ) (P : Datum2)
    (s : ℝ) : EdgeField U :=
  s⁻¹ • cellResidualCurrent U g (datumConstant U (WithLp.fst P))
    (datumConstant U (WithLp.snd P))
    (WithLp.fst (localPrimalMinimizer U 1 one_pos g P))
    (localFlux U 1 one_pos g P)
    (FiniteCell.residual 1 (streamOperator U g) (localPrimalMinimizer U 1 one_pos g P))
    (localPotential U 1 one_pos g P).1 (canonicalCellResidual U g P)

/-- The required squared moment of the four stationary current
observables (two currents, two positive edge directions). -/
theorem exists_nativeExtendedCurrentSq_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ) (x : Lattice),
      U.m = U.n → (Fintype.card (Face U) : ℝ) ≤ 4^N →
      1 ≤ s → (N+1 : ℝ) ≤ L*s^2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2*s →
      let G := cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
      let μ := (law D).prod (offsetLaw U)
      ((∫ a, augmentedLocalEdgeValue G U (fun g => canonicalEnergyCurrent U g P) 0 a x ^ 2 ∂μ) +
       (∫ a, augmentedLocalEdgeValue G U (fun g => canonicalEnergyCurrent U g P) 1 a x ^ 2 ∂μ)) +
      ((∫ a, augmentedLocalEdgeValue G U (fun g => canonicalResidualCurrent U g P s) 0 a x ^ 2 ∂μ) +
       (∫ a, augmentedLocalEdgeValue G U (fun g => canonicalResidualCurrent U g P s) 1 a x ^ 2 ∂μ)) ≤
        C*(U.m:ℝ)^2*s^14 := by
  obtain ⟨C,hC,hbound⟩ := exists_nativeCellCurrentSq_bound D E hradius hcross S L hL
  refine ⟨C,hC,?_⟩
  intro N U P s x hU hcard hs hN hp hq
  dsimp only
  let G := cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
  let μ := (law D).prod (offsetLaw U)
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite :=
    cumulativeNormalized_finiteRange D (actualOddFiniteField D E hradius) N
  let A := augmentedJointCellDataMapOfFiniteRange G hrange U 0
  let Φd := fun g => canonicalEnergyCurrent U g P
  let Φg := fun g => canonicalResidualCurrent U g P s
  have hd := integral_augmentedLocalEdgeValue_sq_sum_le D G hrange U Φd x
  have hg := integral_augmentedLocalEdgeValue_sq_sum_le D G hrange U Φg x
  calc
    _ ≤ (∫ a, ‖Φd (A.toFun a)‖^2 ∂μ) + ∫ a, ‖Φg (A.toFun a)‖^2 ∂μ :=
      add_le_add hd hg
    _ = ∫ a, nativeCellCurrentSq U (A.toFun a) P s ∂μ := by
      rw [← integral_add (A.integrable_comp (fun g => ‖Φd g‖^2))
        (A.integrable_comp (fun g => ‖Φg g‖^2))] ; rfl
    _ ≤ _ := hbound N U P s hU hcard hs hN hp hq

end
end SquareIce.InfiniteVolume.NativeO3EdgeExtension
