import SquareIce.InfiniteVolume.NativeO3EdgeExtension
import SquareIce.Analysis.O3ActualCellCoherentSecondMoment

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
open SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment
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

/-- Corrected coherent arbitrary-radius moments transported to every native
cell face. This repeats only the E3-independent phase/offset transport, with
`CoherentE3Input` replacing the legacy unrestricted sign record. -/
theorem exists_coherentNativeCellFace_even_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (z : Face U),
      (∫ a, augmentedCellFaceData
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N)
          U a 0 z ^ (2 * p) ∂(law D).prod (offsetLaw U)) ≤
        C * (N + 1 : ℝ) ^ p := by
  obtain ⟨C, hC, hbound⟩ := coherent_exists_cumulativeOriginalNormalizedValue_even_bound
    D E hradius hcross S p hp
  refine ⟨C, hC, ?_⟩
  intro N U z
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite N
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite N
  apply integral_joint_le_of_env_sections D U
  · exact (augmentedJointCellDataMapOfFiniteRange G hrange U 0).integrable_comp
      (fun g => g z ^ (2 * p))
  · intro θ
    exact (augmentedCellDataFixedMapOfFiniteRange G hrange U θ 0).integrable_comp
      (fun g => g z ^ (2 * p))
  · intro σ θ
    change (∫ ω, ((cumulativeNormalizedPhaseField D hfinite N).toFun σ ω
      (cellAnchor U θ 0 + ((z.1.val : ℤ), (z.2.val : ℤ)))) ^ (2 * p) ∂D.π) ≤ _
    rw [integral_cumulativePhase_even_eq_original]
    exact hbound N _

/-- Native local-cell energy moments with the corrected coherent sign law.
The datum/source estimates are exactly those of the native energy theorem. -/
theorem exists_coherentNativeLocalEnergy_even_bound_of_scale
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ),
      1 ≤ s → (N + 1 : ℝ) ≤ L * s ^ 2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2 * s →
      (∫ a, localCellEnergy U (augmentedCellFaceData
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) U a 0)
        P ^ (k + 1) ∂(law D).prod (offsetLaw U)) ≤ C * s ^ (2 * (k + 1)) := by
  obtain ⟨C, hC, hbound⟩ := exists_coherentNativeCellFace_even_bound
    D E hradius hcross S (k + 1) (by omega)
  let c : ℝ := 32 ^ (k + 1) * 2 ^ k
  refine ⟨c * (1 + C * L ^ (k + 1)), by positivity, ?_⟩
  intro N U P s hs hN hp hq
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite N
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite N
  have h := integral_localCellEnergy_pow_le_of_faceMoments
    ((law D).prod (offsetLaw U)) U (augmentedJointCellDataMapOfFiniteRange G hrange U 0)
    P hs hp hq k (fun z => hbound N U z)
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (N + 1 : ℝ)) hN (k + 1)
  rw [mul_pow, ← pow_mul] at hpow
  calc
    _ ≤ c * (s ^ (2 * (k + 1)) + C * (N + 1 : ℝ) ^ (k + 1)) := h
    _ ≤ c * (s ^ (2 * (k + 1)) + C * (L ^ (k + 1) * s ^ (2 * (k + 1)))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hpow hC.le)) (by positivity)
    _ = _ := by ring

/-- The area-exact native fourth cell energy and primal/residual bound under
`CoherentE3Input`; no legacy fixed-phase moment theorem is invoked. -/
theorem exists_coherentNativeLocalPrimalResidual_fourth_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ),
      1 ≤ s → (N + 1 : ℝ) ≤ L * s ^ 2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2 * s →
      (∫ a,
        let g := augmentedCellFaceData
          (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) U a 0
        fourthEnergy U (WithLp.fst (localPrimalMinimizer U 1 one_pos g P)) +
          fourthEnergy U (FiniteCell.residual 1 (streamOperator U g)
            (localPrimalMinimizer U 1 one_pos g P))
        ∂(law D).prod (offsetLaw U)) ≤ C * area U * s ^ 4 := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_coherentNativeLocalEnergy_even_bound_of_scale D E hradius hcross S 1 L hL
  refine ⟨2 * C, by positivity, ?_⟩
  intro N U P s hs hN hp hq
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite N
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite N
  let A := augmentedJointCellDataMapOfFiniteRange G hrange U 0
  let Φ : (Face U → ℝ) → ℝ := fun g =>
    fourthEnergy U (WithLp.fst (localPrimalMinimizer U 1 one_pos g P)) +
      fourthEnergy U (FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P))
  change (∫ a, Φ (A.toFun a) ∂(law D).prod (offsetLaw U)) ≤ _
  have h := hbound N U P s hs hN hp hq
  change (∫ a, localCellEnergy U (A.toFun a) P ^ 2
    ∂(law D).prod (offsetLaw U)) ≤ C * s ^ 4 at h
  calc
    _ ≤ ∫ a, 2 * area U * localCellEnergy U (A.toFun a) P ^ 2
        ∂(law D).prod (offsetLaw U) :=
      integral_mono (A.integrable_comp Φ)
        (A.integrable_comp (fun g => 2 * area U * localCellEnergy U g P ^ 2))
        (fun a => localPrimalResidual_fourthEnergy_le U (A.toFun a) P)
    _ = 2 * area U * (∫ a, localCellEnergy U (A.toFun a) P ^ 2
        ∂(law D).prod (offsetLaw U)) := by rw [integral_const_mul]
    _ ≤ 2 * area U * (C * s ^ 4) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) (area_pos U).le)
    _ = _ := by ring

/-- Stationary fourth moments of both weighted extensions, controlled by the
stronger `s^4` cell bound. This theorem needs no maximum-moment or square-cell
hypothesis. -/
theorem exists_nativeExtendedPrimalResidual_fourth_bound_s4
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ) (x : Lattice),
      1 ≤ s → (N + 1 : ℝ) ≤ L * s ^ 2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2 * s →
      let G := cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
      let μ := (law D).prod (offsetLaw U)
      ((∫ a, augmentedLocalEdgeValue G U (fun g => nativePrimalField U g P) 0 a x ^ 4 ∂μ) +
       (∫ a, augmentedLocalEdgeValue G U (fun g => nativePrimalField U g P) 1 a x ^ 4 ∂μ)) +
      ((∫ a, augmentedLocalEdgeValue G U (fun g => nativeResidualField U g P) 0 a x ^ 4 ∂μ) +
       (∫ a, augmentedLocalEdgeValue G U (fun g => nativeResidualField U g P) 1 a x ^ 4 ∂μ)) ≤
        C * area U * s ^ 4 := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_coherentNativeLocalPrimalResidual_fourth_bound D E hradius hcross S L hL
  refine ⟨C, hC, ?_⟩
  intro N U P s x hs hN hp hq
  dsimp only
  let G := cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
  let μ := (law D).prod (offsetLaw U)
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D (actualOddFiniteField D E hradius) N
  let A := augmentedJointCellDataMapOfFiniteRange G hrange U 0
  let ΦF := fun g => nativePrimalField U g P
  let ΦR := fun g => nativeResidualField U g P
  have hF := integral_augmentedLocalEdgeValue_fourth_sum_le D G hrange U ΦF x
  have hR := integral_augmentedLocalEdgeValue_fourth_sum_le D G hrange U ΦR x
  have h := hbound N U P s hs hN hp hq
  change (∫ a, fourthEnergy U (ΦF (A.toFun a)) + fourthEnergy U (ΦR (A.toFun a))
    ∂μ) ≤ C * area U * s ^ 4 at h
  calc
    _ ≤ (∫ a, fourthEnergy U (ΦF (A.toFun a)) ∂μ) +
        ∫ a, fourthEnergy U (ΦR (A.toFun a)) ∂μ := add_le_add hF hR
    _ = ∫ a, fourthEnergy U (ΦF (A.toFun a)) + fourthEnergy U (ΦR (A.toFun a)) ∂μ := by
      rw [integral_add (A.integrable_comp (fun g => fourthEnergy U (ΦF g)))
        (A.integrable_comp (fun g => fourthEnergy U (ΦR g)))]
    _ ≤ _ := h

/-- The native cell form of the fourth-energy line of `qmom`. On a square of
side `r`, the published `r^2*s^8` bound follows from the stronger area-exact
`s^4` estimate; the face-cardinality/maximum hypotheses are not needed. -/
theorem exists_nativeQmomCellFourth_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ),
      U.m = U.n → 1 ≤ s → (N + 1 : ℝ) ≤ L * s ^ 2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2 * s →
      (∫ a,
        let g := augmentedCellFaceData
          (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) U a 0
        fourthEnergy U (nativePrimalField U g P) + fourthEnergy U (nativeResidualField U g P)
        ∂(law D).prod (offsetLaw U)) ≤ C * (U.m : ℝ) ^ 2 * s ^ 8 := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_coherentNativeLocalPrimalResidual_fourth_bound D E hradius hcross S L hL
  refine ⟨C, hC, ?_⟩
  intro N U P s hU hs hN hp hq
  have h := hbound N U P s hs hN hp hq
  change (∫ a,
    let g := augmentedCellFaceData
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) U a 0
    fourthEnergy U (nativePrimalField U g P) + fourthEnergy U (nativeResidualField U g P)
    ∂(law D).prod (offsetLaw U)) ≤ C * area U * s ^ 4 at h
  have hs4 : s ^ 4 ≤ s ^ 8 := pow_le_pow_right₀ hs (by decide)
  have harea : area U = (U.m : ℝ) ^ 2 := by
    unfold area
    rw [hU]
    ring
  calc
    _ ≤ C * area U * s ^ 4 := h
    _ ≤ C * area U * s ^ 8 :=
      mul_le_mul_of_nonneg_left hs4 (mul_nonneg hC.le (area_pos U).le)
    _ = _ := by rw [harea]

/-- Fourth-moment version of the stationary residual-current estimate used
after `qmom`. All four integrals concern the actual weighted native primal and
residual fields at one lattice point; no independence or sharper mixed-moment
assumption is introduced. -/
theorem exists_nativeQmomExtendedPrimalResidual_fourth_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ) (x : Lattice),
      U.m = U.n → 1 ≤ s → (N + 1 : ℝ) ≤ L * s ^ 2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2 * s →
      let G := cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
      let μ := (law D).prod (offsetLaw U)
      ((∫ a, augmentedLocalEdgeValue G U (fun g => nativePrimalField U g P) 0 a x ^ 4 ∂μ) +
       (∫ a, augmentedLocalEdgeValue G U (fun g => nativePrimalField U g P) 1 a x ^ 4 ∂μ)) +
      ((∫ a, augmentedLocalEdgeValue G U (fun g => nativeResidualField U g P) 0 a x ^ 4 ∂μ) +
       (∫ a, augmentedLocalEdgeValue G U (fun g => nativeResidualField U g P) 1 a x ^ 4 ∂μ)) ≤
        C * (U.m : ℝ) ^ 2 * s ^ 8 := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_nativeExtendedPrimalResidual_fourth_bound_s4 D E hradius hcross S L hL
  refine ⟨C, hC, ?_⟩
  intro N U P s x hU hs hN hp hq
  dsimp only
  have h := hbound N U P s x hs hN hp hq
  dsimp only at h
  have hs4 : s ^ 4 ≤ s ^ 8 := pow_le_pow_right₀ hs (by decide)
  have harea : area U = (U.m : ℝ) ^ 2 := by
    unfold area
    rw [hU]
    ring
  calc
    _ ≤ C * area U * s ^ 4 := h
    _ ≤ C * area U * s ^ 8 :=
      mul_le_mul_of_nonneg_left hs4 (mul_nonneg hC.le (area_pos U).le)
    _ = _ := by rw [harea]


/-- The exact fourth-moment input for truncating either component of the
stationary residual current. The discarded terms in the proof are only the
nonnegative primal moments and the other residual direction. -/
theorem exists_nativeQmomExtendedResidual_component_fourth_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ)
      (x : Lattice) (i : Axis),
      U.m = U.n → 1 ≤ s → (N + 1 : ℝ) ≤ L * s ^ 2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2 * s →
      let G := cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
      let μ := (law D).prod (offsetLaw U)
      (∫ a, augmentedLocalEdgeValue G U (fun g => nativeResidualField U g P) i a x ^ 4 ∂μ) ≤
        C * (U.m : ℝ) ^ 2 * s ^ 8 := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_nativeQmomExtendedPrimalResidual_fourth_bound D E hradius hcross S L hL
  refine ⟨C, hC, ?_⟩
  intro N U P s x i hU hs hN hp hq
  dsimp only
  have h := hbound N U P s x hU hs hN hp hq
  dsimp only at h
  fin_cases i
  · have hP0 : 0 ≤ ∫ a, augmentedLocalEdgeValue
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) U
        (fun g => nativePrimalField U g P) 0 a x ^ 4
        ∂(law D).prod (offsetLaw U) := integral_nonneg (fun _ => by positivity)
    have hP1 : 0 ≤ ∫ a, augmentedLocalEdgeValue
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) U
        (fun g => nativePrimalField U g P) 1 a x ^ 4
        ∂(law D).prod (offsetLaw U) := integral_nonneg (fun _ => by positivity)
    have hR1 : 0 ≤ ∫ a, augmentedLocalEdgeValue
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) U
        (fun g => nativeResidualField U g P) 1 a x ^ 4
        ∂(law D).prod (offsetLaw U) := integral_nonneg (fun _ => by positivity)
    change (∫ a, augmentedLocalEdgeValue
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) U
      (fun g => nativeResidualField U g P) 0 a x ^ 4
      ∂(law D).prod (offsetLaw U)) ≤ _
    linarith
  · have hP0 : 0 ≤ ∫ a, augmentedLocalEdgeValue
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) U
        (fun g => nativePrimalField U g P) 0 a x ^ 4
        ∂(law D).prod (offsetLaw U) := integral_nonneg (fun _ => by positivity)
    have hP1 : 0 ≤ ∫ a, augmentedLocalEdgeValue
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) U
        (fun g => nativePrimalField U g P) 1 a x ^ 4
        ∂(law D).prod (offsetLaw U) := integral_nonneg (fun _ => by positivity)
    have hR0 : 0 ≤ ∫ a, augmentedLocalEdgeValue
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) U
        (fun g => nativeResidualField U g P) 0 a x ^ 4
        ∂(law D).prod (offsetLaw U) := integral_nonneg (fun _ => by positivity)
    change (∫ a, augmentedLocalEdgeValue
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) U
      (fun g => nativeResidualField U g P) 1 a x ^ 4
      ∂(law D).prod (offsetLaw U)) ≤ _
    linarith

end

end SquareIce.InfiniteVolume.NativeO3QmomFourth
