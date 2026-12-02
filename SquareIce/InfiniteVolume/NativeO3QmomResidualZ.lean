import SquareIce.InfiniteVolume.NativeO3QmomFourth

/-!
# Fourth and large-part moments of the actual residual current

The coefficient-one physical residual `augmentedResidualZValue` is identified
with the weighted native extension of `localDifference`.  Its fourth moments
are then controlled by the corrected coherent `NativeO3QmomFourth` estimate.
The large-part estimate is a fixed-component Chebyshev consequence, not a
claim that componentwise truncation converges or that `qcur` has been proved.
-/

open scoped BigOperators ENNReal NNReal InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.NativeO3QmomResidualZ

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

/-- Corrected coherent `qmom` scaling for the actual residual current itself.
The factor eight is the exact convexity loss for `F - R`; no independence or
mixed-moment assumption is used. -/
theorem exists_nativeQmomResidualZ_fourth_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ) (x : Lattice),
      U.m = U.n → 1 ≤ s → (N + 1 : ℝ) ≤ L * s ^ 2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2 * s →
      let G := cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
      let μ := (law D).prod (offsetLaw U)
      (∫ a, augmentedResidualZValue G U 1 one_pos P 0 a x ^ 4 ∂μ) +
        (∫ a, augmentedResidualZValue G U 1 one_pos P 1 a x ^ 4 ∂μ) ≤
          C * (U.m : ℝ) ^ 2 * s ^ 8 := by
  obtain ⟨C, hC, hbound⟩ := exists_nativeQmomCellFourth_bound
    D E hradius hcross S L hL
  refine ⟨8 * C, by positivity, ?_⟩
  intro N U P s x hU hs hN hp hq
  dsimp only
  let G := cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
  let μ := (law D).prod (offsetLaw U)
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D (actualOddFiniteField D E hradius) N
  have hcell := integral_augmentedResidualZ_one_fourth_sum_le_cell
    D G hrange U P x
  have h := hbound N U P s hU hs hN hp hq
  change (∫ a, fourthEnergy U (nativePrimalField U
      (augmentedCellFaceData G U a 0) P) +
    fourthEnergy U (nativeResidualField U (augmentedCellFaceData G U a 0) P)
    ∂μ) ≤ C * (U.m : ℝ) ^ 2 * s ^ 8 at h
  calc
    _ ≤ 8 * ∫ a, (fourthEnergy U (nativePrimalField U
        (augmentedCellFaceData G U a 0) P) +
      fourthEnergy U (nativeResidualField U (augmentedCellFaceData G U a 0) P))
      ∂μ := hcell
    _ ≤ 8 * (C * (U.m : ℝ) ^ 2 * s ^ 8) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = (8 * C) * (U.m : ℝ) ^ 2 * s ^ 8 := by ring

/-- The same fourth-moment cap for either actual positive current component. -/
theorem exists_nativeQmomResidualZ_component_fourth_bound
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
      (∫ a, augmentedResidualZValue G U 1 one_pos P i a x ^ 4 ∂μ) ≤
        C * (U.m : ℝ) ^ 2 * s ^ 8 := by
  obtain ⟨C, hC, hbound⟩ := exists_nativeQmomResidualZ_fourth_bound
    D E hradius hcross S L hL
  refine ⟨C, hC, ?_⟩
  intro N U P s x i hU hs hN hp hq
  dsimp only
  let G := cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
  let μ := (law D).prod (offsetLaw U)
  have h := hbound N U P s x hU hs hN hp hq
  dsimp only at h
  fin_cases i
  · have hnon : 0 ≤ ∫ a, augmentedResidualZValue G U 1 one_pos P 1 a x ^ 4 ∂μ :=
      integral_nonneg (fun _ => by positivity)
    change (∫ a, augmentedResidualZValue G U 1 one_pos P 0 a x ^ 4 ∂μ) ≤ _
    linarith
  · have hnon : 0 ≤ ∫ a, augmentedResidualZValue G U 1 one_pos P 0 a x ^ 4 ∂μ :=
      integral_nonneg (fun _ => by positivity)
    change (∫ a, augmentedResidualZValue G U 1 one_pos P 1 a x ^ 4 ∂μ) ≤ _
    linarith

/-- Symmetric clipping at the literal threshold `a`. -/
def residualZClip (a z : ℝ) : ℝ := max (-a) (min z a)

/-- The actual error removed by symmetric clipping. -/
def residualZClipError (a z : ℝ) : ℝ := z - residualZClip a z

theorem abs_residualZClipError_le {a z : ℝ} (ha : 0 ≤ a) :
    |residualZClipError a z| ≤ |z| := by
  by_cases hz : a < z
  · have hmin : min z a = a := min_eq_right hz.le
    have hmax : max (-a) a = a := max_eq_right (by linarith)
    simp only [residualZClipError, residualZClip, hmin, hmax]
    rw [abs_of_nonneg (by linarith : 0 ≤ z - a), abs_of_pos (ha.trans_lt hz)]
    linarith
  · by_cases hz' : z < -a
    · have hmin : min z a = z := min_eq_left (by linarith)
      have hmax : max (-a) z = -a := max_eq_left hz'.le
      simp only [residualZClipError, residualZClip, hmin, hmax]
      rw [abs_of_neg (by linarith : z - -a < 0), abs_of_neg (by linarith : z < 0)]
      linarith
    · have hmin : min z a = z := min_eq_left (by linarith)
      have hmax : max (-a) z = z := max_eq_right (by linarith)
      simp [residualZClipError, residualZClip, hmin, hmax]

theorem residualZClipError_eq_zero_of_abs_le {a z : ℝ} (h : |z| ≤ a) :
    residualZClipError a z = 0 := by
  obtain ⟨hzlo, hzhi⟩ := abs_le.mp h
  simp [residualZClipError, residualZClip, min_eq_left hzhi, max_eq_right hzlo]

/-- The exact pointwise fourth-moment comparison for symmetric clipping.
On the retained region the error vanishes; outside it, its absolute value is
at most that of the original current. -/
theorem residualZClipError_sq_le {a z : ℝ} (ha : 0 < a) :
    residualZClipError a z ^ 2 ≤ (a ^ 2)⁻¹ * z ^ 4 := by
  by_cases hz : a < |z|
  · have heabs := abs_residualZClipError_le (z := z) ha.le
    have he : residualZClipError a z ^ 2 ≤ z ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg (residualZClipError a z))
        (abs_nonneg z)).mpr heabs
      simpa only [sq_abs] using h
    have hz2 : a ^ 2 ≤ z ^ 2 := by
      have h := (sq_le_sq₀ ha.le (abs_nonneg z)).mpr hz.le
      simpa only [sq_abs] using h
    have hprod := mul_le_mul he hz2 (sq_nonneg a) (sq_nonneg z)
    rw [mul_comm ((a ^ 2)⁻¹) (z ^ 4), ← div_eq_mul_inv,
      le_div_iff₀ (sq_pos_of_pos ha)]
    calc
      residualZClipError a z ^ 2 * a ^ 2 ≤ z ^ 2 * z ^ 2 := hprod
      _ = z ^ 4 := by ring
  · rw [residualZClipError_eq_zero_of_abs_le (le_of_not_gt hz)]
    have hnon : 0 ≤ (a ^ 2)⁻¹ * z ^ 4 := by positivity
    simpa using hnon

/-- The literal residual fourth power is integrable by finite-range
observability, independently of any moment upper bound. -/
theorem integrable_augmentedResidualZ_one_fourth
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (P : Datum2) (i : Axis) (x : Lattice) :
    Integrable (fun b => augmentedResidualZValue G U 1 one_pos P i b x ^ 4)
      ((law D).prod (offsetLaw U)) := by
  let M := augmentedResidualZFiniteMapOfFiniteRange G hrange U 1 one_pos P i x
  have hiM : Integrable (fun b => (M.toFun b) ^ 4) ((law D).prod (offsetLaw U)) :=
    M.integrable_comp (fun z : ℝ => z ^ 4)
  apply hiM.congr
  exact ae_of_all _ (fun b => by
    dsimp only [M]
    rw [augmentedResidualZFiniteMapOfFiniteRange_apply])

/-- The square of the actual clipping error is likewise integrable. -/
theorem integrable_residualZClipError_sq
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (P : Datum2) (i : Axis) (x : Lattice) (a : ℝ) :
    Integrable (fun b =>
      residualZClipError a (augmentedResidualZValue G U 1 one_pos P i b x) ^ 2)
      ((law D).prod (offsetLaw U)) := by
  let M := augmentedResidualZFiniteMapOfFiniteRange G hrange U 1 one_pos P i x
  have hiM : Integrable (fun b => residualZClipError a (M.toFun b) ^ 2)
      ((law D).prod (offsetLaw U)) :=
    M.integrable_comp (fun z : ℝ => residualZClipError a z ^ 2)
  apply hiM.congr
  exact ae_of_all _ (fun b => by
    dsimp only [M]
    rw [augmentedResidualZFiniteMapOfFiniteRange_apply])

/-- Finite-range integrability is supplied by the existing representative of
exactly the same physical residual current. -/
theorem integral_residualZClipError_sq_le_fourth
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (P : Datum2) (i : Axis) (x : Lattice) {a : ℝ} (ha : 0 < a) :
    (∫ b, residualZClipError a (augmentedResidualZValue G U 1 one_pos P i b x) ^ 2
        ∂(law D).prod (offsetLaw U)) ≤
      (a ^ 2)⁻¹ * ∫ b, augmentedResidualZValue G U 1 one_pos P i b x ^ 4
        ∂(law D).prod (offsetLaw U) := by
  let μ := (law D).prod (offsetLaw U)
  have hiZ := integrable_augmentedResidualZ_one_fourth D G hrange U P i x
  have hiError := integrable_residualZClipError_sq D G hrange U P i x a
  have hiMajor : Integrable (fun b => (a ^ 2)⁻¹ *
      augmentedResidualZValue G U 1 one_pos P i b x ^ 4) μ := hiZ.const_mul _
  calc
    _ ≤ ∫ b, (a ^ 2)⁻¹ * augmentedResidualZValue G U 1 one_pos P i b x ^ 4 ∂μ := by
      exact integral_mono hiError hiMajor (fun b => residualZClipError_sq_le ha)
    _ = _ := by rw [integral_const_mul]

/-- Fixed-component clipping-error bound with the native `qmom` square-cell
scaling.  It proves no convergence in the threshold and no `qcur` assembly. -/
theorem exists_nativeQmomResidualZ_clipError_sq_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ)
      (x : Lattice) (i : Axis) (a : ℝ),
      U.m = U.n → 1 ≤ s → (N + 1 : ℝ) ≤ L * s ^ 2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2 * s → 0 < a →
      let G := cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
      let μ := (law D).prod (offsetLaw U)
      (∫ b, residualZClipError a (augmentedResidualZValue G U 1 one_pos P i b x) ^ 2 ∂μ) ≤
        C * (a ^ 2)⁻¹ * (U.m : ℝ) ^ 2 * s ^ 8 := by
  obtain ⟨C, hC, hbound⟩ := exists_nativeQmomResidualZ_component_fourth_bound
    D E hradius hcross S L hL
  refine ⟨C, hC, ?_⟩
  intro N U P s x i a hU hs hN hp hq ha
  dsimp only
  let G := cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
  let μ := (law D).prod (offsetLaw U)
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D (actualOddFiniteField D E hradius) N
  have htail := integral_residualZClipError_sq_le_fourth D G hrange U P i x ha
  have h := hbound N U P s x i hU hs hN hp hq
  dsimp only at h
  calc
    _ ≤ (a ^ 2)⁻¹ * ∫ b, augmentedResidualZValue G U 1 one_pos P i b x ^ 4 ∂μ := htail
    _ ≤ (a ^ 2)⁻¹ * (C * (U.m : ℝ) ^ 2 * s ^ 8) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (sq_nonneg a))
    _ = C * (a ^ 2)⁻¹ * (U.m : ℝ) ^ 2 * s ^ 8 := by ring

end

end SquareIce.InfiniteVolume.NativeO3QmomResidualZ
