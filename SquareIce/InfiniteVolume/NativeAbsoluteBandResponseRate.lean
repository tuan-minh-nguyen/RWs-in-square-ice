/-
Cross-scale budgets and response rates for the native absolute band statistic.

The old cumulative face energy is expanded into every one-copy normalized
level. This keeps all unequal-scale correlations on the original augmented
law and independent offset law. No independence, unweighted smallness or
small-mass conclusion is assumed.
-/
import SquareIce.InfiniteVolume.NativeAbsoluteBandStatisticalRate

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate.ResponseRate

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.SuccessorResponse
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.FullMassiveAssembly
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance responseRateOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

local instance responseRateJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- The one-copy normalized band at an arbitrary level, on the original
phase-augmented environment and independent offset carrier. -/
abbrev nativeLevelBandCellData (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (U : Rect) : PhaseAugmented.Ω × GridOffset U → Rect.Face U → ℝ :=
  fun a => normalizedPhaseCellFaceData (AEActualBandData.dyadicBand D hfinite n)
    a.1.2 U a.2 0 a.1.1

/-- The same arbitrary level as a bounded augmented field. -/
noncomputable def nativeLevelBandAugmentedField (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) : AugmentedBoundedCovariantFaceField :=
  toAugmentedBoundedCovariantFaceField (dyadicNormalizedPhaseField D hfinite n)

/-- Cell restriction of the arbitrary-level bounded field is the literal
one-copy normalized band, with no raw/normalized multiplicity change. -/
theorem nativeLevelBandCellData_eq_augmentedCellFaceData (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (U : Rect) :
    nativeLevelBandCellData D hfinite n U = fun a =>
      augmentedCellFaceData (nativeLevelBandAugmentedField D hfinite n) U a 0 := by
  rfl

/-- The next-band notation is exactly the arbitrary-level notation at `N+1`. -/
theorem nativeLevelBandCellData_succ (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) :
    nativeLevelBandCellData D hfinite (N + 1) U =
      nativeNextBandCellData D hfinite N U := by
  rfl

/-- Exact expansion of the old cumulative datum into all its `N+1` native
one-copy bands, separately at every augmented sample and cell face. -/
theorem nativeOldCellData_apply_eq_sum_levelBands (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (a : PhaseAugmented.Ω × GridOffset U)
    (f : Rect.Face U) :
    nativeOldCellData D hfinite N U a f =
      ∑ n ∈ Finset.range (N + 1), nativeLevelBandCellData D hfinite n U a f := by
  rfl

/-- Finite Cauchy--Schwarz for the old cumulative absolute face energy. The
right side retains every level instead of replacing the old field by a norm. -/
theorem bandFaceSquareSum_nativeOld_le_sum_levelBands (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (a : PhaseAugmented.Ω × GridOffset U) :
    bandFaceSquareSum (nativeOldCellData D hfinite N U a) ≤
      (N + 1 : ℝ) * ∑ n ∈ Finset.range (N + 1),
        bandFaceSquareSum (nativeLevelBandCellData D hfinite n U a) := by
  unfold bandFaceSquareSum
  calc
    (∑ f, |nativeOldCellData D hfinite N U a f| ^ 2) ≤
        ∑ f, ∑ n ∈ Finset.range (N + 1),
          (N + 1 : ℝ) * |nativeLevelBandCellData D hfinite n U a f| ^ 2 := by
      apply Finset.sum_le_sum
      intro f _hf
      rw [nativeOldCellData_apply_eq_sum_levelBands]
      calc
        |∑ n ∈ Finset.range (N + 1), nativeLevelBandCellData D hfinite n U a f| ^ 2 =
            (∑ n ∈ Finset.range (N + 1),
              nativeLevelBandCellData D hfinite n U a f) ^ 2 := sq_abs _
        _ ≤ (Finset.range (N + 1)).card *
            ∑ n ∈ Finset.range (N + 1),
              (nativeLevelBandCellData D hfinite n U a f) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
        _ = ∑ n ∈ Finset.range (N + 1),
            (N + 1 : ℝ) * |nativeLevelBandCellData D hfinite n U a f| ^ 2 := by
          simp only [Finset.card_range, Nat.cast_add, Nat.cast_one,
            Finset.mul_sum, sq_abs]
    _ = (N + 1 : ℝ) * ∑ n ∈ Finset.range (N + 1),
        ∑ f, |nativeLevelBandCellData D hfinite n U a f| ^ 2 := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

/-- Uniform fourth moments control the squared absolute face energy at every
individual level, not merely at a successor level. -/
theorem integral_nativeLevelBandFaceSqSq_le_of_uniform (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (U : Rect) (Cp : ℝ)
    (hbound : ∀ (n : ℕ) (x : Lattice),
      (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 4 ∂D.π) ≤ Cp) :
    (∫ a, bandFaceSquareSum (nativeLevelBandCellData D hfinite n U a) ^ 2
      ∂(law D).prod (offsetLaw U)) ≤ (U.m * U.n : ℝ) ^ 2 * Cp := by
  apply integral_augmented_bandFaceSquareSum_sq_le_of_env_sections
    D U (nativeLevelBandAugmentedField D hfinite n) Cp
  intro σ θ f
  change (∫ ω, (normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n)
    σ (cellAnchor U θ 0 + ((f.1.val : ℤ), (f.2.val : ℤ))) ω) ^ 4 ∂D.π) ≤ Cp
  rw [integral_originalNormalizedPhaseValue_four]
  exact hbound n _

/-- Product integrability of any two absolute level energies on the same
actual carrier. Their joint law is not factored. -/
theorem integrable_nativeLevelBandFaceEnergy_mul_next (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n N : ℕ) (U : Rect) :
    Integrable (fun a =>
      bandFaceSquareSum (nativeLevelBandCellData D hfinite n U a) *
        bandFaceSquareSum (nativeNextBandCellData D hfinite N U a))
      ((law D).prod (offsetLaw U)) := by
  rw [nativeLevelBandCellData_eq_augmentedCellFaceData,
    nativeNextBandCellData_eq_augmentedCellFaceData]
  exact integrable_bandFaceSquareSum_mul_comp
    (nativeLevelBandAugmentedField D hfinite n)
    (nativeNextBandAugmentedField D hfinite N) U id measurable_id

/-- **Unequal-scale mixed budget.** The old/new joint absolute face moment is
bounded by the displayed sum of every level/next joint moment. No pairwise
cancellation, independence or equal-scale identification is used. -/
theorem integral_nativeOldNext_faceEnergy_le_levelMixedBudget (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) :
    (∫ a, bandFaceSquareSum (nativeOldCellData D hfinite N U a) *
        bandFaceSquareSum (nativeNextBandCellData D hfinite N U a)
      ∂(law D).prod (offsetLaw U)) ≤
    (N + 1 : ℝ) * ∑ n ∈ Finset.range (N + 1),
      (∫ a, bandFaceSquareSum (nativeLevelBandCellData D hfinite n U a) *
        bandFaceSquareSum (nativeNextBandCellData D hfinite N U a)
        ∂(law D).prod (offsetLaw U)) := by
  let μ := (law D).prod (offsetLaw U)
  let Sold : Ω × GridOffset U → ℝ := fun a =>
    bandFaceSquareSum (nativeOldCellData D hfinite N U a)
  let Snew : Ω × GridOffset U → ℝ := fun a =>
    bandFaceSquareSum (nativeNextBandCellData D hfinite N U a)
  let Sn : ℕ → Ω × GridOffset U → ℝ := fun n a =>
    bandFaceSquareSum (nativeLevelBandCellData D hfinite n U a)
  have hleft : Integrable (fun a => Sold a * Snew a) μ := by
    dsimp only [Sold, Snew]
    rw [show nativeOldCellData D hfinite N U = fun a =>
      augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0 from rfl,
      nativeNextBandCellData_eq_augmentedCellFaceData]
    exact integrable_bandFaceSquareSum_mul_comp
      (cumulativeAugmentedFaceField D hfinite N)
      (nativeNextBandAugmentedField D hfinite N) U id measurable_id
  have hright : Integrable (fun a => (N + 1 : ℝ) *
      ∑ n ∈ Finset.range (N + 1), Sn n a * Snew a) μ := by
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro n _hn
    exact integrable_nativeLevelBandFaceEnergy_mul_next D hfinite n N U
  calc
    (∫ a, Sold a * Snew a ∂μ) ≤
        ∫ a, (N + 1 : ℝ) * ∑ n ∈ Finset.range (N + 1), Sn n a * Snew a ∂μ := by
      apply integral_mono hleft hright
      intro a
      have hOld := bandFaceSquareSum_nativeOld_le_sum_levelBands D hfinite N U a
      have hnew : 0 ≤ Snew a := bandFaceSquareSum_nonneg _
      calc
        Sold a * Snew a ≤ ((N + 1 : ℝ) *
            ∑ n ∈ Finset.range (N + 1), Sn n a) * Snew a :=
          mul_le_mul_of_nonneg_right hOld hnew
        _ = (N + 1 : ℝ) * ∑ n ∈ Finset.range (N + 1), Sn n a * Snew a := by
          rw [mul_assoc, Finset.sum_mul]
    _ = (N + 1 : ℝ) * ∑ n ∈ Finset.range (N + 1), ∫ a, Sn n a * Snew a ∂μ := by
      rw [integral_const_mul]
      congr 1
      apply integral_finsetSum
      intro n _hn
      exact integrable_nativeLevelBandFaceEnergy_mul_next D hfinite n N U

end

end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate.ResponseRate

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate.ResponseRate

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance responseRateOffsetProbability' (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

local instance responseRateJointProbability' (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- Before the aggregate Cauchy--Schwarz step, the full old-minimizer datum
conversion gives this exact joint-face-energy comparison. -/
theorem cumulativeAbsoluteBandSecondMoment_le_jointFaceEnergy
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q ≤
      (‖WithLp.fst Q‖ ^ 2 + 2 * (ν⁻¹) ^ 2 * ‖WithLp.snd Q‖ ^ 2) *
          (∫ a, bandFaceSquareSum (nativeNextBandCellData D hfinite N U a)
            ∂(law D).prod (offsetLaw U)) +
        8 * (ν⁻¹) ^ 2 * ‖WithLp.fst Q‖ ^ 2 *
          (∫ a, bandFaceSquareSum (nativeOldCellData D hfinite N U a) *
            bandFaceSquareSum (nativeNextBandCellData D hfinite N U a)
            ∂(law D).prod (offsetLaw U)) := by
  let G0 := cumulativeAugmentedFaceField D hfinite N
  let Gb := nativeNextBandAugmentedField D hfinite N
  let μ := (law D).prod (offsetLaw U)
  let Sold : Ω × GridOffset U → ℝ := fun a =>
    bandFaceSquareSum (augmentedCellFaceData G0 U a 0)
  let Snew : Ω × GridOffset U → ℝ := fun a =>
    bandFaceSquareSum (augmentedCellFaceData Gb U a 0)
  let c0 := ‖WithLp.fst Q‖ ^ 2 + 2 * (ν⁻¹) ^ 2 * ‖WithLp.snd Q‖ ^ 2
  let c1 := 8 * (ν⁻¹) ^ 2 * ‖WithLp.fst Q‖ ^ 2
  have hA := integrable_native_absoluteBandMoment D hfinite N U ν hν Q
  have hC := integrable_native_datumFaceMoment D hfinite N U ν Q
  have hSnew : Integrable Snew μ := by
    have h := integrable_bandFaceSquareSum_pow_comp (α := Ω × GridOffset U) (μ := μ)
      Gb U id measurable_id 1
    simpa only [Snew, Gb, pow_one, id_eq] using h
  have hProd : Integrable (fun a => Sold a * Snew a) μ := by
    exact integrable_bandFaceSquareSum_mul_comp (α := Ω × GridOffset U) (μ := μ)
      G0 Gb U id measurable_id
  change cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q ≤
    c0 * (∫ a, Snew a ∂μ) + c1 * (∫ a, Sold a * Snew a ∂μ)
  calc
    cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q ≤
        ∫ a, oldMinimizerDatumFaceBound U ν
          (nativeOldCellData D hfinite N U a) Q *
            bandFaceSquareSum (nativeNextBandCellData D hfinite N U a) ∂μ :=
      cumulativeAbsoluteBandSecondMoment_le_datumFaceMoment D hfinite N U ν hν Q hA hC
    _ = c0 * (∫ a, Snew a ∂μ) + c1 * (∫ a, Sold a * Snew a ∂μ) := by
      rw [show (fun a => oldMinimizerDatumFaceBound U ν
          (nativeOldCellData D hfinite N U a) Q *
            bandFaceSquareSum (nativeNextBandCellData D hfinite N U a)) =
          (fun a => c0 * Snew a + c1 * (Sold a * Snew a)) by
        funext a
        dsimp only [Sold, Snew, G0, Gb, c0, c1]
        rw [nativeNextBandCellData_eq_augmentedCellFaceData D hfinite N U]
        unfold oldMinimizerDatumFaceBound
        ring]
      rw [integral_add (hSnew.const_mul c0) (hProd.const_mul c1),
        integral_const_mul, integral_const_mul]

/-- The complete old-minimizer absolute statistic is controlled by the new
first moment and every unequal-scale level/new joint moment. -/
theorem cumulativeAbsoluteBandSecondMoment_le_levelMixedBudget
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q ≤
      (‖WithLp.fst Q‖ ^ 2 + 2 * (ν⁻¹) ^ 2 * ‖WithLp.snd Q‖ ^ 2) *
          (∫ a, bandFaceSquareSum (nativeNextBandCellData D hfinite N U a)
            ∂(law D).prod (offsetLaw U)) +
        8 * (ν⁻¹) ^ 2 * ‖WithLp.fst Q‖ ^ 2 * ((N + 1 : ℝ) *
          ∑ n ∈ Finset.range (N + 1),
            (∫ a, bandFaceSquareSum (nativeLevelBandCellData D hfinite n U a) *
              bandFaceSquareSum (nativeNextBandCellData D hfinite N U a)
              ∂(law D).prod (offsetLaw U))) := by
  have hbase := cumulativeAbsoluteBandSecondMoment_le_jointFaceEnergy
    D hfinite N U ν hν Q
  have hmix := integral_nativeOldNext_faceEnergy_le_levelMixedBudget D hfinite N U
  apply hbase.trans
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left hmix (by positivity)

/-- Quantitative obstruction to removing the quadratic cutoff factor: it
suffices to control the literal level-mixed sum and the new first moment.
Nothing here asserts that either statistical bound is available. -/
theorem cumulativeAbsoluteBandSecondMoment_le_of_levelMixedBudget
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2) (Knew Kmix : ℝ)
    (hnew : (∫ a, bandFaceSquareSum (nativeNextBandCellData D hfinite N U a)
      ∂(law D).prod (offsetLaw U)) ≤ Knew)
    (hmix : (N + 1 : ℝ) * ∑ n ∈ Finset.range (N + 1),
      (∫ a, bandFaceSquareSum (nativeLevelBandCellData D hfinite n U a) *
        bandFaceSquareSum (nativeNextBandCellData D hfinite N U a)
        ∂(law D).prod (offsetLaw U)) ≤ Kmix) :
    cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q ≤
      (‖WithLp.fst Q‖ ^ 2 + 2 * (ν⁻¹) ^ 2 * ‖WithLp.snd Q‖ ^ 2) * Knew +
        8 * (ν⁻¹) ^ 2 * ‖WithLp.fst Q‖ ^ 2 * Kmix := by
  exact (cumulativeAbsoluteBandSecondMoment_le_levelMixedBudget
    D hfinite N U ν hν Q).trans (add_le_add
      (mul_le_mul_of_nonneg_left hnew (by positivity))
      (mul_le_mul_of_nonneg_left hmix (by positivity)))

/-- Young's inequality bounds each unequal-scale joint moment by the common
level fourth-moment budget. This is the step that still leaves quadratic
cumulative growth; no cancellation is invented. -/
theorem integral_nativeLevelNext_faceEnergy_le_of_uniform
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n N : ℕ) (U : Rect) (Cp : ℝ)
    (hbound : ∀ (n : ℕ) (x : Lattice),
      (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 4 ∂D.π) ≤ Cp) :
    (∫ a, bandFaceSquareSum (nativeLevelBandCellData D hfinite n U a) *
      bandFaceSquareSum (nativeNextBandCellData D hfinite N U a)
      ∂(law D).prod (offsetLaw U)) ≤ (U.m * U.n : ℝ) ^ 2 * Cp := by
  let μ := (law D).prod (offsetLaw U)
  let Sn : Ω × GridOffset U → ℝ := fun a =>
    bandFaceSquareSum (nativeLevelBandCellData D hfinite n U a)
  let Snew : Ω × GridOffset U → ℝ := fun a =>
    bandFaceSquareSum (nativeNextBandCellData D hfinite N U a)
  have hprod : Integrable (fun a => Sn a * Snew a) μ :=
    integrable_nativeLevelBandFaceEnergy_mul_next D hfinite n N U
  have hSnSq : Integrable (fun a => Sn a ^ 2) μ := by
    dsimp only [Sn]
    rw [nativeLevelBandCellData_eq_augmentedCellFaceData]
    exact integrable_bandFaceSquareSum_pow_comp
      (nativeLevelBandAugmentedField D hfinite n) U id measurable_id 2
  have hNewSq : Integrable (fun a => Snew a ^ 2) μ := by
    dsimp only [Snew]
    rw [nativeNextBandCellData_eq_augmentedCellFaceData]
    exact integrable_bandFaceSquareSum_pow_comp
      (nativeNextBandAugmentedField D hfinite N) U id measurable_id 2
  have hSn := integral_nativeLevelBandFaceSqSq_le_of_uniform D hfinite n U Cp hbound
  have hNew := integral_nativeNextBandFaceSqSq_le_of_uniform D hfinite N U Cp hbound
  calc
    (∫ a, Sn a * Snew a ∂μ) ≤ ∫ a, (Sn a ^ 2 + Snew a ^ 2) / 2 ∂μ := by
      apply integral_mono hprod ((hSnSq.add hNewSq).div_const 2)
      intro a
      change Sn a * Snew a ≤ (Sn a ^ 2 + Snew a ^ 2) / 2
      nlinarith [sq_nonneg (Sn a - Snew a)]
    _ = ((∫ a, Sn a ^ 2 ∂μ) + (∫ a, Snew a ^ 2 ∂μ)) / 2 := by
      rw [integral_div, integral_add hSnSq hNewSq]
    _ ≤ (U.m * U.n : ℝ) ^ 2 * Cp := by
      change (∫ a, bandFaceSquareSum (nativeLevelBandCellData D hfinite n U a) ^ 2 ∂μ) ≤
        (U.m * U.n : ℝ) ^ 2 * Cp at hSn
      change (∫ a, bandFaceSquareSum (nativeNextBandCellData D hfinite N U a) ^ 2 ∂μ) ≤
        (U.m * U.n : ℝ) ^ 2 * Cp at hNew
      linarith

end

end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate.ResponseRate


namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate.ResponseRate

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.MassiveResponse
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.FullMassiveAssembly
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance responseRateOffsetProbability'' (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

local instance responseRateJointProbability'' (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- The inverse-fourth-power cutoff weight, with the unmodified dyadic
logarithm used by the native statistical rate. -/
noncomputable def logFourthCutoffWeight (N : ℕ) : ℝ :=
  ((1 + Real.logb 2 ((2 : ℝ) ^ N)) ^ 4)⁻¹

@[simp] theorem logFourthCutoffWeight_nonneg (N : ℕ) :
    0 ≤ logFourthCutoffWeight N := by
  unfold logFourthCutoffWeight
  positivity

/-- A nonnegative response dominated by a fixed multiple of the absolute-band
statistic inherits its weighted summability. -/
theorem summable_logFourthWeighted_of_nonneg_le (f g : ℕ → ℝ) (C : ℝ)
    (hf : Summable (fun N => logFourthCutoffWeight N * f N))
    (hg : ∀ N, 0 ≤ g N) (hgf : ∀ N, g N ≤ C * f N) :
    Summable (fun N => logFourthCutoffWeight N * g N) := by
  apply Summable.of_nonneg_of_le
    (fun N => mul_nonneg (logFourthCutoffWeight_nonneg N) (hg N)) _
    (hf.mul_left C)
  intro N
  calc
    logFourthCutoffWeight N * g N ≤ logFourthCutoffWeight N * (C * f N) :=
      mul_le_mul_of_nonneg_left (hgf N) (logFourthCutoffWeight_nonneg N)
    _ = C * (logFourthCutoffWeight N * f N) := by ring

/-- Nonnegativity of the literal complete band-forcing integral. -/
theorem bandForcingIntegral_nonneg' {α : Type*} [MeasurableSpace α]
    (U : Rect) (g₀ gb : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    0 ≤ bandForcingIntegral U g₀ gb μ ν hν Q := by
  unfold bandForcingIntegral
  apply integral_nonneg
  intro a
  unfold localBandForcingSq
  dsimp only
  positivity

/-- Nonnegativity of the old-potential `B_F` channel. -/
theorem bandPotentialForcingIntegral_nonneg' {α : Type*} [MeasurableSpace α]
    (U : Rect) (g₀ gb : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    0 ≤ bandPotentialForcingIntegral U g₀ gb μ ν hν Q := by
  unfold bandPotentialForcingIntegral
  apply integral_nonneg
  intro a
  unfold localBandPotentialForcingSq
  positivity

/-- Nonnegativity of the literal normalized-residual difference. -/
theorem normalizedResidualDifferenceIntegral_nonneg' {α : Type*} [MeasurableSpace α]
    (U : Rect) (g₀ g₁ : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    0 ≤ normalizedResidualDifferenceIntegral U g₀ g₁ μ ν hν Q := by
  unfold normalizedResidualDifferenceIntegral
  apply integral_nonneg
  intro a
  positivity

/-- Nonnegativity of the literal local `F-R` difference. -/
theorem dualResidualDifferenceIntegral_nonneg' {α : Type*} [MeasurableSpace α]
    (U : Rect) (g₀ g₁ : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    0 ≤ dualResidualDifferenceIntegral U g₀ g₁ μ ν hν Q := by
  unfold dualResidualDifferenceIntegral
  apply integral_nonneg
  intro a
  positivity

/-- Nonnegativity of the massive-primal difference at physical mass `2λ`. -/
theorem cellMassivePrimalDifferenceIntegral_nonneg' {α : Type*} [MeasurableSpace α]
    (U : Rect) (g₀ g₁ : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) {lambda : ℝ} (hlambda : 0 ≤ lambda) :
    0 ≤ cellMassivePrimalDifferenceIntegral U g₀ g₁ μ ν hν Q lambda := by
  unfold cellMassivePrimalDifferenceIntegral
  apply add_nonneg
  · apply mul_nonneg (by positivity)
    apply integral_nonneg
    intro a
    exact SquareIce.CelisoDuality.AEChangingCellResidual.LocalMass.vertexInner_self_nonneg U _
  · apply mul_nonneg hν.le
    apply integral_nonneg
    intro a
    positivity

/-- The complete native old/new source is weighted-summable on the actual
E3/radius/crossing carrier. Its remaining source integrability premise is
quantified over every cutoff and the absolute statistic is discharged by the
native joint-moment theorem. -/
theorem summable_logFourthWeighted_cumulativeAugmentedSuccessor_bandForcing
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2)
    (hB : ∀ N : ℕ, Integrable (fun a => localBandForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U))) :
    Summable (fun N : ℕ => logFourthCutoffWeight N *
      bandForcingIntegral U
        (nativeOldCellData D (actualOddFiniteField D E hradius) N U)
        (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U)
        ((law D).prod (offsetLaw U)) ν hν Q) := by
  let hfinite := actualOddFiniteField D E hradius
  let f : ℕ → ℝ := fun N => cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q
  let g : ℕ → ℝ := fun N => bandForcingIntegral U (nativeOldCellData D hfinite N U)
    (nativeNextBandCellData D hfinite N U) ((law D).prod (offsetLaw U)) ν hν Q
  have hf : Summable (fun N => logFourthCutoffWeight N * f N) := by
    simpa only [f, hfinite, logFourthCutoffWeight] using
      (summable_logFourthWeighted_cumulativeAbsoluteBandSecondMoment
        D E hradius hcross S U ν hν Q)
  apply summable_logFourthWeighted_of_nonneg_le f g (4 * (U.m * U.n : ℝ)) hf
  · intro N
    exact bandForcingIntegral_nonneg' U _ _ _ ν hν Q
  · intro N
    exact cumulativeAugmentedSuccessor_bandForcing_le_absoluteBandSecondMoment
      D hfinite N U ν hν Q (hB N)
      (integrable_native_absoluteBandMoment D hfinite N U ν hν Q)

/-- Weighted complete-source decay, with no claim of unweighted decay. -/
theorem tendsto_logFourthWeighted_cumulativeAugmentedSuccessor_bandForcing
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2)
    (hB : ∀ N : ℕ, Integrable (fun a => localBandForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U))) :
    Tendsto (fun N : ℕ => logFourthCutoffWeight N *
      bandForcingIntegral U
        (nativeOldCellData D (actualOddFiniteField D E hradius) N U)
        (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U)
        ((law D).prod (offsetLaw U)) ν hν Q) atTop (𝓝 0) := by
  exact (summable_logFourthWeighted_cumulativeAugmentedSuccessor_bandForcing
    D E hradius hcross S U ν hν Q hB).tendsto_atTop_zero

/-- The old-potential `B_F` source is also weighted-summable; its proof still
passes through the complete source `B` rather than dropping `B_F`. -/
theorem summable_logFourthWeighted_cumulativeAugmentedSuccessor_bandPotentialForcing
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2)
    (hB : ∀ N : ℕ, Integrable (fun a => localBandForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U)))
    (hF : ∀ N : ℕ, Integrable (fun a => localBandPotentialForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U))) :
    Summable (fun N : ℕ => logFourthCutoffWeight N *
      bandPotentialForcingIntegral U
        (nativeOldCellData D (actualOddFiniteField D E hradius) N U)
        (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U)
        ((law D).prod (offsetLaw U)) ν hν Q) := by
  let hfinite := actualOddFiniteField D E hradius
  let f : ℕ → ℝ := fun N => cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q
  let g : ℕ → ℝ := fun N => bandPotentialForcingIntegral U (nativeOldCellData D hfinite N U)
    (nativeNextBandCellData D hfinite N U) ((law D).prod (offsetLaw U)) ν hν Q
  have hf : Summable (fun N => logFourthCutoffWeight N * f N) := by
    simpa only [f, hfinite, logFourthCutoffWeight] using
      (summable_logFourthWeighted_cumulativeAbsoluteBandSecondMoment
        D E hradius hcross S U ν hν Q)
  apply summable_logFourthWeighted_of_nonneg_le f g (4 * (U.m * U.n : ℝ)) hf
  · intro N
    exact bandPotentialForcingIntegral_nonneg' U _ _ _ ν hν Q
  · intro N
    have hA := integrable_native_absoluteBandMoment D hfinite N U ν hν Q
    exact (bandPotentialForcingIntegral_le_bandForcingIntegral
      U (nativeOldCellData D hfinite N U) (nativeNextBandCellData D hfinite N U)
      ((law D).prod (offsetLaw U)) ν hν Q (hB N) (hF N)).trans
      (cumulativeAugmentedSuccessor_bandForcing_le_absoluteBandSecondMoment
        D hfinite N U ν hν Q (hB N) hA)

/-- The normalized residual difference, retaining both `B` and `B_F`, has the
same inverse-fourth-log weighted summability. -/
theorem summable_logFourthWeighted_cumulativeAugmentedSuccessor_normalizedResidual
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2)
    (hR : ∀ N : ℕ, Integrable (fun a => ‖localResidual U ν hν
      (nativeNewCellData D (actualOddFiniteField D E hradius) N U a) Q -
      localResidual U ν hν
        (nativeOldCellData D (actualOddFiniteField D E hradius) N U a) Q‖ ^ 2)
      ((law D).prod (offsetLaw U)))
    (hB : ∀ N : ℕ, Integrable (fun a => localBandForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U)))
    (hF : ∀ N : ℕ, Integrable (fun a => localBandPotentialForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U))) :
    Summable (fun N : ℕ => logFourthCutoffWeight N *
      normalizedResidualDifferenceIntegral U
        (nativeOldCellData D (actualOddFiniteField D E hradius) N U)
        (nativeNewCellData D (actualOddFiniteField D E hradius) N U)
        ((law D).prod (offsetLaw U)) ν hν Q) := by
  let hfinite := actualOddFiniteField D E hradius
  let f : ℕ → ℝ := fun N => cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q
  let g : ℕ → ℝ := fun N => normalizedResidualDifferenceIntegral U
    (nativeOldCellData D hfinite N U) (nativeNewCellData D hfinite N U)
    ((law D).prod (offsetLaw U)) ν hν Q
  have hf : Summable (fun N => logFourthCutoffWeight N * f N) := by
    simpa only [f, hfinite, logFourthCutoffWeight] using
      (summable_logFourthWeighted_cumulativeAbsoluteBandSecondMoment
        D E hradius hcross S U ν hν Q)
  apply summable_logFourthWeighted_of_nonneg_le f g
    (16 * (U.m * U.n : ℝ) * (ν⁻¹) ^ 2) hf
  · intro N
    exact normalizedResidualDifferenceIntegral_nonneg' U _ _ _ ν hν Q
  · intro N
    exact cumulativeAugmentedSuccessor_normalizedResidualDifference_le_absoluteBandSecondMoment
      D hfinite N U ν hν Q (hR N) (hB N) (hF N)
      (integrable_native_absoluteBandMoment D hfinite N U ν hν Q)

/-- Weighted normalized-residual decay on the original augmented/offset law. -/
theorem tendsto_logFourthWeighted_cumulativeAugmentedSuccessor_normalizedResidual
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2)
    (hR : ∀ N : ℕ, Integrable (fun a => ‖localResidual U ν hν
      (nativeNewCellData D (actualOddFiniteField D E hradius) N U a) Q -
      localResidual U ν hν
        (nativeOldCellData D (actualOddFiniteField D E hradius) N U a) Q‖ ^ 2)
      ((law D).prod (offsetLaw U)))
    (hB : ∀ N : ℕ, Integrable (fun a => localBandForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U)))
    (hF : ∀ N : ℕ, Integrable (fun a => localBandPotentialForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U))) :
    Tendsto (fun N : ℕ => logFourthCutoffWeight N *
      normalizedResidualDifferenceIntegral U
        (nativeOldCellData D (actualOddFiniteField D E hradius) N U)
        (nativeNewCellData D (actualOddFiniteField D E hradius) N U)
        ((law D).prod (offsetLaw U)) ν hν Q) atTop (𝓝 0) := by
  exact (summable_logFourthWeighted_cumulativeAugmentedSuccessor_normalizedResidual
    D E hradius hcross S U ν hν Q hR hB hF).tendsto_atTop_zero

/-- The literal local `F-R` difference is weighted-summable with its exact
constant `40 * mn * ν⁻²`; this is not a glued-current or seam estimate. -/
theorem summable_logFourthWeighted_cumulativeAugmentedSuccessor_dualResidual
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2)
    (hD : ∀ N : ℕ, Integrable (fun a => ‖(localGradient U ν hν
      (nativeNewCellData D (actualOddFiniteField D E hradius) N U a) Q -
      localResidual U ν hν
        (nativeNewCellData D (actualOddFiniteField D E hradius) N U a) Q) -
      (localGradient U ν hν
        (nativeOldCellData D (actualOddFiniteField D E hradius) N U a) Q -
      localResidual U ν hν
        (nativeOldCellData D (actualOddFiniteField D E hradius) N U a) Q)‖ ^ 2)
      ((law D).prod (offsetLaw U)))
    (hB : ∀ N : ℕ, Integrable (fun a => localBandForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U)))
    (hF : ∀ N : ℕ, Integrable (fun a => localBandPotentialForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U))) :
    Summable (fun N : ℕ => logFourthCutoffWeight N *
      dualResidualDifferenceIntegral U
        (nativeOldCellData D (actualOddFiniteField D E hradius) N U)
        (nativeNewCellData D (actualOddFiniteField D E hradius) N U)
        ((law D).prod (offsetLaw U)) ν hν Q) := by
  let hfinite := actualOddFiniteField D E hradius
  let f : ℕ → ℝ := fun N => cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q
  let g : ℕ → ℝ := fun N => dualResidualDifferenceIntegral U
    (nativeOldCellData D hfinite N U) (nativeNewCellData D hfinite N U)
    ((law D).prod (offsetLaw U)) ν hν Q
  have hf : Summable (fun N => logFourthCutoffWeight N * f N) := by
    simpa only [f, hfinite, logFourthCutoffWeight] using
      (summable_logFourthWeighted_cumulativeAbsoluteBandSecondMoment
        D E hradius hcross S U ν hν Q)
  apply summable_logFourthWeighted_of_nonneg_le f g
    (40 * (U.m * U.n : ℝ) * (ν⁻¹) ^ 2) hf
  · intro N
    exact dualResidualDifferenceIntegral_nonneg' U _ _ _ ν hν Q
  · intro N
    exact cumulativeAugmentedSuccessor_dualResidualDifference_le_absoluteBandSecondMoment
      D hfinite N U ν hν Q (hD N) (hB N) (hF N)
      (integrable_native_absoluteBandMoment D hfinite N U ν hν Q)

/-- The massive-primal successor response is weighted-summable at every fixed
nonnegative `lambda`, preserving the literal physical coefficient `2λ`. -/
theorem summable_logFourthWeighted_cumulativeAugmentedSuccessor_massivePrimal
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) {lambda : ℝ} (hlambda : 0 ≤ lambda)
    (hVi : ∀ N : ℕ, Integrable (fun a => Rect.vertexInner U
      (localPotential U ν hν
        (nativeNewCellData D (actualOddFiniteField D E hradius) N U a) Q -
       localPotential U ν hν
        (nativeOldCellData D (actualOddFiniteField D E hradius) N U a) Q).1
      (localPotential U ν hν
        (nativeNewCellData D (actualOddFiniteField D E hradius) N U a) Q -
       localPotential U ν hν
        (nativeOldCellData D (actualOddFiniteField D E hradius) N U a) Q).1)
      ((law D).prod (offsetLaw U)))
    (hGi : ∀ N : ℕ, Integrable (fun a => ‖Rect.dirichletGradient U
      (localPotential U ν hν
        (nativeNewCellData D (actualOddFiniteField D E hradius) N U a) Q -
       localPotential U ν hν
        (nativeOldCellData D (actualOddFiniteField D E hradius) N U a) Q)‖ ^ 2)
      ((law D).prod (offsetLaw U)))
    (hB : ∀ N : ℕ, Integrable (fun a => localBandForcingSq U ν hν
      (nativeOldCellData D (actualOddFiniteField D E hradius) N U a)
      (nativeNextBandCellData D (actualOddFiniteField D E hradius) N U a) Q)
      ((law D).prod (offsetLaw U))) :
    Summable (fun N : ℕ => logFourthCutoffWeight N *
      cellMassivePrimalDifferenceIntegral U
        (nativeOldCellData D (actualOddFiniteField D E hradius) N U)
        (nativeNewCellData D (actualOddFiniteField D E hradius) N U)
        ((law D).prod (offsetLaw U)) ν hν Q lambda) := by
  let hfinite := actualOddFiniteField D E hradius
  let f : ℕ → ℝ := fun N => cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q
  let g : ℕ → ℝ := fun N => cellMassivePrimalDifferenceIntegral U
    (nativeOldCellData D hfinite N U) (nativeNewCellData D hfinite N U)
    ((law D).prod (offsetLaw U)) ν hν Q lambda
  have hf : Summable (fun N => logFourthCutoffWeight N * f N) := by
    simpa only [f, hfinite, logFourthCutoffWeight] using
      (summable_logFourthWeighted_cumulativeAbsoluteBandSecondMoment
        D E hradius hcross S U ν hν Q)
  apply summable_logFourthWeighted_of_nonneg_le f g
    ((2 * lambda * (U.m : ℝ) ^ 2 + ν) * (ν⁻¹) ^ 2 *
      (4 * (U.m * U.n : ℝ))) hf
  · intro N
    exact cellMassivePrimalDifferenceIntegral_nonneg' U _ _ _ ν hν Q hlambda
  · intro N
    simpa only [g, f, mul_assoc] using
      (cumulativeAugmentedSuccessor_massivePrimalDifference_le_absoluteBandSecondMoment
        D hfinite N U ν hν Q hlambda (hVi N) (hGi N) (hB N)
        (integrable_native_absoluteBandMoment D hfinite N U ν hν Q))

end

end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate.ResponseRate
