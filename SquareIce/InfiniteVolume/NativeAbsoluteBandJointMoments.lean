/-
Native joint absolute-band moments on bounded augmented fields.
-/
import SquareIce.InfiniteVolume.NativeAbsoluteBandConversionClient
import SquareIce.InfiniteVolume.NativeAugmentedBoundedCellResponse

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments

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
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance jointEdgeMeasurableSpace (U : Rect) :
    MeasurableSpace (Rect.EdgeField U) := borel _
local instance jointEdgeBorelSpace (U : Rect) : BorelSpace (Rect.EdgeField U) := ⟨rfl⟩
local instance jointPairMeasurableSpace (U : Rect) :
    MeasurableSpace (PairSpace (Rect.EdgeField U)) := borel _
local instance jointPairBorelSpace (U : Rect) :
    BorelSpace (PairSpace (Rect.EdgeField U)) := ⟨rfl⟩
local instance jointOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance jointNativeProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- Joint measurability of the absolute face energy of an arbitrary bounded
augmented field. The offset space is finite; no finite-range replacement of
the scalar field is used. -/
theorem measurable_bandFaceSquareSum_augmentedCellFaceData
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) :
    Measurable (fun a : Ω × GridOffset U =>
      bandFaceSquareSum (augmentedCellFaceData G U a 0)) := by
  classical
  unfold bandFaceSquareSum
  apply Finset.measurable_sum
  intro f _hf
  exact (((measurable_pi_apply f).comp
    (measurable_augmentedCellFaceData_joint G U 0)).abs.pow_const 2)

/-- The deterministic face-energy envelope, with the exact number `m*n` of
cell faces and the field's own uniform amplitude bound. -/
theorem bandFaceSquareSum_augmentedCellFaceData_le
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (a : Ω × GridOffset U) :
    bandFaceSquareSum (augmentedCellFaceData G U a 0) ≤
      (U.m * U.n : ℝ) * G.bound ^ 2 := by
  classical
  unfold bandFaceSquareSum
  calc
    (∑ f, |augmentedCellFaceData G U a 0 f| ^ 2) ≤
        ∑ _f : Rect.Face U, G.bound ^ 2 := by
      apply Finset.sum_le_sum
      intro f _hf
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_augmentedCellFaceData_le G U a 0 f) 2
    _ = (U.m * U.n : ℝ) * G.bound ^ 2 := by
      simp [Rect.Face, nsmul_eq_mul]

/-- Measurability of the discrete stream operator from measurable
coefficient and edge fields. Basis coefficients avoid identifying the Borel
and product/Pi measurable structures by definitional equality. -/
theorem measurable_streamOperator_apply {α : Type*} [MeasurableSpace α]
    (U : Rect) {g : α → Rect.Face U → ℝ} {F : α → Rect.EdgeField U}
    (hg : Measurable g) (hF : Measurable F) :
    Measurable (fun a => Rect.streamOperator U (g a) (F a)) := by
  let edgeEval : Rect.Edge U → Rect.EdgeField U →ₗ[ℝ] ℝ := fun e =>
    { toFun := fun H => H e
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let b := stdOrthonormalBasis ℝ (Rect.EdgeField U)
  let v : α → Rect.EdgeField U := fun a => Rect.streamOperator U (g a) (F a)
  have heq : v = fun a => ∑ i, inner ℝ (b i) (v a) • b i := by
    funext a
    exact (b.sum_repr' (v a)).symm
  have hcoeff (i) : Measurable (fun a => inner ℝ (b i) (v a)) := by
    have he (e : Rect.Edge U) : Measurable (fun a => F a e) :=
      (edgeEval e).continuous_of_finiteDimensional.measurable.comp hF
    have hf (f : Rect.Face U) : Measurable (fun a => g a f) :=
      (measurable_pi_apply f).comp hg
    simp only [v, Rect.streamOperator_inner]
    unfold Rect.streamForm Rect.faceA Rect.faceB
    fun_prop (disch := aesop)
  change Measurable v
  rw [heq]
  exact Finset.measurable_sum _ (fun i _hi => (hcoeff i).smul measurable_const)

/-- The full old-minimizer weight, including the unscaled residual, is jointly
measurable on the actual environment/phase/offset carrier. -/
theorem measurable_oldMinimizerEnergySq_augmentedCellFaceData
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) :
    Measurable (fun a : Ω × GridOffset U =>
      oldMinimizerEnergySq U ν hν (augmentedCellFaceData G U a 0) Q) := by
  let g : Ω × GridOffset U → Rect.Face U → ℝ :=
    fun a => augmentedCellFaceData G U a 0
  let X : Ω × GridOffset U → PairSpace (Rect.EdgeField U) :=
    fun a => localPrimalMinimizer U ν hν (g a) Q
  have hg : Measurable g := measurable_augmentedCellFaceData_joint G U 0
  have hX : Measurable X := measurable_augmentedLocalPrimalMinimizer G U ν hν Q
  have hF : Measurable (fun a => WithLp.fst (X a)) :=
    (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable.comp hX
  have hJ : Measurable (fun a => WithLp.snd (X a)) :=
    (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable.comp hX
  have hK : Measurable (fun a => Rect.streamOperator U (g a) (WithLp.fst (X a))) :=
    measurable_streamOperator_apply U hg hF
  change Measurable (fun a => ‖WithLp.fst (X a)‖ ^ 2 + (ν⁻¹) ^ 2 *
    ‖WithLp.snd (X a) - Rect.streamOperator U (g a) (WithLp.fst (X a))‖ ^ 2)
  exact (hF.norm.pow_const 2).add
    (measurable_const.mul ((hJ.sub hK).norm.pow_const 2))

/-- Measurability of the explicit constant-datum/face cap. -/
theorem measurable_oldMinimizerDatumFaceBound_augmentedCellFaceData
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (ν : ℝ) (Q : Datum2) :
    Measurable (fun a : Ω × GridOffset U =>
      oldMinimizerDatumFaceBound U ν (augmentedCellFaceData G U a 0) Q) := by
  have hS := measurable_bandFaceSquareSum_augmentedCellFaceData G U
  unfold oldMinimizerDatumFaceBound
  fun_prop

/-- The explicit cap is monotone in the old absolute face energy. -/
theorem oldMinimizerDatumFaceBound_le_of_faceSquare_le
    (U : Rect) (ν : ℝ) (Q : Datum2) (g : Rect.Face U → ℝ) (R : ℝ)
    (hR : bandFaceSquareSum g ≤ R) :
    oldMinimizerDatumFaceBound U ν g Q ≤
      (1 + 8 * (ν⁻¹) ^ 2 * R) * ‖WithLp.fst Q‖ ^ 2 +
        2 * (ν⁻¹) ^ 2 * ‖WithLp.snd Q‖ ^ 2 := by
  unfold oldMinimizerDatumFaceBound
  gcongr

/-- The finite deterministic constant used for both native joint moments. -/
def absoluteBandBoundedCap (U : Rect) (ν : ℝ) (oldBound newBound : ℝ)
    (Q : Datum2) : ℝ :=
  ((1 + 8 * (ν⁻¹) ^ 2 * ((U.m * U.n : ℝ) * oldBound ^ 2)) *
      ‖WithLp.fst Q‖ ^ 2 + 2 * (ν⁻¹) ^ 2 * ‖WithLp.snd Q‖ ^ 2) *
    ((U.m * U.n : ℝ) * newBound ^ 2)

/-- Pointwise joint old/new estimate. It needs no independence, conditional
sign symmetry, finite support or finite-range representative. -/
theorem datumFaceMoment_le_absoluteBandBoundedCap
    (G H : AugmentedBoundedCovariantFaceField) (U : Rect) (ν : ℝ) (Q : Datum2)
    (a : Ω × GridOffset U) :
    oldMinimizerDatumFaceBound U ν (augmentedCellFaceData G U a 0) Q *
      bandFaceSquareSum (augmentedCellFaceData H U a 0) ≤
        absoluteBandBoundedCap U ν G.bound H.bound Q := by
  let R := (U.m * U.n : ℝ) * G.bound ^ 2
  let S := (U.m * U.n : ℝ) * H.bound ^ 2
  have hCold : oldMinimizerDatumFaceBound U ν (augmentedCellFaceData G U a 0) Q ≤
      (1 + 8 * (ν⁻¹) ^ 2 * R) * ‖WithLp.fst Q‖ ^ 2 +
        2 * (ν⁻¹) ^ 2 * ‖WithLp.snd Q‖ ^ 2 :=
    oldMinimizerDatumFaceBound_le_of_faceSquare_le U ν Q _ R
      (bandFaceSquareSum_augmentedCellFaceData_le G U a)
  have hS : bandFaceSquareSum (augmentedCellFaceData H U a 0) ≤ S :=
    bandFaceSquareSum_augmentedCellFaceData_le H U a
  have hCnonneg : 0 ≤ (1 + 8 * (ν⁻¹) ^ 2 * R) * ‖WithLp.fst Q‖ ^ 2 +
      2 * (ν⁻¹) ^ 2 * ‖WithLp.snd Q‖ ^ 2 :=
    (oldMinimizerDatumFaceBound_nonneg U ν _ Q).trans hCold
  calc
    _ ≤ ((1 + 8 * (ν⁻¹) ^ 2 * R) * ‖WithLp.fst Q‖ ^ 2 +
        2 * (ν⁻¹) ^ 2 * ‖WithLp.snd Q‖ ^ 2) *
        bandFaceSquareSum (augmentedCellFaceData H U a 0) :=
      mul_le_mul_of_nonneg_right hCold (bandFaceSquareSum_nonneg _)
    _ ≤ ((1 + 8 * (ν⁻¹) ^ 2 * R) * ‖WithLp.fst Q‖ ^ 2 +
        2 * (ν⁻¹) ^ 2 * ‖WithLp.snd Q‖ ^ 2) * S :=
      mul_le_mul_of_nonneg_left hS hCnonneg
    _ = absoluteBandBoundedCap U ν G.bound H.bound Q := rfl

/-- The converted old/new joint moment is integrable for every pair of bounded
augmented fields and every finite measure on their common native carrier. -/
theorem integrable_datumFaceMoment_augmentedCellFaceData (U : Rect)
    {μ : Measure (Ω × GridOffset U)} [IsFiniteMeasure μ]
    (G H : AugmentedBoundedCovariantFaceField) (ν : ℝ) (Q : Datum2) :
    Integrable (fun a => oldMinimizerDatumFaceBound U ν
      (augmentedCellFaceData G U a 0) Q *
      bandFaceSquareSum (augmentedCellFaceData H U a 0)) μ := by
  apply Integrable.of_bound
    (((measurable_oldMinimizerDatumFaceBound_augmentedCellFaceData G U ν Q).mul
      (measurable_bandFaceSquareSum_augmentedCellFaceData H U)).aestronglyMeasurable)
    (absoluteBandBoundedCap U ν G.bound H.bound Q)
  filter_upwards with a
  change |oldMinimizerDatumFaceBound U ν (augmentedCellFaceData G U a 0) Q *
    bandFaceSquareSum (augmentedCellFaceData H U a 0)| ≤ _
  rw [abs_of_nonneg (mul_nonneg
    (oldMinimizerDatumFaceBound_nonneg U ν _ Q) (bandFaceSquareSum_nonneg _))]
  exact datumFaceMoment_le_absoluteBandBoundedCap G H U ν Q a

/-- The literal old-minimizer/new-band joint moment is integrable. In
particular this discharges `hA`, not merely the converted hypothesis `hC`. -/
theorem integrable_oldMinimizerEnergySq_mul_augmentedCellFaceData (U : Rect)
    {μ : Measure (Ω × GridOffset U)} [IsFiniteMeasure μ]
    (G H : AugmentedBoundedCovariantFaceField) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) :
    Integrable (fun a => oldMinimizerEnergySq U ν hν
      (augmentedCellFaceData G U a 0) Q *
      bandFaceSquareSum (augmentedCellFaceData H U a 0)) μ := by
  apply (integrable_datumFaceMoment_augmentedCellFaceData U G H ν Q).mono'
    (((measurable_oldMinimizerEnergySq_augmentedCellFaceData G U ν hν Q).mul
      (measurable_bandFaceSquareSum_augmentedCellFaceData H U)).aestronglyMeasurable)
  filter_upwards with a
  change |oldMinimizerEnergySq U ν hν (augmentedCellFaceData G U a 0) Q *
    bandFaceSquareSum (augmentedCellFaceData H U a 0)| ≤ _
  rw [abs_of_nonneg (mul_nonneg
    (oldMinimizerEnergySq_nonneg U ν hν _ Q) (bandFaceSquareSum_nonneg _))]
  exact mul_le_mul_of_nonneg_right
    (oldMinimizerEnergySq_le_datumFaceBound U ν hν _ Q)
    (bandFaceSquareSum_nonneg _)

/-- General absolute-band second-moment cap on any probability law. Both
integrability inputs are discharged from the bounded fields themselves. -/
theorem absoluteBandSecondMoment_le_absoluteBandBoundedCap (U : Rect)
    {μ : Measure (Ω × GridOffset U)} [IsProbabilityMeasure μ]
    (G H : AugmentedBoundedCovariantFaceField) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) :
    absoluteBandSecondMoment U (augmentedCellFaceData G U · 0)
      (augmentedCellFaceData H U · 0) μ ν hν Q ≤
        absoluteBandBoundedCap U ν G.bound H.bound Q := by
  have hA := integrable_oldMinimizerEnergySq_mul_augmentedCellFaceData
    (μ := μ) U G H ν hν Q
  have hC := integrable_datumFaceMoment_augmentedCellFaceData (μ := μ) U G H ν Q
  calc
    absoluteBandSecondMoment U (augmentedCellFaceData G U · 0)
        (augmentedCellFaceData H U · 0) μ ν hν Q ≤
        ∫ a, oldMinimizerDatumFaceBound U ν (augmentedCellFaceData G U a 0) Q *
          bandFaceSquareSum (augmentedCellFaceData H U a 0) ∂μ :=
      absoluteBandSecondMoment_le_datumFaceMoment U _ _ μ ν hν Q hA hC
    _ ≤ ∫ _a : Ω × GridOffset U,
        absoluteBandBoundedCap U ν G.bound H.bound Q ∂μ := by
      apply integral_mono hC (integrable_const _)
      intro a
      exact datumFaceMoment_le_absoluteBandBoundedCap G H U ν Q a
    _ = _ := by simp

/-- The one-copy normalized successor band as a bounded field on precisely the
same augmented carrier as the old cumulative cutoff. -/
noncomputable def nativeNextBandAugmentedField (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) : AugmentedBoundedCovariantFaceField :=
  toAugmentedBoundedCovariantFaceField (dyadicNormalizedPhaseField D hfinite (N + 1))

/-- The successor cell datum is literally the restriction of that bounded
field; raw and normalized multiplicities are unchanged. -/
theorem nativeNextBandCellData_eq_augmentedCellFaceData (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) :
    nativeNextBandCellData D hfinite N U = fun a =>
      augmentedCellFaceData (nativeNextBandAugmentedField D hfinite N) U a 0 := by
  rfl

/-- Unconditional finite-cutoff `hC` on the original augmented product law. -/
theorem integrable_native_datumFaceMoment (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (Q : Datum2) :
    Integrable (fun a => oldMinimizerDatumFaceBound U ν
      (nativeOldCellData D hfinite N U a) Q *
      bandFaceSquareSum (nativeNextBandCellData D hfinite N U a))
      ((law D).prod (offsetLaw U)) := by
  exact integrable_datumFaceMoment_augmentedCellFaceData U
    (cumulativeAugmentedFaceField D hfinite N)
    (nativeNextBandAugmentedField D hfinite N) ν Q

/-- Unconditional finite-cutoff `hA` on the original augmented product law. -/
theorem integrable_native_absoluteBandMoment (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    Integrable (fun a => oldMinimizerEnergySq U ν hν
      (nativeOldCellData D hfinite N U a) Q *
      bandFaceSquareSum (nativeNextBandCellData D hfinite N U a))
      ((law D).prod (offsetLaw U)) := by
  exact integrable_oldMinimizerEnergySq_mul_augmentedCellFaceData U
    (cumulativeAugmentedFaceField D hfinite N)
    (nativeNextBandAugmentedField D hfinite N) ν hν Q

/-- The literal cumulative absolute-band second moment has an explicit finite
bound on every stationary model with finite components. The bound is not a
claim of cutoff decay: it retains the cumulative and same-scale amplitudes. -/
theorem cumulativeAbsoluteBandSecondMoment_le_absoluteBandBoundedCap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q ≤
      absoluteBandBoundedCap U ν (cumulativeAugmentedFaceField D hfinite N).bound
        (nativeNextBandAugmentedField D hfinite N).bound Q := by
  have hA := integrable_native_absoluteBandMoment D hfinite N U ν hν Q
  have hC := integrable_native_datumFaceMoment D hfinite N U ν Q
  calc
    cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q ≤
        ∫ a, oldMinimizerDatumFaceBound U ν (nativeOldCellData D hfinite N U a) Q *
          bandFaceSquareSum (nativeNextBandCellData D hfinite N U a)
          ∂((law D).prod (offsetLaw U)) :=
      cumulativeAbsoluteBandSecondMoment_le_datumFaceMoment D hfinite N U ν hν Q hA hC
    _ ≤ ∫ _a : Ω × GridOffset U,
        absoluteBandBoundedCap U ν (cumulativeAugmentedFaceField D hfinite N).bound
          (nativeNextBandAugmentedField D hfinite N).bound Q
        ∂((law D).prod (offsetLaw U)) := by
      apply integral_mono hC (integrable_const _)
      intro a
      exact datumFaceMoment_le_absoluteBandBoundedCap
        (cumulativeAugmentedFaceField D hfinite N)
        (nativeNextBandAugmentedField D hfinite N) U ν Q a
    _ = _ := by simp

end

end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments
