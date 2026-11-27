/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeMassiveBandResponse

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Absolute-face second moments for native massive band response

The increment tails used by `N2` and `N4` do not control the absolute values
of a normalized band on a finite cell.  This file isolates the additional
statistic needed by the complete old-minimizer source.  For a cell with `mn`
faces, Cauchy--Schwarz upgrades the existing absolute-sum bound to

`B ≤ 4 * mn * A`, where `A` integrates the old-minimizer coercive energy
multiplied by the sum of the squared absolute band faces.

The old residual in that energy is the literal unscaled `J₀ - K₀F₀`.
The integrated theorem controls the complete source and the old-potential
source separately.  No smallness of the new statistic is asserted.-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteDatum
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.MassiveResponse
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.SuccessorResponse
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.FullMassiveAssembly
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- The unit-mass old-minimizer coefficient multiplying an absolute band
face bound.  The second term is the old unscaled residual, not a successor
residual.-/
def oldMinimizerEnergySq (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g₀ : Rect.Face U → ℝ) (Q : Datum2) : ℝ :=
  let X₀ := localPrimalMinimizer U ν hν g₀ Q
  let K₀ := Rect.streamOperator U g₀
  ‖WithLp.fst X₀‖ ^ 2 +
    (ν⁻¹) ^ 2 * ‖WithLp.snd X₀ - K₀ (WithLp.fst X₀)‖ ^ 2

/-- The literal absolute-face `L²` statistic; it is not an increment norm.-/
def bandFaceSquareSum {U : Rect} (gb : Rect.Face U → ℝ) : ℝ :=
  ∑ f, |gb f| ^ 2

/-- Integrated absolute band datum on arbitrary cell-data functions.-/
def absoluteBandSecondMoment {α : Type*} [MeasurableSpace α] (U : Rect)
    (g₀ gb : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) : ℝ :=
  ∫ a, oldMinimizerEnergySq U ν hν (g₀ a) Q * bandFaceSquareSum (gb a) ∂μ

@[simp] lemma oldMinimizerEnergySq_nonneg (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g₀ : Rect.Face U → ℝ) (Q : Datum2) :
    0 ≤ oldMinimizerEnergySq U ν hν g₀ Q := by
  unfold oldMinimizerEnergySq
  dsimp only
  positivity

@[simp] lemma bandFaceSquareSum_nonneg {U : Rect} (gb : Rect.Face U → ℝ) :
    0 ≤ bandFaceSquareSum gb := by
  unfold bandFaceSquareSum
  positivity

lemma absoluteBandSecondMoment_nonneg {α : Type*} [MeasurableSpace α] (U : Rect)
    (g₀ gb : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    0 ≤ absoluteBandSecondMoment U g₀ gb μ ν hν Q := by
  unfold absoluteBandSecondMoment
  apply integral_nonneg
  intro a
  exact mul_nonneg (oldMinimizerEnergySq_nonneg U ν hν (g₀ a) Q)
    (bandFaceSquareSum_nonneg (gb a))

/-- Cauchy--Schwarz for the absolute face sum, with the exact `mn` card.-/
lemma sq_absSum_le_card_mul_bandFaceSquareSum {U : Rect}
    (gb : Rect.Face U → ℝ) :
    (∑ f, |gb f|) ^ 2 ≤ (U.m * U.n : ℝ) * bandFaceSquareSum gb := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun f => |gb f|)
  simpa [bandFaceSquareSum, mul_assoc] using h

/-- **Pointwise absolute-`L²` complete-source estimate.** Both old-minimizer
components occur on the right; no band increment or positivity assumption is
used.-/
theorem local_bandForcing_sq_le_faceSquare_oldMinimizer
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g₀ gb : Rect.Face U → ℝ) (Q : Datum2) :
    localBandForcingSq U ν hν g₀ gb Q ≤
      4 * (U.m * U.n : ℝ) *
        (oldMinimizerEnergySq U ν hν g₀ Q * bandFaceSquareSum gb) := by
  have habs := local_bandForcing_sq_le_absSum_oldMinimizer U ν hν g₀ gb Q
  dsimp only at habs
  change localBandForcingSq U ν hν g₀ gb Q ≤
    4 * (∑ f, |gb f|) ^ 2 * oldMinimizerEnergySq U ν hν g₀ Q at habs
  calc
    localBandForcingSq U ν hν g₀ gb Q ≤
        4 * (∑ f, |gb f|) ^ 2 * oldMinimizerEnergySq U ν hν g₀ Q := habs
    _ ≤ 4 * ((U.m * U.n : ℝ) * bandFaceSquareSum gb) *
        oldMinimizerEnergySq U ν hν g₀ Q := by
      gcongr
      · exact oldMinimizerEnergySq_nonneg U ν hν g₀ Q
      · exact sq_absSum_le_card_mul_bandFaceSquareSum gb
    _ = _ := by ring

/-- Integrated complete-source bound by the absolute-face second moment.
Integrability of both the literal source and the new datum remains explicit.-/
theorem bandForcingIntegral_le_absoluteBandSecondMoment
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (g₀ gb : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    (hB : Integrable (fun a => localBandForcingSq U ν hν (g₀ a) (gb a) Q) μ)
    (hA : Integrable (fun a => oldMinimizerEnergySq U ν hν (g₀ a) Q *
      bandFaceSquareSum (gb a)) μ) :
    bandForcingIntegral U g₀ gb μ ν hν Q ≤
      4 * (U.m * U.n : ℝ) * absoluteBandSecondMoment U g₀ gb μ ν hν Q := by
  unfold bandForcingIntegral absoluteBandSecondMoment
  rw [← integral_const_mul]
  apply integral_mono hB (hA.const_mul _)
  intro a
  exact local_bandForcing_sq_le_faceSquare_oldMinimizer U ν hν (g₀ a) (gb a) Q

/-- The old-potential channel is bounded by the complete channel after
integration as well as pointwise.-/
theorem bandPotentialForcingIntegral_le_bandForcingIntegral
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (g₀ gb : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    (hB : Integrable (fun a => localBandForcingSq U ν hν (g₀ a) (gb a) Q) μ)
    (hF : Integrable (fun a => localBandPotentialForcingSq U ν hν (g₀ a) (gb a) Q) μ) :
    bandPotentialForcingIntegral U g₀ gb μ ν hν Q ≤
      bandForcingIntegral U g₀ gb μ ν hν Q := by
  unfold bandPotentialForcingIntegral bandForcingIntegral
  apply integral_mono hF hB
  intro a
  exact localBandPotentialForcingSq_le U ν hν (g₀ a) (gb a) Q

/-- Massive corrector-difference response by the absolute band second moment.
The physical mass is still `2 * lambda`; none of its cell-radius factors is
absorbed into the band datum.-/
theorem cellMassivePrimalDifferenceIntegral_le_absoluteBandSecondMoment
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (g₀ gb g₁ : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) {lambda : ℝ} (hlambda : 0 ≤ lambda)
    (hsum : ∀ a, g₁ a = g₀ a + gb a)
    (hVi : Integrable (fun a => Rect.vertexInner U
      (localPotential U ν hν (g₁ a) Q - localPotential U ν hν (g₀ a) Q).1
      (localPotential U ν hν (g₁ a) Q - localPotential U ν hν (g₀ a) Q).1) μ)
    (hGi : Integrable (fun a => ‖Rect.dirichletGradient U
      (localPotential U ν hν (g₁ a) Q - localPotential U ν hν (g₀ a) Q)‖ ^ 2) μ)
    (hB : Integrable (fun a => localBandForcingSq U ν hν (g₀ a) (gb a) Q) μ)
    (hA : Integrable (fun a => oldMinimizerEnergySq U ν hν (g₀ a) Q *
      bandFaceSquareSum (gb a)) μ) :
    cellMassivePrimalDifferenceIntegral U g₀ g₁ μ ν hν Q lambda ≤
      (2 * lambda * (U.m : ℝ) ^ 2 + ν) * (ν⁻¹) ^ 2 *
        (4 * (U.m * U.n : ℝ) * absoluteBandSecondMoment U g₀ gb μ ν hν Q) := by
  have hnative := cellMassivePrimalDifferenceIntegral_le_bandForcing_of_integrable
    U g₀ gb g₁ μ ν hν Q hlambda hsum hVi hGi hB
  have hb := bandForcingIntegral_le_absoluteBandSecondMoment
    U g₀ gb μ ν hν Q hB hA
  exact hnative.trans (mul_le_mul_of_nonneg_left hb (by positivity))

/-- Normalized-residual response. The two occurrences of `4*mn*A` on the
right of the intermediate proof are respectively the complete source and the
old-potential source; the displayed constant `16` is not obtained by dropping
`B_F`.-/
theorem normalizedResidualDifferenceIntegral_le_absoluteBandSecondMoment
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (g₀ gb g₁ : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    (hsum : ∀ a, g₁ a = g₀ a + gb a)
    (hR : Integrable (fun a => ‖localResidual U ν hν (g₁ a) Q -
      localResidual U ν hν (g₀ a) Q‖ ^ 2) μ)
    (hB : Integrable (fun a => localBandForcingSq U ν hν (g₀ a) (gb a) Q) μ)
    (hF : Integrable (fun a => localBandPotentialForcingSq U ν hν (g₀ a) (gb a) Q) μ)
    (hA : Integrable (fun a => oldMinimizerEnergySq U ν hν (g₀ a) Q *
      bandFaceSquareSum (gb a)) μ) :
    normalizedResidualDifferenceIntegral U g₀ g₁ μ ν hν Q ≤
      16 * (U.m * U.n : ℝ) * (ν⁻¹) ^ 2 *
        absoluteBandSecondMoment U g₀ gb μ ν hν Q := by
  have hnative := normalizedResidualDifferenceIntegral_le_bandForcing_of_integrable
    U g₀ gb g₁ μ ν hν Q hsum hR hB hF
  have hb := bandForcingIntegral_le_absoluteBandSecondMoment
    U g₀ gb μ ν hν Q hB hA
  have hbf := (bandPotentialForcingIntegral_le_bandForcingIntegral
    U g₀ gb μ ν hν Q hB hF).trans hb
  calc
    normalizedResidualDifferenceIntegral U g₀ g₁ μ ν hν Q ≤
        2 * (ν⁻¹) ^ 2 * (bandForcingIntegral U g₀ gb μ ν hν Q +
          bandPotentialForcingIntegral U g₀ gb μ ν hν Q) := hnative
    _ ≤ 2 * (ν⁻¹) ^ 2 *
        ((4 * (U.m * U.n : ℝ) * absoluteBandSecondMoment U g₀ gb μ ν hν Q) +
          (4 * (U.m * U.n : ℝ) * absoluteBandSecondMoment U g₀ gb μ ν hν Q)) := by
      gcongr
    _ = _ := by ring

/-- Local `F-R` response by the absolute band datum. This is still the local
field before boundary gluing, not a bound on current, seam or transverse
energy.-/
theorem dualResidualDifferenceIntegral_le_absoluteBandSecondMoment
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (g₀ gb g₁ : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    (hsum : ∀ a, g₁ a = g₀ a + gb a)
    (hD : Integrable (fun a => ‖(localGradient U ν hν (g₁ a) Q -
      localResidual U ν hν (g₁ a) Q) - (localGradient U ν hν (g₀ a) Q -
      localResidual U ν hν (g₀ a) Q)‖ ^ 2) μ)
    (hB : Integrable (fun a => localBandForcingSq U ν hν (g₀ a) (gb a) Q) μ)
    (hF : Integrable (fun a => localBandPotentialForcingSq U ν hν (g₀ a) (gb a) Q) μ)
    (hA : Integrable (fun a => oldMinimizerEnergySq U ν hν (g₀ a) Q *
      bandFaceSquareSum (gb a)) μ) :
    dualResidualDifferenceIntegral U g₀ g₁ μ ν hν Q ≤
      40 * (U.m * U.n : ℝ) * (ν⁻¹) ^ 2 *
        absoluteBandSecondMoment U g₀ gb μ ν hν Q := by
  have hnative := dualResidualDifferenceIntegral_le_bandForcing_of_integrable
    U g₀ gb g₁ μ ν hν Q hsum hD hB hF
  have hb := bandForcingIntegral_le_absoluteBandSecondMoment
    U g₀ gb μ ν hν Q hB hA
  have hbf := (bandPotentialForcingIntegral_le_bandForcingIntegral
    U g₀ gb μ ν hν Q hB hF).trans hb
  calc
    dualResidualDifferenceIntegral U g₀ g₁ μ ν hν Q ≤
        2 * (ν⁻¹) ^ 2 * (3 * bandForcingIntegral U g₀ gb μ ν hν Q +
          2 * bandPotentialForcingIntegral U g₀ gb μ ν hν Q) := hnative
    _ ≤ 2 * (ν⁻¹) ^ 2 *
        (3 * (4 * (U.m * U.n : ℝ) * absoluteBandSecondMoment U g₀ gb μ ν hν Q) +
          2 * (4 * (U.m * U.n : ℝ) * absoluteBandSecondMoment U g₀ gb μ ν hν Q)) := by
      gcongr
    _ = _ := by ring

/-- The actual old normalized cumulative cell datum at cutoff `N`.-/
abbrev nativeOldCellData (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) : PhaseAugmented.Ω × GridOffset U → Rect.Face U → ℝ :=
  fun a => augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0

/-- The actual new normalized cumulative cell datum at cutoff `N+1`.-/
abbrev nativeNewCellData (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) : PhaseAugmented.Ω × GridOffset U → Rect.Face U → ℝ :=
  fun a => augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a 0

/-- The literal normalized dyadic band by which the two cumulative data differ.-/
abbrev nativeNextBandCellData (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) : PhaseAugmented.Ω × GridOffset U → Rect.Face U → ℝ :=
  fun a => normalizedPhaseCellFaceData (AEActualBandData.dyadicBand D hfinite (N + 1))
    a.1.2 U a.2 0 a.1.1

/-- Absolute second moment of the actual normalized successor band, weighted
by the actual old minimizer. The measure is the original law product the
independent grid-offset law, with no alternative phase or offset carrier.-/
def cumulativeAbsoluteBandSecondMoment (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2) : ℝ :=
  absoluteBandSecondMoment U (nativeOldCellData D hfinite N U)
    (nativeNextBandCellData D hfinite N U) ((law D).prod (offsetLaw U)) ν hν Q

/-- The literal native successor decomposition, written with the three cell
maps used by the absolute-datum bounds.-/
theorem nativeNewCellData_eq_old_add_band (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (a : PhaseAugmented.Ω × GridOffset U) :
    nativeNewCellData D hfinite N U a =
      nativeOldCellData D hfinite N U a + nativeNextBandCellData D hfinite N U a := by
  exact cumulativeAugmentedSuccessor_cellData_eq_old_add_band D hfinite N U a

/-- The actual normalized complete source is bounded by its absolute second
moment. This identifies the extra band statistic required after the increment
budgets; it does not assert that the statistic is small.-/
theorem cumulativeAugmentedSuccessor_bandForcing_le_absoluteBandSecondMoment
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    (hB : Integrable (fun a => localBandForcingSq U ν hν
      (nativeOldCellData D hfinite N U a) (nativeNextBandCellData D hfinite N U a) Q)
      ((law D).prod (offsetLaw U)))
    (hA : Integrable (fun a => oldMinimizerEnergySq U ν hν
      (nativeOldCellData D hfinite N U a) Q *
      bandFaceSquareSum (nativeNextBandCellData D hfinite N U a))
      ((law D).prod (offsetLaw U))) :
    bandForcingIntegral U (nativeOldCellData D hfinite N U)
      (nativeNextBandCellData D hfinite N U) ((law D).prod (offsetLaw U)) ν hν Q ≤
    4 * (U.m * U.n : ℝ) * cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q := by
  exact bandForcingIntegral_le_absoluteBandSecondMoment
    U _ _ _ ν hν Q hB hA

/-- Literal native massive successor response with the absolute band second
moment replacing neither the old-minimizer source nor its unscaled residual.-/
theorem cumulativeAugmentedSuccessor_massivePrimalDifference_le_absoluteBandSecondMoment
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    {lambda : ℝ} (hlambda : 0 ≤ lambda)
    (hVi : Integrable (fun a => Rect.vertexInner U
      (localPotential U ν hν (nativeNewCellData D hfinite N U a) Q -
       localPotential U ν hν (nativeOldCellData D hfinite N U a) Q).1
      (localPotential U ν hν (nativeNewCellData D hfinite N U a) Q -
       localPotential U ν hν (nativeOldCellData D hfinite N U a) Q).1)
      ((law D).prod (offsetLaw U)))
    (hGi : Integrable (fun a => ‖Rect.dirichletGradient U
      (localPotential U ν hν (nativeNewCellData D hfinite N U a) Q -
       localPotential U ν hν (nativeOldCellData D hfinite N U a) Q)‖ ^ 2)
      ((law D).prod (offsetLaw U)))
    (hB : Integrable (fun a => localBandForcingSq U ν hν
      (nativeOldCellData D hfinite N U a) (nativeNextBandCellData D hfinite N U a) Q)
      ((law D).prod (offsetLaw U)))
    (hA : Integrable (fun a => oldMinimizerEnergySq U ν hν
      (nativeOldCellData D hfinite N U a) Q *
      bandFaceSquareSum (nativeNextBandCellData D hfinite N U a))
      ((law D).prod (offsetLaw U))) :
    cellMassivePrimalDifferenceIntegral U (nativeOldCellData D hfinite N U)
      (nativeNewCellData D hfinite N U) ((law D).prod (offsetLaw U)) ν hν Q lambda ≤
    (2 * lambda * (U.m : ℝ) ^ 2 + ν) * (ν⁻¹) ^ 2 *
      (4 * (U.m * U.n : ℝ) * cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q) := by
  exact cellMassivePrimalDifferenceIntegral_le_absoluteBandSecondMoment
    U _ _ _ _ ν hν Q hlambda (nativeNewCellData_eq_old_add_band D hfinite N U)
    hVi hGi hB hA

/-- Literal native normalized-residual successor response, retaining both
complete and old-potential source channels in the proof.-/
theorem cumulativeAugmentedSuccessor_normalizedResidualDifference_le_absoluteBandSecondMoment
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    (hR : Integrable (fun a => ‖localResidual U ν hν
      (nativeNewCellData D hfinite N U a) Q -
      localResidual U ν hν (nativeOldCellData D hfinite N U a) Q‖ ^ 2)
      ((law D).prod (offsetLaw U)))
    (hB : Integrable (fun a => localBandForcingSq U ν hν
      (nativeOldCellData D hfinite N U a) (nativeNextBandCellData D hfinite N U a) Q)
      ((law D).prod (offsetLaw U)))
    (hF : Integrable (fun a => localBandPotentialForcingSq U ν hν
      (nativeOldCellData D hfinite N U a) (nativeNextBandCellData D hfinite N U a) Q)
      ((law D).prod (offsetLaw U)))
    (hA : Integrable (fun a => oldMinimizerEnergySq U ν hν
      (nativeOldCellData D hfinite N U a) Q *
      bandFaceSquareSum (nativeNextBandCellData D hfinite N U a))
      ((law D).prod (offsetLaw U))) :
    normalizedResidualDifferenceIntegral U (nativeOldCellData D hfinite N U)
      (nativeNewCellData D hfinite N U) ((law D).prod (offsetLaw U)) ν hν Q ≤
    16 * (U.m * U.n : ℝ) * (ν⁻¹) ^ 2 *
      cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q := by
  exact normalizedResidualDifferenceIntegral_le_absoluteBandSecondMoment
    U _ _ _ _ ν hν Q (nativeNewCellData_eq_old_add_band D hfinite N U) hR hB hF hA

/-- Literal native local `F-R` successor response. No glued-current,
seam-energy or transverse-energy conclusion is attached to this estimate.-/
theorem cumulativeAugmentedSuccessor_dualResidualDifference_le_absoluteBandSecondMoment
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    (hD : Integrable (fun a => ‖(localGradient U ν hν
      (nativeNewCellData D hfinite N U a) Q -
      localResidual U ν hν (nativeNewCellData D hfinite N U a) Q) -
      (localGradient U ν hν (nativeOldCellData D hfinite N U a) Q -
      localResidual U ν hν (nativeOldCellData D hfinite N U a) Q)‖ ^ 2)
      ((law D).prod (offsetLaw U)))
    (hB : Integrable (fun a => localBandForcingSq U ν hν
      (nativeOldCellData D hfinite N U a) (nativeNextBandCellData D hfinite N U a) Q)
      ((law D).prod (offsetLaw U)))
    (hF : Integrable (fun a => localBandPotentialForcingSq U ν hν
      (nativeOldCellData D hfinite N U a) (nativeNextBandCellData D hfinite N U a) Q)
      ((law D).prod (offsetLaw U)))
    (hA : Integrable (fun a => oldMinimizerEnergySq U ν hν
      (nativeOldCellData D hfinite N U a) Q *
      bandFaceSquareSum (nativeNextBandCellData D hfinite N U a))
      ((law D).prod (offsetLaw U))) :
    dualResidualDifferenceIntegral U (nativeOldCellData D hfinite N U)
      (nativeNewCellData D hfinite N U) ((law D).prod (offsetLaw U)) ν hν Q ≤
    40 * (U.m * U.n : ℝ) * (ν⁻¹) ^ 2 *
      cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q := by
  exact dualResidualDifferenceIntegral_le_absoluteBandSecondMoment
    U _ _ _ _ ν hν Q (nativeNewCellData_eq_old_add_band D hfinite N U) hD hB hF hA

end

end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse
