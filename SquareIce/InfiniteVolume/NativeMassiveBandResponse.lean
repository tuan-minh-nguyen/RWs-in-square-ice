/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.SaturatedBands.FairEnergyAssembly
import SquareIce.InfiniteVolume.BandForcingAbsoluteDatum

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Massive primal and residual stability under an actual band update

The successor minimizer is nonlinear in the coefficient field. This file
combines the exact band-coercivity estimate with zero-boundary Poincare and
integrates it on a pair of finite-range cell-data maps. The physical mass is
`2 * lambda`; no mass rescaling is hidden in the coefficient.

The main estimate concerns the massive energy of the actual old/new corrector
difference. It is not an estimate of the difference of two response scalars.
A second estimate controls the local `F-R` increment which is glued into the
physical residual current. We do not identify that local increment with the
boundary-glued current, and we do not assert smallness of the absolute band
face envelope. The signed polarization and the seam/transverse terms in the
matched fair identity are therefore not discarded or estimated fictitiously.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.MassiveResponse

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
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.SuccessorResponse
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.FullMassiveAssembly
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- Complete band forcing on the old minimizer. The residual is the old
unscaled residual `J₀-K₀F₀`, not a residual of the successor minimizer. -/
def localBandForcingSq (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g₀ gb : Rect.Face U → ℝ) (Q : Datum2) : ℝ :=
  let X₀ := localPrimalMinimizer U ν hν g₀ Q
  let K₀ := Rect.streamOperator U g₀
  let Kb := Rect.streamOperator U gb
  ‖Kb (WithLp.fst X₀)‖ ^ 2 +
    (ν⁻¹) ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2

/-- The old-potential part of the complete band forcing. It occurs a second
time in the residual-update dictionary and must not be absorbed into the old
residual channel. -/
def localBandPotentialForcingSq (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g₀ gb : Rect.Face U → ℝ) (Q : Datum2) : ℝ :=
  ‖Rect.streamOperator U gb
    (WithLp.fst (localPrimalMinimizer U ν hν g₀ Q))‖ ^ 2

/-- The old-potential forcing is dominated by the complete forcing. -/
lemma localBandPotentialForcingSq_le (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g₀ gb : Rect.Face U → ℝ) (Q : Datum2) :
    localBandPotentialForcingSq U ν hν g₀ gb Q ≤
      localBandForcingSq U ν hν g₀ gb Q := by
  unfold localBandPotentialForcingSq localBandForcingSq
  dsimp only
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Complete band source integrated on the actual pair of finite-range maps. -/
def cellBandForcingMoment {α : Type*} [MeasurableSpace α] (U : Rect)
    (A₀ Ab : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) : ℝ :=
  ∫ a, localBandForcingSq U ν hν (A₀.toFun a) (Ab.toFun a) Q ∂μ

/-- Integrated old-potential part of the band source. -/
def cellBandPotentialForcingMoment {α : Type*} [MeasurableSpace α] (U : Rect)
    (A₀ Ab : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) : ℝ :=
  ∫ a, localBandPotentialForcingSq U ν hν (A₀.toFun a) (Ab.toFun a) Q ∂μ

/-- Second moment of the actual normalized-residual increment. -/
def cellNormalizedResidualDifferenceMoment {α : Type*} [MeasurableSpace α]
    (U : Rect) (A₀ Ab : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) : ℝ :=
  ∫ a, ‖localResidual U ν hν (A₀.toFun a + Ab.toFun a) Q -
    localResidual U ν hν (A₀.toFun a) Q‖ ^ 2 ∂μ

/-- Second moment of the actual local `F-R` increment. Boundary gluing turns
this field into the residual current; this definition itself is deliberately
not called a current. -/
def cellDualResidualDifferenceMoment {α : Type*} [MeasurableSpace α]
    (U : Rect) (A₀ Ab : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) : ℝ :=
  ∫ a, ‖(localGradient U ν hν (A₀.toFun a + Ab.toFun a) Q -
      localResidual U ν hν (A₀.toFun a + Ab.toFun a) Q) -
    (localGradient U ν hν (A₀.toFun a) Q -
      localResidual U ν hν (A₀.toFun a) Q)‖ ^ 2 ∂μ

lemma pair_integrable {α : Type*} [MeasurableSpace α]
    {U : Rect} {A₀ Ab : FiniteRangeMap α (Rect.Face U → ℝ)} {μ : Measure α}
    [IsFiniteMeasure μ] (Φ : (Rect.Face U → ℝ) → (Rect.Face U → ℝ) → ℝ) :
    Integrable (fun a => Φ (A₀.toFun a) (Ab.toFun a)) μ := by
  exact (A₀.pair Ab).integrable_comp (fun z => Φ z.1 z.2)

/-- Pointwise zero-boundary potential stability, with the exact horizontal
radius and inverse-rate square. -/
theorem local_vertexInner_potential_sub_le_bandForcing
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g₀ gb : Rect.Face U → ℝ) (Q : Datum2) :
    Rect.vertexInner U
      (localPotential U ν hν (g₀ + gb) Q - localPotential U ν hν g₀ Q).1
      (localPotential U ν hν (g₀ + gb) Q - localPotential U ν hν g₀ Q).1 ≤
    (U.m : ℝ) ^ 2 * (ν⁻¹) ^ 2 * localBandForcingSq U ν hν g₀ gb Q := by
  have hp := FiniteCell.Response.Grid.dirichlet_poincare_horizontal U
    (localPotential U ν hν (g₀ + gb) Q - localPotential U ν hν g₀ Q)
  have hg := local_dirichletGradient_sub_sq_le_inv_sq_mul_band_forcing
    U ν hν g₀ gb Q
  dsimp only at hg
  change Rect.vertexInner U
      (localPotential U ν hν (g₀ + gb) Q - localPotential U ν hν g₀ Q).1
      (localPotential U ν hν (g₀ + gb) Q - localPotential U ν hν g₀ Q).1 ≤
    (U.m : ℝ) ^ 2 * ‖Rect.dirichletGradient U
      (localPotential U ν hν (g₀ + gb) Q - localPotential U ν hν g₀ Q)‖ ^ 2 at hp
  calc
    _ ≤ (U.m : ℝ) ^ 2 * ‖Rect.dirichletGradient U
        (localPotential U ν hν (g₀ + gb) Q - localPotential U ν hν g₀ Q)‖ ^ 2 := hp
    _ ≤ (U.m : ℝ) ^ 2 * ((ν⁻¹) ^ 2 * localBandForcingSq U ν hν g₀ gb Q) :=
      mul_le_mul_of_nonneg_left hg (sq_nonneg _)
    _ = _ := by ring

/-- Pointwise normalized-residual stability. The extra old-potential band
image is present with the exact factor two. -/
theorem local_normalizedResidual_sub_sq_le_bandForcing
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g₀ gb : Rect.Face U → ℝ) (Q : Datum2) :
    ‖localResidual U ν hν (g₀ + gb) Q - localResidual U ν hν g₀ Q‖ ^ 2 ≤
      2 * (ν⁻¹) ^ 2 * (localBandForcingSq U ν hν g₀ gb Q +
        localBandPotentialForcingSq U ν hν g₀ gb Q) := by
  change ‖localResidual U ν hν (fun f => g₀ f + gb f) Q -
    localResidual U ν hν g₀ Q‖ ^ 2 ≤ _
  simpa only [localResidual, localPrimalMinimizer, ← Rect.streamOperator_add,
    localBandForcingSq, localBandPotentialForcingSq] using
    (minimizer_residual_sub_sq_le_band_forcing ν hν
      (Rect.streamOperator U g₀) (Rect.streamOperator U gb)
      (FiniteCell.Grid.stream_skewAdjoint U g₀)
      (FiniteCell.Grid.stream_skewAdjoint U gb)
      (datumConstant U) (Rect.potZero U) (Rect.solZero U) Q)

/-- The local `F-R` increment is controlled by both coercive channels. This
is the local field estimate needed before boundary gluing, not a claim that
current, seam or transverse moments are small. -/
theorem local_dualResidual_sub_sq_le_bandForcing
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g₀ gb : Rect.Face U → ℝ) (Q : Datum2) :
    ‖(localGradient U ν hν (g₀ + gb) Q - localResidual U ν hν (g₀ + gb) Q) -
      (localGradient U ν hν g₀ Q - localResidual U ν hν g₀ Q)‖ ^ 2 ≤
      2 * (ν⁻¹) ^ 2 * (3 * localBandForcingSq U ν hν g₀ gb Q +
        2 * localBandPotentialForcingSq U ν hν g₀ gb Q) := by
  have hG := local_dirichletGradient_sub_sq_le_inv_sq_mul_band_forcing
    U ν hν g₀ gb Q
  dsimp only at hG
  rw [dirichletGradient_localPotential_sub] at hG
  rw [← show g₀ + gb = (fun f => g₀ f + gb f) from rfl] at hG
  change ‖localGradient U ν hν (g₀ + gb) Q - localGradient U ν hν g₀ Q‖ ^ 2 ≤
    (ν⁻¹) ^ 2 * localBandForcingSq U ν hν g₀ gb Q at hG
  have hR := local_normalizedResidual_sub_sq_le_bandForcing U ν hν g₀ gb Q
  have hrewrite :
      (localGradient U ν hν (g₀ + gb) Q - localResidual U ν hν (g₀ + gb) Q) -
        (localGradient U ν hν g₀ Q - localResidual U ν hν g₀ Q) =
      (localGradient U ν hν (g₀ + gb) Q - localGradient U ν hν g₀ Q) -
        (localResidual U ν hν (g₀ + gb) Q - localResidual U ν hν g₀ Q) := by
    abel
  rw [hrewrite]
  calc
    ‖(localGradient U ν hν (g₀ + gb) Q - localGradient U ν hν g₀ Q) -
        (localResidual U ν hν (g₀ + gb) Q - localResidual U ν hν g₀ Q)‖ ^ 2 ≤
        2 * (‖localGradient U ν hν (g₀ + gb) Q - localGradient U ν hν g₀ Q‖ ^ 2 +
          ‖localResidual U ν hν (g₀ + gb) Q - localResidual U ν hν g₀ Q‖ ^ 2) := by
      calc
        _ ≤ (‖localGradient U ν hν (g₀ + gb) Q - localGradient U ν hν g₀ Q‖ +
            ‖localResidual U ν hν (g₀ + gb) Q - localResidual U ν hν g₀ Q‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
        _ ≤ _ := add_sq_le
    _ ≤ 2 * ((ν⁻¹) ^ 2 * localBandForcingSq U ν hν g₀ gb Q +
        2 * (ν⁻¹) ^ 2 * (localBandForcingSq U ν hν g₀ gb Q +
          localBandPotentialForcingSq U ν hν g₀ gb Q)) := by gcongr
    _ = _ := by ring

/-- Integrated gradient stability on two finite-range cell-data maps. -/
theorem cellDirichletDifferenceIntegral_le_bandForcing
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A₀ Ab : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    cellDirichletDifferenceIntegral U A₀.toFun (fun a => A₀.toFun a + Ab.toFun a)
      μ ν hν Q ≤ (ν⁻¹) ^ 2 * cellBandForcingMoment U A₀ Ab μ ν hν Q := by
  have hG : Integrable (fun a => ‖Rect.dirichletGradient U
      (localPotential U ν hν (A₀.toFun a + Ab.toFun a) Q -
        localPotential U ν hν (A₀.toFun a) Q)‖ ^ 2) μ :=
    pair_integrable (A₀ := A₀) (Ab := Ab) (fun g₀ gb => ‖Rect.dirichletGradient U
      (localPotential U ν hν (g₀ + gb) Q - localPotential U ν hν g₀ Q)‖ ^ 2)
  have hB : Integrable (fun a => localBandForcingSq U ν hν
      (A₀.toFun a) (Ab.toFun a) Q) μ :=
    pair_integrable (A₀ := A₀) (Ab := Ab) (fun g₀ gb =>
      localBandForcingSq U ν hν g₀ gb Q)
  unfold cellDirichletDifferenceIntegral cellBandForcingMoment
  rw [← integral_const_mul]
  apply integral_mono hG (hB.const_mul _)
  intro a
  change ‖Rect.dirichletGradient U (localPotential U ν hν
    (fun f => A₀.toFun a f + Ab.toFun a f) Q -
    localPotential U ν hν (A₀.toFun a) Q)‖ ^ 2 ≤ _
  simpa only [localBandForcingSq] using
    (local_dirichletGradient_sub_sq_le_inv_sq_mul_band_forcing
      U ν hν (A₀.toFun a) (Ab.toFun a) Q)

/-- **Massive primal band-response estimate.** The massive energy of the
literal successor-minus-predecessor zero-boundary corrector is at most
`(2λ U.m²+ν)ν⁻²` times the complete band source. No `d≤1`, band smallness,
increment-only substitution or infinite-volume energy alias is used. -/
theorem cellMassivePrimalDifferenceIntegral_le_bandForcing
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A₀ Ab : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    {lambda : ℝ} (hlambda : 0 ≤ lambda) :
    cellMassivePrimalDifferenceIntegral U A₀.toFun (fun a => A₀.toFun a + Ab.toFun a)
      μ ν hν Q lambda ≤
    (2 * lambda * (U.m : ℝ) ^ 2 + ν) * (ν⁻¹) ^ 2 *
      cellBandForcingMoment U A₀ Ab μ ν hν Q := by
  let g₁ : α → Rect.Face U → ℝ := fun a => A₀.toFun a + Ab.toFun a
  let V : ℝ := ∫ a, Rect.vertexInner U
    (localPotential U ν hν (g₁ a) Q - localPotential U ν hν (A₀.toFun a) Q).1
    (localPotential U ν hν (g₁ a) Q - localPotential U ν hν (A₀.toFun a) Q).1 ∂μ
  let G : ℝ := cellDirichletDifferenceIntegral U A₀.toFun g₁ μ ν hν Q
  have hVi : Integrable (fun a => Rect.vertexInner U
      (localPotential U ν hν (g₁ a) Q - localPotential U ν hν (A₀.toFun a) Q).1
      (localPotential U ν hν (g₁ a) Q - localPotential U ν hν (A₀.toFun a) Q).1) μ :=
    pair_integrable (A₀ := A₀) (Ab := Ab) (fun g₀ gb => Rect.vertexInner U
      (localPotential U ν hν (g₀ + gb) Q - localPotential U ν hν g₀ Q).1
      (localPotential U ν hν (g₀ + gb) Q - localPotential U ν hν g₀ Q).1)
  have hGi : Integrable (fun a => ‖Rect.dirichletGradient U
      (localPotential U ν hν (g₁ a) Q - localPotential U ν hν (A₀.toFun a) Q)‖ ^ 2) μ :=
    pair_integrable (A₀ := A₀) (Ab := Ab) (fun g₀ gb => ‖Rect.dirichletGradient U
      (localPotential U ν hν (g₀ + gb) Q - localPotential U ν hν g₀ Q)‖ ^ 2)
  have hp : V ≤ (U.m : ℝ) ^ 2 * G := by
    dsimp [V, G, cellDirichletDifferenceIntegral]
    rw [← integral_const_mul]
    apply integral_mono hVi (hGi.const_mul _)
    intro a
    exact FiniteCell.Response.Grid.dirichlet_poincare_horizontal U _
  have hb := cellDirichletDifferenceIntegral_le_bandForcing U A₀ Ab μ ν hν Q
  change G ≤ (ν⁻¹) ^ 2 * cellBandForcingMoment U A₀ Ab μ ν hν Q at hb
  change 2 * lambda * V + ν * G ≤ _
  calc
    2 * lambda * V + ν * G ≤
        2 * lambda * ((U.m : ℝ) ^ 2 * G) + ν * G := by
      exact add_le_add (mul_le_mul_of_nonneg_left hp (by positivity)) le_rfl
    _ = (2 * lambda * (U.m : ℝ) ^ 2 + ν) * G := by ring
    _ ≤ (2 * lambda * (U.m : ℝ) ^ 2 + ν) *
        ((ν⁻¹) ^ 2 * cellBandForcingMoment U A₀ Ab μ ν hν Q) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

/-- Integrated normalized-residual response, retaining the second appearance
of `Kb F₀`. -/
theorem cellNormalizedResidualDifferenceMoment_le_bandForcing
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A₀ Ab : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    cellNormalizedResidualDifferenceMoment U A₀ Ab μ ν hν Q ≤
      2 * (ν⁻¹) ^ 2 * (cellBandForcingMoment U A₀ Ab μ ν hν Q +
        cellBandPotentialForcingMoment U A₀ Ab μ ν hν Q) := by
  have hR : Integrable (fun a => ‖localResidual U ν hν
      (A₀.toFun a + Ab.toFun a) Q - localResidual U ν hν (A₀.toFun a) Q‖ ^ 2) μ :=
    pair_integrable (A₀ := A₀) (Ab := Ab) (fun g₀ gb =>
      ‖localResidual U ν hν (g₀ + gb) Q - localResidual U ν hν g₀ Q‖ ^ 2)
  have hB : Integrable (fun a => localBandForcingSq U ν hν
      (A₀.toFun a) (Ab.toFun a) Q) μ :=
    pair_integrable (A₀ := A₀) (Ab := Ab) (fun g₀ gb =>
      localBandForcingSq U ν hν g₀ gb Q)
  have hF : Integrable (fun a => localBandPotentialForcingSq U ν hν
      (A₀.toFun a) (Ab.toFun a) Q) μ :=
    pair_integrable (A₀ := A₀) (Ab := Ab) (fun g₀ gb =>
      localBandPotentialForcingSq U ν hν g₀ gb Q)
  unfold cellNormalizedResidualDifferenceMoment cellBandForcingMoment
    cellBandPotentialForcingMoment
  rw [← integral_add hB hF, ← integral_const_mul]
  apply integral_mono hR ((hB.add hF).const_mul _)
  intro a
  exact local_normalizedResidual_sub_sq_le_bandForcing U ν hν _ _ Q

/-- Integrated local `F-R` stability before current gluing. -/
theorem cellDualResidualDifferenceMoment_le_bandForcing
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A₀ Ab : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    cellDualResidualDifferenceMoment U A₀ Ab μ ν hν Q ≤
      2 * (ν⁻¹) ^ 2 * (3 * cellBandForcingMoment U A₀ Ab μ ν hν Q +
        2 * cellBandPotentialForcingMoment U A₀ Ab μ ν hν Q) := by
  have hD : Integrable (fun a => ‖(localGradient U ν hν
      (A₀.toFun a + Ab.toFun a) Q - localResidual U ν hν (A₀.toFun a + Ab.toFun a) Q) -
      (localGradient U ν hν (A₀.toFun a) Q - localResidual U ν hν (A₀.toFun a) Q)‖ ^ 2) μ :=
    pair_integrable (A₀ := A₀) (Ab := Ab) (fun g₀ gb =>
      ‖(localGradient U ν hν (g₀ + gb) Q - localResidual U ν hν (g₀ + gb) Q) -
        (localGradient U ν hν g₀ Q - localResidual U ν hν g₀ Q)‖ ^ 2)
  have hB : Integrable (fun a => localBandForcingSq U ν hν
      (A₀.toFun a) (Ab.toFun a) Q) μ :=
    pair_integrable (A₀ := A₀) (Ab := Ab) (fun g₀ gb =>
      localBandForcingSq U ν hν g₀ gb Q)
  have hF : Integrable (fun a => localBandPotentialForcingSq U ν hν
      (A₀.toFun a) (Ab.toFun a) Q) μ :=
    pair_integrable (A₀ := A₀) (Ab := Ab) (fun g₀ gb =>
      localBandPotentialForcingSq U ν hν g₀ gb Q)
  calc
    cellDualResidualDifferenceMoment U A₀ Ab μ ν hν Q ≤
        ∫ a, 2 * (ν⁻¹) ^ 2 *
          (3 * localBandForcingSq U ν hν (A₀.toFun a) (Ab.toFun a) Q +
            2 * localBandPotentialForcingSq U ν hν (A₀.toFun a) (Ab.toFun a) Q) ∂μ := by
      unfold cellDualResidualDifferenceMoment
      apply integral_mono hD (((hB.const_mul 3).add (hF.const_mul 2)).const_mul _)
      intro a
      exact local_dualResidual_sub_sq_le_bandForcing U ν hν _ _ Q
    _ = 2 * (ν⁻¹) ^ 2 * (3 * cellBandForcingMoment U A₀ Ab μ ν hν Q +
        2 * cellBandPotentialForcingMoment U A₀ Ab μ ν hν Q) := by
      unfold cellBandForcingMoment cellBandPotentialForcingMoment
      simp_rw [integral_const_mul]
      rw [integral_add (hB.const_mul 3) (hF.const_mul 2)]
      simp only [integral_const_mul]

/-- Joint massive-primal/local-dual stability certificate. The right side
keeps the physical `2λ`, the radius, both inverse-rate powers and the separate
old-potential source. -/
theorem cellMassivePrimal_add_nu_dualDifference_le_bandForcing
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A₀ Ab : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    {lambda : ℝ} (hlambda : 0 ≤ lambda) :
    cellMassivePrimalDifferenceIntegral U A₀.toFun (fun a => A₀.toFun a + Ab.toFun a)
        μ ν hν Q lambda + ν * cellDualResidualDifferenceMoment U A₀ Ab μ ν hν Q ≤
      ((2 * lambda * (U.m : ℝ) ^ 2 + ν) * (ν⁻¹) ^ 2 + 6 * ν⁻¹) *
        cellBandForcingMoment U A₀ Ab μ ν hν Q +
      4 * ν⁻¹ * cellBandPotentialForcingMoment U A₀ Ab μ ν hν Q := by
  have hM := cellMassivePrimalDifferenceIntegral_le_bandForcing
    U A₀ Ab μ ν hν Q hlambda
  have hD := cellDualResidualDifferenceMoment_le_bandForcing U A₀ Ab μ ν hν Q
  have hν0 : 0 ≤ ν := hν.le
  have hleft : ν * cellDualResidualDifferenceMoment U A₀ Ab μ ν hν Q ≤
      ν * (2 * (ν⁻¹) ^ 2 * (3 * cellBandForcingMoment U A₀ Ab μ ν hν Q +
        2 * cellBandPotentialForcingMoment U A₀ Ab μ ν hν Q)) :=
    mul_le_mul_of_nonneg_left hD hν0
  have hνinv : ν * ν⁻¹ = 1 := mul_inv_cancel₀ hν.ne'
  calc
    _ ≤ (2 * lambda * (U.m : ℝ) ^ 2 + ν) * (ν⁻¹) ^ 2 *
          cellBandForcingMoment U A₀ Ab μ ν hν Q +
        ν * (2 * (ν⁻¹) ^ 2 * (3 * cellBandForcingMoment U A₀ Ab μ ν hν Q +
          2 * cellBandPotentialForcingMoment U A₀ Ab μ ν hν Q)) :=
      add_le_add hM hleft
    _ = _ := by
      field_simp [hν.ne']
      ring

/-- Genuine finite-range old-plus-band data map. Unlike a scalar replacement
field, its minimizer is computed after the two face fields have been added. -/
noncomputable def successorCellDataMap {α : Type*} [MeasurableSpace α] {U : Rect}
    (A₀ Ab : FiniteRangeMap α (Rect.Face U → ℝ)) :
    FiniteRangeMap α (Rect.Face U → ℝ) :=
  (A₀.pair Ab).map (fun z => z.1 + z.2)

@[simp] lemma successorCellDataMap_toFun {α : Type*} [MeasurableSpace α] {U : Rect}
    (A₀ Ab : FiniteRangeMap α (Rect.Face U → ℝ)) (a : α) :
    (successorCellDataMap A₀ Ab).toFun a = A₀.toFun a + Ab.toFun a := rfl

/-- Exact signed polarization transport. The potential-gradient increment and
the physical-residual increment have opposite signs in the two pairings; no
nonnegativity is assigned to either side. -/
theorem localPolarizationMoment_successor_sub_eq
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A₀ Ab : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    localPolarizationMoment U (successorCellDataMap A₀ Ab) μ ν hν Q -
        localPolarizationMoment U A₀ μ ν hν Q =
      (∫ a, ν * inner ℝ
        (localGradient U ν hν (A₀.toFun a + Ab.toFun a) Q -
          localGradient U ν hν (A₀.toFun a) Q)
        (localGradient U ν hν (A₀.toFun a + Ab.toFun a) Q +
          localGradient U ν hν (A₀.toFun a) Q) ∂μ) -
      ∫ a, ν * inner ℝ
        (localResidual U ν hν (A₀.toFun a + Ab.toFun a) Q -
          localResidual U ν hν (A₀.toFun a) Q)
        (localResidual U ν hν (A₀.toFun a + Ab.toFun a) Q +
          localResidual U ν hν (A₀.toFun a) Q) ∂μ := by
  let A₁ := successorCellDataMap A₀ Ab
  have hP₀ : Integrable (fun a => ν * inner ℝ
      (localGradient U ν hν (A₀.toFun a) Q - localResidual U ν hν (A₀.toFun a) Q)
      (localGradient U ν hν (A₀.toFun a) Q + localResidual U ν hν (A₀.toFun a) Q)) μ :=
    A₀.integrable_comp (fun g => ν * inner ℝ
      (localGradient U ν hν g Q - localResidual U ν hν g Q)
      (localGradient U ν hν g Q + localResidual U ν hν g Q))
  have hP₁ : Integrable (fun a => ν * inner ℝ
      (localGradient U ν hν (A₁.toFun a) Q - localResidual U ν hν (A₁.toFun a) Q)
      (localGradient U ν hν (A₁.toFun a) Q + localResidual U ν hν (A₁.toFun a) Q)) μ :=
    A₁.integrable_comp (fun g => ν * inner ℝ
      (localGradient U ν hν g Q - localResidual U ν hν g Q)
      (localGradient U ν hν g Q + localResidual U ν hν g Q))
  have hF : Integrable (fun a => ν * inner ℝ
      (localGradient U ν hν (A₀.toFun a + Ab.toFun a) Q -
        localGradient U ν hν (A₀.toFun a) Q)
      (localGradient U ν hν (A₀.toFun a + Ab.toFun a) Q +
        localGradient U ν hν (A₀.toFun a) Q)) μ :=
    pair_integrable (A₀ := A₀) (Ab := Ab) (fun g₀ gb => ν * inner ℝ
      (localGradient U ν hν (g₀ + gb) Q - localGradient U ν hν g₀ Q)
      (localGradient U ν hν (g₀ + gb) Q + localGradient U ν hν g₀ Q))
  have hR : Integrable (fun a => ν * inner ℝ
      (localResidual U ν hν (A₀.toFun a + Ab.toFun a) Q -
        localResidual U ν hν (A₀.toFun a) Q)
      (localResidual U ν hν (A₀.toFun a + Ab.toFun a) Q +
        localResidual U ν hν (A₀.toFun a) Q)) μ :=
    pair_integrable (A₀ := A₀) (Ab := Ab) (fun g₀ gb => ν * inner ℝ
      (localResidual U ν hν (g₀ + gb) Q - localResidual U ν hν g₀ Q)
      (localResidual U ν hν (g₀ + gb) Q + localResidual U ν hν g₀ Q))
  unfold localPolarizationMoment
  rw [← integral_sub hP₁ hP₀, ← integral_sub hF hR]
  apply integral_congr_ae
  filter_upwards with a
  change ν * inner ℝ
      (localGradient U ν hν (A₀.toFun a + Ab.toFun a) Q -
        localResidual U ν hν (A₀.toFun a + Ab.toFun a) Q)
      (localGradient U ν hν (A₀.toFun a + Ab.toFun a) Q +
        localResidual U ν hν (A₀.toFun a + Ab.toFun a) Q) -
    ν * inner ℝ
      (localGradient U ν hν (A₀.toFun a) Q - localResidual U ν hν (A₀.toFun a) Q)
      (localGradient U ν hν (A₀.toFun a) Q + localResidual U ν hν (A₀.toFun a) Q) = _
  simp only [inner_sub_left, inner_add_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (localResidual U ν hν (A₀.toFun a + Ab.toFun a) Q)
      (localGradient U ν hν (A₀.toFun a + Ab.toFun a) Q),
    real_inner_comm (localResidual U ν hν (A₀.toFun a) Q)
      (localGradient U ν hν (A₀.toFun a) Q),
    real_inner_comm (localGradient U ν hν (A₀.toFun a) Q)
      (localGradient U ν hν (A₀.toFun a + Ab.toFun a) Q),
    real_inner_comm (localResidual U ν hν (A₀.toFun a) Q)
      (localResidual U ν hν (A₀.toFun a + Ab.toFun a) Q)]
  ring

/-- Weighted Hilbert-space Cauchy--Schwarz for the increment/sum pairing used
in polarization transport. The two nonnegative radicands are kept separate. -/
lemma abs_integral_nu_inner_sub_add_le
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure α) (ν : ℝ) (hν : 0 < ν) (F₀ F₁ : α → E)
    (hD : Integrable (fun a => ν * ‖F₁ a - F₀ a‖ ^ 2) μ)
    (hS : Integrable (fun a => ν * ‖F₁ a + F₀ a‖ ^ 2) μ) :
    |∫ a, ν * inner ℝ (F₁ a - F₀ a) (F₁ a + F₀ a) ∂μ| ≤
      Real.sqrt (ν * ∫ a, ‖F₁ a - F₀ a‖ ^ 2 ∂μ) *
        Real.sqrt (ν * ∫ a, ‖F₁ a + F₀ a‖ ^ 2 ∂μ) := by
  let D : α → ℝ := fun a => ν * ‖F₁ a - F₀ a‖ ^ 2
  let S : α → ℝ := fun a => ν * ‖F₁ a + F₀ a‖ ^ 2
  let e : α → ℝ := fun a => ν * inner ℝ (F₁ a - F₀ a) (F₁ a + F₀ a)
  have hD0 : 0 ≤ᵐ[μ] D := ae_of_all _ (fun a => mul_nonneg hν.le (sq_nonneg _))
  have hS0 : 0 ≤ᵐ[μ] S := ae_of_all _ (fun a => mul_nonneg hν.le (sq_nonneg _))
  have he : ∀ᵐ a ∂μ, |e a| ≤ Real.sqrt (D a) * Real.sqrt (S a) := by
    filter_upwards with a
    let x := F₁ a - F₀ a
    let y := F₁ a + F₀ a
    have hprod : Real.sqrt (D a) * Real.sqrt (S a) = ν * ‖x‖ * ‖y‖ := by
      rw [← Real.sqrt_mul (mul_nonneg hν.le (sq_nonneg _))]
      have hsq : D a * S a = (ν * ‖x‖ * ‖y‖) ^ 2 := by
        dsimp [D, S, x, y]
        ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    change |ν * inner ℝ x y| ≤ _
    rw [hprod, abs_mul, abs_of_pos hν]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) hν.le
  have hcs := InfiniteVolume.StationaryCellTrial.abs_integral_le_sqrt_integral_mul_sqrt_integral
    hD hS hD0 hS0 he
  change |∫ a, e a ∂μ| ≤ Real.sqrt (∫ a, D a ∂μ) * Real.sqrt (∫ a, S a ∂μ) at hcs
  dsimp [D, S, e] at hcs
  simpa only [integral_const_mul] using hcs

/-- **Polarization response to an actual band update.** The signed increment
is bounded by two separate channels. The first radicand in each product is a
genuine complete/old-potential band budget; the second is the actual old/new
sum energy. No sign cancellation is asserted and no residual-smallness or
`d≤1` premise is used. -/
theorem abs_localPolarizationMoment_successor_sub_le
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A₀ Ab : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    |localPolarizationMoment U (successorCellDataMap A₀ Ab) μ ν hν Q -
        localPolarizationMoment U A₀ μ ν hν Q| ≤
      Real.sqrt (ν⁻¹ * cellBandForcingMoment U A₀ Ab μ ν hν Q) *
        Real.sqrt (2 * ν *
          (localGradientMoment U (successorCellDataMap A₀ Ab) μ ν hν Q +
            localGradientMoment U A₀ μ ν hν Q)) +
      Real.sqrt (2 * ν⁻¹ *
        (cellBandForcingMoment U A₀ Ab μ ν hν Q +
          cellBandPotentialForcingMoment U A₀ Ab μ ν hν Q)) *
        Real.sqrt (2 * ν *
          (localResidualMoment U (successorCellDataMap A₀ Ab) μ ν hν Q +
            localResidualMoment U A₀ μ ν hν Q)) := by
  let g₁ : α → Rect.Face U → ℝ := fun a => A₀.toFun a + Ab.toFun a
  let F₀ : α → Rect.EdgeField U := fun a => localGradient U ν hν (A₀.toFun a) Q
  let F₁ : α → Rect.EdgeField U := fun a => localGradient U ν hν (g₁ a) Q
  let R₀ : α → Rect.EdgeField U := fun a => localResidual U ν hν (A₀.toFun a) Q
  let R₁ : α → Rect.EdgeField U := fun a => localResidual U ν hν (g₁ a) Q
  have hFd : Integrable (fun a => ν * ‖F₁ a - F₀ a‖ ^ 2) μ :=
    pair_integrable (A₀ := A₀) (Ab := Ab) (fun g₀ gb => ν *
      ‖localGradient U ν hν (g₀ + gb) Q - localGradient U ν hν g₀ Q‖ ^ 2)
  have hFs : Integrable (fun a => ν * ‖F₁ a + F₀ a‖ ^ 2) μ :=
    pair_integrable (A₀ := A₀) (Ab := Ab) (fun g₀ gb => ν *
      ‖localGradient U ν hν (g₀ + gb) Q + localGradient U ν hν g₀ Q‖ ^ 2)
  have hRd : Integrable (fun a => ν * ‖R₁ a - R₀ a‖ ^ 2) μ :=
    pair_integrable (A₀ := A₀) (Ab := Ab) (fun g₀ gb => ν *
      ‖localResidual U ν hν (g₀ + gb) Q - localResidual U ν hν g₀ Q‖ ^ 2)
  have hRs : Integrable (fun a => ν * ‖R₁ a + R₀ a‖ ^ 2) μ :=
    pair_integrable (A₀ := A₀) (Ab := Ab) (fun g₀ gb => ν *
      ‖localResidual U ν hν (g₀ + gb) Q + localResidual U ν hν g₀ Q‖ ^ 2)
  have hIF₀ := abs_integral_nu_inner_sub_add_le μ ν hν F₀ F₁ hFd hFs
  have hIR₀ := abs_integral_nu_inner_sub_add_le μ ν hν R₀ R₁ hRd hRs
  have hF₁sq : Integrable (fun a => ‖F₁ a‖ ^ 2) μ :=
    pair_integrable (A₀ := A₀) (Ab := Ab) (fun g₀ gb =>
      ‖localGradient U ν hν (g₀ + gb) Q‖ ^ 2)
  have hF₀sq : Integrable (fun a => ‖F₀ a‖ ^ 2) μ :=
    A₀.integrable_comp (fun g => ‖localGradient U ν hν g Q‖ ^ 2)
  have hR₁sq : Integrable (fun a => ‖R₁ a‖ ^ 2) μ :=
    pair_integrable (A₀ := A₀) (Ab := Ab) (fun g₀ gb =>
      ‖localResidual U ν hν (g₀ + gb) Q‖ ^ 2)
  have hR₀sq : Integrable (fun a => ‖R₀ a‖ ^ 2) μ :=
    A₀.integrable_comp (fun g => ‖localResidual U ν hν g Q‖ ^ 2)
  have hFGeq : (∫ a, ‖F₁ a - F₀ a‖ ^ 2 ∂μ) =
      cellDirichletDifferenceIntegral U A₀.toFun g₁ μ ν hν Q := by
    unfold cellDirichletDifferenceIntegral
    apply integral_congr_ae
    filter_upwards with a
    exact congrArg (fun X => ‖X‖ ^ 2)
      (dirichletGradient_localPotential_sub U ν hν (A₀.toFun a) (g₁ a) Q).symm
  have hGb := cellDirichletDifferenceIntegral_le_bandForcing U A₀ Ab μ ν hν Q
  rw [← hFGeq] at hGb
  have hFG : ν * (∫ a, ‖F₁ a - F₀ a‖ ^ 2 ∂μ) ≤
      ν⁻¹ * cellBandForcingMoment U A₀ Ab μ ν hν Q := by
    calc
      ν * (∫ a, ‖F₁ a - F₀ a‖ ^ 2 ∂μ) ≤
          ν * ((ν⁻¹) ^ 2 * cellBandForcingMoment U A₀ Ab μ ν hν Q) :=
        mul_le_mul_of_nonneg_left hGb hν.le
      _ = _ := by field_simp [hν.ne']
  have hRdim : (∫ a, ‖R₁ a - R₀ a‖ ^ 2 ∂μ) =
      cellNormalizedResidualDifferenceMoment U A₀ Ab μ ν hν Q := rfl
  have hRb := cellNormalizedResidualDifferenceMoment_le_bandForcing U A₀ Ab μ ν hν Q
  rw [← hRdim] at hRb
  have hRD : ν * (∫ a, ‖R₁ a - R₀ a‖ ^ 2 ∂μ) ≤
      2 * ν⁻¹ * (cellBandForcingMoment U A₀ Ab μ ν hν Q +
        cellBandPotentialForcingMoment U A₀ Ab μ ν hν Q) := by
    calc
      ν * (∫ a, ‖R₁ a - R₀ a‖ ^ 2 ∂μ) ≤
          ν * (2 * (ν⁻¹) ^ 2 * (cellBandForcingMoment U A₀ Ab μ ν hν Q +
            cellBandPotentialForcingMoment U A₀ Ab μ ν hν Q)) :=
        mul_le_mul_of_nonneg_left hRb hν.le
      _ = _ := by field_simp [hν.ne']
  have hFS : ν * (∫ a, ‖F₁ a + F₀ a‖ ^ 2 ∂μ) ≤
      2 * ν * (localGradientMoment U (successorCellDataMap A₀ Ab) μ ν hν Q +
        localGradientMoment U A₀ μ ν hν Q) := by
    have hright : Integrable (fun a => 2 * ν * (‖F₁ a‖ ^ 2 + ‖F₀ a‖ ^ 2)) μ :=
      (hF₁sq.add hF₀sq).const_mul _
    calc
      ν * (∫ a, ‖F₁ a + F₀ a‖ ^ 2 ∂μ) = ∫ a, ν * ‖F₁ a + F₀ a‖ ^ 2 ∂μ := by
        rw [integral_const_mul]
      _ ≤ ∫ a, 2 * ν * (‖F₁ a‖ ^ 2 + ‖F₀ a‖ ^ 2) ∂μ := by
        apply integral_mono hFs hright
        intro a
        dsimp only
        have hs : (‖F₁ a‖ + ‖F₀ a‖) ^ 2 ≤
            2 * (‖F₁ a‖ ^ 2 + ‖F₀ a‖ ^ 2) := add_sq_le
        have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F₁ a) (F₀ a)) 2
        calc
          ν * ‖F₁ a + F₀ a‖ ^ 2 ≤ ν * (‖F₁ a‖ + ‖F₀ a‖) ^ 2 :=
            mul_le_mul_of_nonneg_left ht hν.le
          _ ≤ ν * (2 * (‖F₁ a‖ ^ 2 + ‖F₀ a‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hs hν.le
          _ = _ := by ring
      _ = _ := by
        unfold localGradientMoment
        rw [integral_const_mul, integral_add hF₁sq hF₀sq]
        simp only [F₁, F₀, g₁, successorCellDataMap_toFun]
  have hRS : ν * (∫ a, ‖R₁ a + R₀ a‖ ^ 2 ∂μ) ≤
      2 * ν * (localResidualMoment U (successorCellDataMap A₀ Ab) μ ν hν Q +
        localResidualMoment U A₀ μ ν hν Q) := by
    have hright : Integrable (fun a => 2 * ν * (‖R₁ a‖ ^ 2 + ‖R₀ a‖ ^ 2)) μ :=
      (hR₁sq.add hR₀sq).const_mul _
    calc
      ν * (∫ a, ‖R₁ a + R₀ a‖ ^ 2 ∂μ) = ∫ a, ν * ‖R₁ a + R₀ a‖ ^ 2 ∂μ := by
        rw [integral_const_mul]
      _ ≤ ∫ a, 2 * ν * (‖R₁ a‖ ^ 2 + ‖R₀ a‖ ^ 2) ∂μ := by
        apply integral_mono hRs hright
        intro a
        dsimp only
        have hs : (‖R₁ a‖ + ‖R₀ a‖) ^ 2 ≤
            2 * (‖R₁ a‖ ^ 2 + ‖R₀ a‖ ^ 2) := add_sq_le
        have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (R₁ a) (R₀ a)) 2
        calc
          ν * ‖R₁ a + R₀ a‖ ^ 2 ≤ ν * (‖R₁ a‖ + ‖R₀ a‖) ^ 2 :=
            mul_le_mul_of_nonneg_left ht hν.le
          _ ≤ ν * (2 * (‖R₁ a‖ ^ 2 + ‖R₀ a‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hs hν.le
          _ = _ := by ring
      _ = _ := by
        unfold localResidualMoment
        rw [integral_const_mul, integral_add hR₁sq hR₀sq]
        simp only [R₁, R₀, g₁, successorCellDataMap_toFun]
  have hIF : |∫ a, ν * inner ℝ (F₁ a - F₀ a) (F₁ a + F₀ a) ∂μ| ≤
      Real.sqrt (ν⁻¹ * cellBandForcingMoment U A₀ Ab μ ν hν Q) *
        Real.sqrt (2 * ν *
          (localGradientMoment U (successorCellDataMap A₀ Ab) μ ν hν Q +
            localGradientMoment U A₀ μ ν hν Q)) := by
    apply hIF₀.trans
    exact mul_le_mul (Real.sqrt_le_sqrt hFG) (Real.sqrt_le_sqrt hFS)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hIR : |∫ a, ν * inner ℝ (R₁ a - R₀ a) (R₁ a + R₀ a) ∂μ| ≤
      Real.sqrt (2 * ν⁻¹ *
        (cellBandForcingMoment U A₀ Ab μ ν hν Q +
          cellBandPotentialForcingMoment U A₀ Ab μ ν hν Q)) *
        Real.sqrt (2 * ν *
          (localResidualMoment U (successorCellDataMap A₀ Ab) μ ν hν Q +
            localResidualMoment U A₀ μ ν hν Q)) := by
    apply hIR₀.trans
    exact mul_le_mul (Real.sqrt_le_sqrt hRD) (Real.sqrt_le_sqrt hRS)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [localPolarizationMoment_successor_sub_eq]
  change |(∫ a, ν * inner ℝ (F₁ a - F₀ a) (F₁ a + F₀ a) ∂μ) -
    ∫ a, ν * inner ℝ (R₁ a - R₀ a) (R₁ a + R₀ a) ∂μ| ≤ _
  exact (abs_sub _ _).trans (add_le_add hIF hIR)

/-- Complete band forcing for arbitrary cell-data functions, without a
finite-range representative. -/
def bandForcingIntegral {α : Type*} [MeasurableSpace α] (U : Rect)
    (g₀ gb : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) : ℝ :=
  ∫ a, localBandForcingSq U ν hν (g₀ a) (gb a) Q ∂μ

/-- Old-potential part of `bandForcingIntegral`. -/
def bandPotentialForcingIntegral {α : Type*} [MeasurableSpace α] (U : Rect)
    (g₀ gb : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) : ℝ :=
  ∫ a, localBandPotentialForcingSq U ν hν (g₀ a) (gb a) Q ∂μ

/-- Normalized-residual increment for arbitrary old and new cell data. -/
def normalizedResidualDifferenceIntegral {α : Type*} [MeasurableSpace α]
    (U : Rect) (g₀ g₁ : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) : ℝ :=
  ∫ a, ‖localResidual U ν hν (g₁ a) Q - localResidual U ν hν (g₀ a) Q‖ ^ 2 ∂μ

/-- Local `F-R` increment for arbitrary old and new cell data. -/
def dualResidualDifferenceIntegral {α : Type*} [MeasurableSpace α]
    (U : Rect) (g₀ g₁ : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) : ℝ :=
  ∫ a, ‖(localGradient U ν hν (g₁ a) Q - localResidual U ν hν (g₁ a) Q) -
    (localGradient U ν hν (g₀ a) Q - localResidual U ν hν (g₀ a) Q)‖ ^ 2 ∂μ

/-- Function-level massive response theorem. The three hypotheses are only
integrability of the literal difference and source observables; there is no
smallness or statistical-independence premise. -/
theorem cellMassivePrimalDifferenceIntegral_le_bandForcing_of_integrable
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (g₀ gb g₁ : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) {lambda : ℝ} (hlambda : 0 ≤ lambda)
    (hsum : ∀ a, g₁ a = g₀ a + gb a)
    (hVi : Integrable (fun a => Rect.vertexInner U
      (localPotential U ν hν (g₁ a) Q - localPotential U ν hν (g₀ a) Q).1
      (localPotential U ν hν (g₁ a) Q - localPotential U ν hν (g₀ a) Q).1) μ)
    (hGi : Integrable (fun a => ‖Rect.dirichletGradient U
      (localPotential U ν hν (g₁ a) Q - localPotential U ν hν (g₀ a) Q)‖ ^ 2) μ)
    (hB : Integrable (fun a => localBandForcingSq U ν hν (g₀ a) (gb a) Q) μ) :
    cellMassivePrimalDifferenceIntegral U g₀ g₁ μ ν hν Q lambda ≤
      (2 * lambda * (U.m : ℝ) ^ 2 + ν) * (ν⁻¹) ^ 2 *
        bandForcingIntegral U g₀ gb μ ν hν Q := by
  have hp : (∫ a, Rect.vertexInner U
      (localPotential U ν hν (g₁ a) Q - localPotential U ν hν (g₀ a) Q).1
      (localPotential U ν hν (g₁ a) Q - localPotential U ν hν (g₀ a) Q).1 ∂μ) ≤
      (U.m : ℝ) ^ 2 * cellDirichletDifferenceIntegral U g₀ g₁ μ ν hν Q := by
    unfold cellDirichletDifferenceIntegral
    rw [← integral_const_mul]
    apply integral_mono hVi (hGi.const_mul _)
    intro a
    exact FiniteCell.Response.Grid.dirichlet_poincare_horizontal U _
  have hb : cellDirichletDifferenceIntegral U g₀ g₁ μ ν hν Q ≤
      (ν⁻¹) ^ 2 * bandForcingIntegral U g₀ gb μ ν hν Q := by
    unfold cellDirichletDifferenceIntegral bandForcingIntegral
    rw [← integral_const_mul]
    apply integral_mono hGi (hB.const_mul _)
    intro a
    dsimp only
    rw [hsum a]
    change ‖Rect.dirichletGradient U (localPotential U ν hν
      (fun f => g₀ a f + gb a f) Q - localPotential U ν hν (g₀ a) Q)‖ ^ 2 ≤ _
    simpa only [localBandForcingSq] using
      (local_dirichletGradient_sub_sq_le_inv_sq_mul_band_forcing
        U ν hν (g₀ a) (gb a) Q)
  unfold cellMassivePrimalDifferenceIntegral
  calc
    2 * lambda * (∫ a, Rect.vertexInner U
        (localPotential U ν hν (g₁ a) Q - localPotential U ν hν (g₀ a) Q).1
        (localPotential U ν hν (g₁ a) Q - localPotential U ν hν (g₀ a) Q).1 ∂μ) +
        ν * cellDirichletDifferenceIntegral U g₀ g₁ μ ν hν Q ≤
        2 * lambda * ((U.m : ℝ) ^ 2 *
          cellDirichletDifferenceIntegral U g₀ g₁ μ ν hν Q) +
        ν * cellDirichletDifferenceIntegral U g₀ g₁ μ ν hν Q := by
      exact add_le_add (mul_le_mul_of_nonneg_left hp (by positivity)) le_rfl
    _ = (2 * lambda * (U.m : ℝ) ^ 2 + ν) *
        cellDirichletDifferenceIntegral U g₀ g₁ μ ν hν Q := by ring
    _ ≤ (2 * lambda * (U.m : ℝ) ^ 2 + ν) *
        ((ν⁻¹) ^ 2 * bandForcingIntegral U g₀ gb μ ν hν Q) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

/-- Function-level normalized-residual estimate. -/
theorem normalizedResidualDifferenceIntegral_le_bandForcing_of_integrable
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (g₀ gb g₁ : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    (hsum : ∀ a, g₁ a = g₀ a + gb a)
    (hR : Integrable (fun a => ‖localResidual U ν hν (g₁ a) Q -
      localResidual U ν hν (g₀ a) Q‖ ^ 2) μ)
    (hB : Integrable (fun a => localBandForcingSq U ν hν (g₀ a) (gb a) Q) μ)
    (hF : Integrable (fun a => localBandPotentialForcingSq U ν hν (g₀ a) (gb a) Q) μ) :
    normalizedResidualDifferenceIntegral U g₀ g₁ μ ν hν Q ≤
      2 * (ν⁻¹) ^ 2 * (bandForcingIntegral U g₀ gb μ ν hν Q +
        bandPotentialForcingIntegral U g₀ gb μ ν hν Q) := by
  unfold normalizedResidualDifferenceIntegral bandForcingIntegral
    bandPotentialForcingIntegral
  rw [← integral_add hB hF, ← integral_const_mul]
  apply integral_mono hR ((hB.add hF).const_mul _)
  intro a
  dsimp only
  rw [hsum a]
  exact local_normalizedResidual_sub_sq_le_bandForcing U ν hν _ _ Q

/-- Function-level local dual-residual estimate. -/
theorem dualResidualDifferenceIntegral_le_bandForcing_of_integrable
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (g₀ gb g₁ : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    (hsum : ∀ a, g₁ a = g₀ a + gb a)
    (hD : Integrable (fun a => ‖(localGradient U ν hν (g₁ a) Q -
      localResidual U ν hν (g₁ a) Q) - (localGradient U ν hν (g₀ a) Q -
      localResidual U ν hν (g₀ a) Q)‖ ^ 2) μ)
    (hB : Integrable (fun a => localBandForcingSq U ν hν (g₀ a) (gb a) Q) μ)
    (hF : Integrable (fun a => localBandPotentialForcingSq U ν hν (g₀ a) (gb a) Q) μ) :
    dualResidualDifferenceIntegral U g₀ g₁ μ ν hν Q ≤
      2 * (ν⁻¹) ^ 2 * (3 * bandForcingIntegral U g₀ gb μ ν hν Q +
        2 * bandPotentialForcingIntegral U g₀ gb μ ν hν Q) := by
  calc
    dualResidualDifferenceIntegral U g₀ g₁ μ ν hν Q ≤
        ∫ a, 2 * (ν⁻¹) ^ 2 * (3 * localBandForcingSq U ν hν (g₀ a) (gb a) Q +
          2 * localBandPotentialForcingSq U ν hν (g₀ a) (gb a) Q) ∂μ := by
      unfold dualResidualDifferenceIntegral
      apply integral_mono hD (((hB.const_mul 3).add (hF.const_mul 2)).const_mul _)
      intro a
      dsimp only
      rw [hsum a]
      exact local_dualResidual_sub_sq_le_bandForcing U ν hν _ _ Q
    _ = 2 * (ν⁻¹) ^ 2 * (3 * bandForcingIntegral U g₀ gb μ ν hν Q +
        2 * bandPotentialForcingIntegral U g₀ gb μ ν hν Q) := by
      unfold bandForcingIntegral bandPotentialForcingIntegral
      simp_rw [integral_const_mul]
      rw [integral_add (hB.const_mul 3) (hF.const_mul 2)]
      simp only [integral_const_mul]

/-- The new cumulative normalized cell datum is exactly the old datum plus
the next actual normalized dyadic band, at every sample and face. -/
theorem cumulativeAugmentedSuccessor_cellData_eq_old_add_band
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (a : PhaseAugmented.Ω × GridOffset U) :
    augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a 0 =
      augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0 +
        normalizedPhaseCellFaceData (AEActualBandData.dyadicBand D hfinite (N + 1))
          a.1.2 U a.2 0 a.1.1 := by
  funext f
  exact cumulativeNormalizedPhaseCellFaceData_succ_apply D hfinite N U a 0 f

/-- **Literal native cumulative massive response.** This is the bounded
augmented-corner-free version: old and new data are the actual cumulative
normalized fields at cutoffs `N` and `N+1`, and `gb` is the actual next dyadic
band. Integrability of the displayed observables is retained explicitly; no
finite-range map or absolute-band smallness statement is inserted. -/
theorem cumulativeAugmentedSuccessor_massivePrimalDifference_le_bandForcing
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    {lambda : ℝ} (hlambda : 0 ≤ lambda)
    (hVi : Integrable (fun a : PhaseAugmented.Ω × GridOffset U => Rect.vertexInner U
      (localPotential U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a 0) Q -
       localPotential U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0) Q).1
      (localPotential U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a 0) Q -
       localPotential U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0) Q).1)
      ((law D).prod (offsetLaw U)))
    (hGi : Integrable (fun a : PhaseAugmented.Ω × GridOffset U =>
      ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a 0) Q -
       localPotential U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0) Q)‖ ^ 2)
      ((law D).prod (offsetLaw U)))
    (hB : Integrable (fun a : PhaseAugmented.Ω × GridOffset U =>
      localBandForcingSq U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0)
        (normalizedPhaseCellFaceData (AEActualBandData.dyadicBand D hfinite (N + 1))
          a.1.2 U a.2 0 a.1.1) Q) ((law D).prod (offsetLaw U))) :
    cellMassivePrimalDifferenceIntegral U
      (fun a : PhaseAugmented.Ω × GridOffset U =>
        augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0)
      (fun a => augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a 0)
      ((law D).prod (offsetLaw U)) ν hν Q lambda ≤
    (2 * lambda * (U.m : ℝ) ^ 2 + ν) * (ν⁻¹) ^ 2 *
      bandForcingIntegral U
        (fun a : PhaseAugmented.Ω × GridOffset U =>
          augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0)
        (fun a => normalizedPhaseCellFaceData
          (AEActualBandData.dyadicBand D hfinite (N + 1)) a.1.2 U a.2 0 a.1.1)
        ((law D).prod (offsetLaw U)) ν hν Q := by
  exact cellMassivePrimalDifferenceIntegral_le_bandForcing_of_integrable
    U _ _ _ _ ν hν Q hlambda
    (fun a => cumulativeAugmentedSuccessor_cellData_eq_old_add_band D hfinite N U a)
    hVi hGi hB

/-- Literal native normalized-residual response at a successor cutoff. -/
theorem cumulativeAugmentedSuccessor_normalizedResidualDifference_le_bandForcing
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    (hR : Integrable (fun a : PhaseAugmented.Ω × GridOffset U =>
      ‖localResidual U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a 0) Q -
       localResidual U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0) Q‖ ^ 2)
      ((law D).prod (offsetLaw U)))
    (hB : Integrable (fun a : PhaseAugmented.Ω × GridOffset U =>
      localBandForcingSq U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0)
        (normalizedPhaseCellFaceData (AEActualBandData.dyadicBand D hfinite (N + 1))
          a.1.2 U a.2 0 a.1.1) Q) ((law D).prod (offsetLaw U)))
    (hF : Integrable (fun a : PhaseAugmented.Ω × GridOffset U =>
      localBandPotentialForcingSq U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0)
        (normalizedPhaseCellFaceData (AEActualBandData.dyadicBand D hfinite (N + 1))
          a.1.2 U a.2 0 a.1.1) Q) ((law D).prod (offsetLaw U))) :
    normalizedResidualDifferenceIntegral U
      (fun a : PhaseAugmented.Ω × GridOffset U =>
        augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0)
      (fun a => augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a 0)
      ((law D).prod (offsetLaw U)) ν hν Q ≤
    2 * (ν⁻¹) ^ 2 *
      (bandForcingIntegral U
        (fun a : PhaseAugmented.Ω × GridOffset U =>
          augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0)
        (fun a => normalizedPhaseCellFaceData
          (AEActualBandData.dyadicBand D hfinite (N + 1)) a.1.2 U a.2 0 a.1.1)
        ((law D).prod (offsetLaw U)) ν hν Q +
      bandPotentialForcingIntegral U
        (fun a : PhaseAugmented.Ω × GridOffset U =>
          augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0)
        (fun a => normalizedPhaseCellFaceData
          (AEActualBandData.dyadicBand D hfinite (N + 1)) a.1.2 U a.2 0 a.1.1)
        ((law D).prod (offsetLaw U)) ν hν Q) := by
  exact normalizedResidualDifferenceIntegral_le_bandForcing_of_integrable
    U _ _ _ _ ν hν Q
    (fun a => cumulativeAugmentedSuccessor_cellData_eq_old_add_band D hfinite N U a)
    hR hB hF

/-- Literal native local dual-residual response at a successor cutoff. The
boundary-glued current and its seam/transverse decomposition remain separate
objects and are not claimed to be bounded here. -/
theorem cumulativeAugmentedSuccessor_dualResidualDifference_le_bandForcing
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    (hD : Integrable (fun a : PhaseAugmented.Ω × GridOffset U =>
      ‖(localGradient U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a 0) Q -
       localResidual U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a 0) Q) -
       (localGradient U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0) Q -
       localResidual U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0) Q)‖ ^ 2)
      ((law D).prod (offsetLaw U)))
    (hB : Integrable (fun a : PhaseAugmented.Ω × GridOffset U =>
      localBandForcingSq U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0)
        (normalizedPhaseCellFaceData (AEActualBandData.dyadicBand D hfinite (N + 1))
          a.1.2 U a.2 0 a.1.1) Q) ((law D).prod (offsetLaw U)))
    (hF : Integrable (fun a : PhaseAugmented.Ω × GridOffset U =>
      localBandPotentialForcingSq U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0)
        (normalizedPhaseCellFaceData (AEActualBandData.dyadicBand D hfinite (N + 1))
          a.1.2 U a.2 0 a.1.1) Q) ((law D).prod (offsetLaw U))) :
    dualResidualDifferenceIntegral U
      (fun a : PhaseAugmented.Ω × GridOffset U =>
        augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0)
      (fun a => augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a 0)
      ((law D).prod (offsetLaw U)) ν hν Q ≤
    2 * (ν⁻¹) ^ 2 *
      (3 * bandForcingIntegral U
        (fun a : PhaseAugmented.Ω × GridOffset U =>
          augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0)
        (fun a => normalizedPhaseCellFaceData
          (AEActualBandData.dyadicBand D hfinite (N + 1)) a.1.2 U a.2 0 a.1.1)
        ((law D).prod (offsetLaw U)) ν hν Q +
      2 * bandPotentialForcingIntegral U
        (fun a : PhaseAugmented.Ω × GridOffset U =>
          augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0)
        (fun a => normalizedPhaseCellFaceData
          (AEActualBandData.dyadicBand D hfinite (N + 1)) a.1.2 U a.2 0 a.1.1)
        ((law D).prod (offsetLaw U)) ν hν Q) := by
  exact dualResidualDifferenceIntegral_le_bandForcing_of_integrable
    U _ _ _ _ ν hν Q
    (fun a => cumulativeAugmentedSuccessor_cellData_eq_old_add_band D hfinite N U a)
    hD hB hF

end

end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.MassiveResponse
