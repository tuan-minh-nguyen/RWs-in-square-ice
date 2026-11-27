/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AESaturatedFairLocalMass
import SquareIce.InfiniteVolume.NativeTiledTrialU4
import SquareIce.Probability.TiledCorrectorQbrsumResidualOccupation

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Exact massive-primal and residual polarization assembly

The local cell identities are combined without discarding the signed
polarization `ν⟪F-R,F+R⟫`.  In particular the massive corrector energy is
not treated as just another nonnegative residual.  A separate Cauchy--Schwarz
bound controls that signed term by the exact difference and sum energies.

The second part identifies the complete current/seam/transverse assembly on
the original phase-augmented carrier with twice the full local difference
moment.  This is the normalization needed when the two directional residual
decompositions are added.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.CelisoDuality.AEChangingCellResidual.FullMassiveAssembly

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoDuality.AEChangingCellResidual.LocalMass
open SquareIce.CelisoDuality.AEChangingCellResidual.ResidualSemantics
open SquareIce.CelisoDuality.AESaturatedFairLocalMass

noncomputable section

/-- The signed polarization of the minimizing potential field and its physical
residual.  It equals `ν(‖F‖²-‖R‖²)` after integration; it is not assumed to
be nonnegative or small. -/
def localPolarizationMoment {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : ℝ :=
  ∫ a, ν * inner ℝ
    (localGradient U ν hν (A.toFun a) P - localResidual U ν hν (A.toFun a) P)
    (localGradient U ν hν (A.toFun a) P + localResidual U ν hν (A.toFun a) P) ∂μ

/-- The residual-sum second moment, with the same `ν` weight as the cell
energy.  Parallelogram addition relates it exactly to the coarse response. -/
def localSumMoment {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : ℝ :=
  ∫ a, ν * ‖localGradient U ν hν (A.toFun a) P +
    localResidual U ν hν (A.toFun a) P‖ ^ 2 ∂μ

/-- The signed polarization is exactly the weighted potential-minus-residual
energy.  Both mixed inner products cancel, with their signs retained. -/
theorem localPolarizationMoment_eq_gradient_sub_residual
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    localPolarizationMoment U A μ ν hν P =
      ν * (localGradientMoment U A μ ν hν P -
        localResidualMoment U A μ ν hν P) := by
  have hF : Integrable (fun a => ‖localGradient U ν hν (A.toFun a) P‖ ^ 2) μ :=
    A.integrable_comp (fun g => ‖localGradient U ν hν g P‖ ^ 2)
  have hR : Integrable (fun a => ‖localResidual U ν hν (A.toFun a) P‖ ^ 2) μ :=
    A.integrable_comp (fun g => ‖localResidual U ν hν g P‖ ^ 2)
  unfold localPolarizationMoment localGradientMoment localResidualMoment
  rw [← integral_sub hF hR, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  simp only [inner_sub_left, inner_add_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (localResidual U ν hν (A.toFun a) P)
    (localGradient U ν hν (A.toFun a) P)]
  ring

/-- Exact parallelogram identity for difference and sum energies.  The right
side is twice the integrated coarse quadratic. -/
theorem weighted_difference_add_sum_eq_two_mul_coarse
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ν * localDifferenceMoment U A μ ν hν P + localSumMoment U A μ ν hν P =
      2 * ∫ a, inner ℝ P (CelisoDuality.cellCoarse U (A.toFun a) ν hν P) ∂μ := by
  have hD : Integrable (fun a => ν * ‖localGradient U ν hν (A.toFun a) P -
      localResidual U ν hν (A.toFun a) P‖ ^ 2) μ :=
    A.integrable_comp (fun g => ν * ‖localGradient U ν hν g P -
      localResidual U ν hν g P‖ ^ 2)
  have hS : Integrable (fun a => ν * ‖localGradient U ν hν (A.toFun a) P +
      localResidual U ν hν (A.toFun a) P‖ ^ 2) μ :=
    A.integrable_comp (fun g => ν * ‖localGradient U ν hν g P +
      localResidual U ν hν g P‖ ^ 2)
  have hE := localEnergy_eq_integral_cellCoarse U A μ ν hν P
  unfold localDifferenceMoment localSumMoment
  rw [← integral_const_mul, ← integral_add hD hS]
  calc
    (∫ a, (ν * ‖localGradient U ν hν (A.toFun a) P -
          localResidual U ν hν (A.toFun a) P‖ ^ 2 +
        ν * ‖localGradient U ν hν (A.toFun a) P +
          localResidual U ν hν (A.toFun a) P‖ ^ 2) ∂μ) =
        ∫ a, 2 * ν * (‖localGradient U ν hν (A.toFun a) P‖ ^ 2 +
          ‖localResidual U ν hν (A.toFun a) P‖ ^ 2) ∂μ := by
      apply integral_congr_ae
      filter_upwards with a
      rw [norm_sub_sq_real, norm_add_sq_real]
      ring
    _ = 2 * (ν * (localGradientMoment U A μ ν hν P +
        localResidualMoment U A μ ν hν P)) := by
      have hF : Integrable (fun a => ‖localGradient U ν hν (A.toFun a) P‖ ^ 2) μ :=
        A.integrable_comp (fun g => ‖localGradient U ν hν g P‖ ^ 2)
      have hR : Integrable (fun a => ‖localResidual U ν hν (A.toFun a) P‖ ^ 2) μ :=
        A.integrable_comp (fun g => ‖localResidual U ν hν g P‖ ^ 2)
      rw [integral_const_mul]
      unfold localGradientMoment localResidualMoment
      rw [integral_add hF hR]
      ring
    _ = _ := by rw [hE]

/-- The sum energy is twice the coarse response minus the dual-residual
difference energy. -/
theorem localSumMoment_eq_two_mul_coarse_sub_weighted_difference
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    localSumMoment U A μ ν hν P =
      2 * (∫ a, inner ℝ P (CelisoDuality.cellCoarse U (A.toFun a) ν hν P) ∂μ) -
        ν * localDifferenceMoment U A μ ν hν P := by
  have h := weighted_difference_add_sum_eq_two_mul_coarse U A μ ν hν P
  linarith

/-- The full minimizing-field moment decomposes into the zero-boundary
corrector moment and the datum moment.  Zero mean of the corrector supplies
exact orthogonality, so there is no leftover mixed datum/corrector term. -/
theorem weighted_localGradient_eq_cellGradient_add_datum
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ν * localGradientMoment U A μ ν hν P =
      ν * cellGradientMoment U A μ ν hν P + ν * ‖WithLp.fst P‖ ^ 2 := by
  have hF : Integrable (fun a => ν * ‖localGradient U ν hν (A.toFun a) P‖ ^ 2) μ :=
    A.integrable_comp (fun g => ν * ‖localGradient U ν hν g P‖ ^ 2)
  have hG : Integrable (fun a => ν * ‖Rect.dirichletGradient U
      (localPotential U ν hν (A.toFun a) P)‖ ^ 2) μ :=
    A.integrable_comp (fun g => ν * ‖Rect.dirichletGradient U
      (localPotential U ν hν g P)‖ ^ 2)
  unfold localGradientMoment cellGradientMoment
  rw [← integral_const_mul, ← integral_const_mul]
  calc
    (∫ a, ν * ‖localGradient U ν hν (A.toFun a) P‖ ^ 2 ∂μ) =
        ∫ a, (ν * ‖Rect.dirichletGradient U
          (localPotential U ν hν (A.toFun a) P)‖ ^ 2 +
          ν * ‖WithLp.fst P‖ ^ 2) ∂μ := by
      apply integral_congr_ae
      filter_upwards with a
      let g := A.toFun a
      let G := Rect.dirichletGradient U (localPotential U ν hν g P)
      let p := datumConstant U (WithLp.fst P)
      have hdecomp : localGradient U ν hν g P = p + G := by
        exact gradient_localPotential U ν hν g P
      have hGp : inner ℝ G p = 0 := by
        change inner ℝ (Rect.dirichletGradient U (localPotential U ν hν g P))
          (datumConstant U (WithLp.fst P)) = 0
        rw [_root_.SquareIce.InfiniteVolume.StationaryCellTrial.NativeTiledTrialU4.dirichletGradient_localPotential_eq_celmassG]
        exact FiniteCell.Response.Grid.celmassG_orthogonal U g ν hν P
      have hpG : inner ℝ p G = 0 := by rwa [real_inner_comm]
      rw [hdecomp, norm_add_sq_real, hpG,
        FiniteCell.Response.Grid.datumConstant_norm_sq]
      ring
    _ = (∫ a, ν * ‖Rect.dirichletGradient U
          (localPotential U ν hν (A.toFun a) P)‖ ^ 2 ∂μ) +
        ν * ‖WithLp.fst P‖ ^ 2 := by
      rw [integral_add hG (integrable_const _)]
      simp

/-- **Full local massive-primal decomposition.**  Besides the mass and coarse
quadratic it contains exactly half the signed polarization. -/
theorem cellMassivePrimalMoment_eq_mass_coarse_polarization
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : ℝ) (hν : 0 < ν) (P : Datum2) (lambda : ℝ) :
    cellMassivePrimalMoment U A μ ν hν P lambda =
      2 * lambda * cellPotentialMoment U A μ ν hν P +
        (1 / 2 : ℝ) *
          (∫ a, inner ℝ P (CelisoDuality.cellCoarse U (A.toFun a) ν hν P) ∂μ) -
        ν * ‖WithLp.fst P‖ ^ 2 +
        (1 / 2 : ℝ) * localPolarizationMoment U A μ ν hν P := by
  have hE := localEnergy_eq_integral_cellCoarse U A μ ν hν P
  have hP := localPolarizationMoment_eq_gradient_sub_residual U A μ ν hν P
  have hG := weighted_localGradient_eq_cellGradient_add_datum U A μ ν hν P
  unfold cellMassivePrimalMoment
  nlinarith

/-- Sharp Cauchy--Schwarz control of the signed polarization.  No `d ≤ 1`
or residual-smallness hypothesis is used. -/
theorem abs_localPolarizationMoment_le_sqrt_difference_mul_sqrt_sum
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    |localPolarizationMoment U A μ ν hν P| ≤
      Real.sqrt (ν * localDifferenceMoment U A μ ν hν P) *
        Real.sqrt (localSumMoment U A μ ν hν P) := by
  let D : α → ℝ := fun a => ν * ‖localGradient U ν hν (A.toFun a) P -
    localResidual U ν hν (A.toFun a) P‖ ^ 2
  let S : α → ℝ := fun a => ν * ‖localGradient U ν hν (A.toFun a) P +
    localResidual U ν hν (A.toFun a) P‖ ^ 2
  let e : α → ℝ := fun a => ν * inner ℝ
    (localGradient U ν hν (A.toFun a) P - localResidual U ν hν (A.toFun a) P)
    (localGradient U ν hν (A.toFun a) P + localResidual U ν hν (A.toFun a) P)
  have hD : Integrable D μ := A.integrable_comp (fun g =>
    ν * ‖localGradient U ν hν g P - localResidual U ν hν g P‖ ^ 2)
  have hS : Integrable S μ := A.integrable_comp (fun g =>
    ν * ‖localGradient U ν hν g P + localResidual U ν hν g P‖ ^ 2)
  have hD0 : 0 ≤ᵐ[μ] D := ae_of_all _ (fun a => mul_nonneg hν.le (sq_nonneg _))
  have hS0 : 0 ≤ᵐ[μ] S := ae_of_all _ (fun a => mul_nonneg hν.le (sq_nonneg _))
  have he : ∀ᵐ a ∂μ, |e a| ≤ Real.sqrt (D a) * Real.sqrt (S a) := by
    filter_upwards with a
    let x := localGradient U ν hν (A.toFun a) P - localResidual U ν hν (A.toFun a) P
    let y := localGradient U ν hν (A.toFun a) P + localResidual U ν hν (A.toFun a) P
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
  change |∫ a, e a ∂μ| ≤
    Real.sqrt (∫ a, D a ∂μ) * Real.sqrt (∫ a, S a ∂μ) at hcs
  dsimp [D, S, e] at hcs
  unfold localPolarizationMoment localDifferenceMoment localSumMoment
  simpa only [integral_const_mul, Rect.inner_eq_edgeInner] using hcs

end

end SquareIce.CelisoDuality.AEChangingCellResidual.FullMassiveAssembly


namespace SquareIce.CelisoDuality.AEChangingCellResidual.FullMassiveAssembly

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoDuality.AEChangingCellResidual.LocalMass
open SquareIce.CelisoDuality.AEChangingCellResidual.ResidualSemantics
open SquareIce.CelisoDuality.AESaturatedFairLocalMass
open SquareIce.CelisoDuality.AESaturatedFairCelener
open SquareIce.CelisoDuality.AESaturatedFairPhysical
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoReflection.AEObservableResponse

noncomputable section

/-- Adding the two directional residual decompositions gives exactly twice the
full local difference moment.  The horizontal and vertical transverse terms
are complementary energy pieces in their respective identities; they are not
an extra copy of one common residual that could be discarded. -/
theorem augmentedResidualFullSq_eq_two_mul_localDifferenceMoment
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (x : Lattice) :
    augmentedResidualFullSq B U ν hν P x =
      2 * localDifferenceMoment U (augmentedPhaseJointCellDataMap B U 0)
        ((law D).prod (offsetLaw U)) ν hν P := by
  letI : IsProbabilityMeasure (offsetLaw U) := by
    unfold offsetLaw
    infer_instance
  letI : IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by infer_instance
  have h0 := integral_residual_add_seam_add_transverse_eq_localDifference_zero
    B hs U ν hν P x
  have h1 := integral_residual_add_seam_add_transverse_eq_localDifference_one
    B hs U ν hν P x
  unfold augmentedResidualFullSq augmentedResidualCurrentSq
    augmentedResidualSeamSq augmentedResidualTransverseSq
  unfold localDifference at h0 h1
  unfold localDifferenceMoment
  simp only [augmentedPhaseJointCellDataMap_toFun]
  nlinarith

/-- The matched fair massive-primal and complete residual energy has an exact
constant part, an explicit defect part, and half the signed polarization.
The residual part contains current, both seams and both transverse energies. -/
theorem fairMatched_massivePrimal_add_fullResidual_eq
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving CelisoReflection.reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving TorusLimit.transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (i : Fin 2) (x : Lattice) (lambda : ℝ) :
    let s := fairSbar B hN ν hν
    let d := fairDefect B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect N hN
    let A := augmentedPhaseJointCellDataMap B U 0
    let μ := (law D).prod (offsetLaw U)
    cellMassivePrimalMoment U A μ ν hν P lambda +
        ν * augmentedResidualFullSq B U ν hν P x =
      2 * lambda * cellPotentialMoment U A μ ν hν P + (s - ν) +
        5 * s * d / 4 +
        (1 / 2 : ℝ) * localPolarizationMoment U A μ ν hν P := by
  dsimp only
  letI : IsProbabilityMeasure (offsetLaw (squareRect N hN)) := by
    unfold offsetLaw
    infer_instance
  letI : IsProbabilityMeasure ((law D).prod (offsetLaw (squareRect N hN))) := by
    infer_instance
  let s := fairSbar B hN ν hν
  let d := fairDefect B hN ν hν
  let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
  let P := FiniteCell.pair p (s • p)
  let U := squareRect N hN
  let A := augmentedPhaseJointCellDataMap B U 0
  let μ := (law D).prod (offsetLaw U)
  have hM := cellMassivePrimalMoment_eq_mass_coarse_polarization
    U A μ ν hν P lambda
  have hC : (∫ a, inner ℝ P (CelisoDuality.cellCoarse U (A.toFun a) ν hν P) ∂μ) =
      2 * s + s * d / 2 := by
    exact integral_fairMatchedCellCoarse_eq_celiso
      B hs hreflect htrans hrev hN ν hν i
  have hp : ‖p‖ ^ 2 = 1 := nativeAxis_norm_sq i
  have hpP : ‖WithLp.fst P‖ ^ 2 = 1 := by
    change ‖p‖ ^ 2 = 1
    exact hp
  have hR := nu_mul_fairMatchedResidualFullSq
    B hs hreflect htrans hrev hN ν hν i x
  dsimp only at hR
  rw [hC, hpP] at hM
  change ν * augmentedResidualFullSq B U ν hν P x = s * d at hR
  nlinarith

/-- Current-only form of the matched identity.  Seam and transverse terms
occur with a negative sign when moved to the statistical side; neither is
silently set to zero. -/
theorem fairMatched_massivePrimal_add_current_eq
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving CelisoReflection.reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving TorusLimit.transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (i : Fin 2) (x : Lattice) (lambda : ℝ) :
    let s := fairSbar B hN ν hν
    let d := fairDefect B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect N hN
    let A := augmentedPhaseJointCellDataMap B U 0
    let μ := (law D).prod (offsetLaw U)
    cellMassivePrimalMoment U A μ ν hν P lambda +
        ν * augmentedResidualCurrentSq B U ν hν P x =
      2 * lambda * cellPotentialMoment U A μ ν hν P + (s - ν) +
        5 * s * d / 4 +
        (1 / 2 : ℝ) * localPolarizationMoment U A μ ν hν P -
        ν * augmentedResidualSeamSq B U ν hν P x -
        ν * augmentedResidualTransverseSq B U ν hν P := by
  dsimp only
  have h := fairMatched_massivePrimal_add_fullResidual_eq
    B hs hreflect htrans hrev hN ν hν i x lambda
  dsimp only at h
  unfold augmentedResidualFullSq at h
  nlinarith

/-- Quantitative matched full-energy bound.  The two radicands are respectively
`s*d/2` and `4*s+s*d/2`; their product is not replaced by a bound requiring
`d ≤ 1`. -/
theorem abs_fairMatched_massivePrimal_add_fullResidual_sub_le
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving CelisoReflection.reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving TorusLimit.transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (i : Fin 2) (x : Lattice) (lambda : ℝ) :
    let s := fairSbar B hN ν hν
    let d := fairDefect B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect N hN
    let A := augmentedPhaseJointCellDataMap B U 0
    let μ := (law D).prod (offsetLaw U)
    |(cellMassivePrimalMoment U A μ ν hν P lambda +
          ν * augmentedResidualFullSq B U ν hν P x) -
        (2 * lambda * cellPotentialMoment U A μ ν hν P + (s - ν) +
          5 * s * d / 4)| ≤
      (1 / 2 : ℝ) * (Real.sqrt (s * d / 2) * Real.sqrt (4 * s + s * d / 2)) := by
  dsimp only
  letI : IsProbabilityMeasure (offsetLaw (squareRect N hN)) := by
    unfold offsetLaw
    infer_instance
  letI : IsProbabilityMeasure ((law D).prod (offsetLaw (squareRect N hN))) := by
    infer_instance
  let s := fairSbar B hN ν hν
  let d := fairDefect B hN ν hν
  let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
  let P := FiniteCell.pair p (s • p)
  let U := squareRect N hN
  let A := augmentedPhaseJointCellDataMap B U 0
  let μ := (law D).prod (offsetLaw U)
  have hC : (∫ a, inner ℝ P (CelisoDuality.cellCoarse U (A.toFun a) ν hν P) ∂μ) =
      2 * s + s * d / 2 := by
    exact integral_fairMatchedCellCoarse_eq_celiso
      B hs hreflect htrans hrev hN ν hν i
  have hp : ‖p‖ ^ 2 = 1 := nativeAxis_norm_sq i
  have hpq : inner ℝ (WithLp.fst P) (WithLp.snd P) = s := by
    change inner ℝ p (s • p) = s
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    ring
  have hD : ν * localDifferenceMoment U A μ ν hν P = s * d / 2 := by
    rw [localDifference_moment_eq, hC, hpq]
    ring
  have hS : localSumMoment U A μ ν hν P = 4 * s + s * d / 2 := by
    rw [localSumMoment_eq_two_mul_coarse_sub_weighted_difference, hC, hD]
    ring
  have hcs := abs_localPolarizationMoment_le_sqrt_difference_mul_sqrt_sum
    U A μ ν hν P
  rw [hD, hS] at hcs
  have hmain := fairMatched_massivePrimal_add_fullResidual_eq
    B hs hreflect htrans hrev hN ν hν i x lambda
  dsimp only at hmain
  calc
    |(cellMassivePrimalMoment U A μ ν hν P lambda +
          ν * augmentedResidualFullSq B U ν hν P x) -
        (2 * lambda * cellPotentialMoment U A μ ν hν P + (s - ν) +
          5 * s * d / 4)| =
        (1 / 2 : ℝ) * |localPolarizationMoment U A μ ν hν P| := by
      have heq : (cellMassivePrimalMoment U A μ ν hν P lambda +
            ν * augmentedResidualFullSq B U ν hν P x) -
          (2 * lambda * cellPotentialMoment U A μ ν hν P + (s - ν) +
            5 * s * d / 4) =
          (1 / 2 : ℝ) * localPolarizationMoment U A μ ν hν P := by
        linarith
      rw [heq, abs_mul]
      norm_num
    _ ≤ (1 / 2 : ℝ) * (Real.sqrt (s * d / 2) * Real.sqrt (4 * s + s * d / 2)) :=
      mul_le_mul_of_nonneg_left hcs (by norm_num)

end

end SquareIce.CelisoDuality.AEChangingCellResidual.FullMassiveAssembly
