/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.SaturatedBands.FairResidualSemantics
import SquareIce.Components.SaturatedBands.FairCelener

/-!
# Local massive and residual statistics of the fair phase-joint cell

This file stays on the literal `augmentedPhaseJointCellDataMap`, with the
original augmented environment law and its independent uniform grid offset.
It proves two separate things.

* The zero-boundary cell potential and the massive primal moment obey the
  ordinary cell Poincare estimates, with the actual horizontal radius `U.m`.
  At the matched fair datum, `celener` then gives explicit common-scale
  bounds. These are cell moments, not the older full-plane tiled statistics.
* The two physical residual-current moments are assembled with, rather than
  confused with, their seam and transverse correction terms. Their full sum
  is exactly `fairSbar * fairDefect`; discarding only the proved nonnegative
  corrections gives the two-component current bound.

No omitted-stream `U4`, `N4` or `N2xi` estimate is asserted here. The only
conditional numerical input for the potential/primal budgets is `d <= 1`.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AEChangingCellResidual.LocalMass

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

noncomputable section

/-- The normalized zero-boundary potential second moment on an arbitrary
finite-range cell-data map. `vertexInner` is the cell's genuine weighted
vertex norm; no full-plane potential or stationary field is substituted. -/
def cellPotentialMoment {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : ℝ :=
  ∫ a, Rect.vertexInner U
    (localPotential U ν hν (A.toFun a) P).1
    (localPotential U ν hν (A.toFun a) P).1 ∂μ

/-- The local massive primal moment, using the same cell potential and its
zero-boundary Dirichlet gradient. -/
def cellMassivePrimalMoment {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (lambda : ℝ) : ℝ :=
  2 * lambda * cellPotentialMoment U A μ ν hν P +
    ν * cellGradientMoment U A μ ν hν P

/-- Nonnegativity of the normalized weighted vertex quadratic. -/
lemma vertexInner_self_nonneg (U : Rect) (f : Rect.Vertex U → ℝ) :
    0 ≤ Rect.vertexInner U f f := by
  unfold Rect.vertexInner
  apply mul_nonneg (inv_nonneg.mpr (Rect.area_pos U).le)
  apply Finset.sum_nonneg
  intro x _
  have hw : 0 ≤ Rect.vertexWeight U x := (Rect.vertexWeight_pos U x).le
  simpa only [mul_assoc, pow_two] using mul_nonneg hw (sq_nonneg (f x))

/-- The cell-potential moment is nonnegative for every mass and datum. -/
theorem cellPotentialMoment_nonneg {α : Type*} [MeasurableSpace α]
    (U : Rect) (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    0 ≤ cellPotentialMoment U A μ ν hν P := by
  unfold cellPotentialMoment
  exact integral_nonneg fun a => vertexInner_self_nonneg U _

/-- Ordinary Poincare for the literal cell moments. The horizontal radius
factor is exactly `U.m²`, with no area factor or dimensionless rescaling. -/
theorem cellPotentialMoment_le_radius_sq_mul_cellGradientMoment
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    cellPotentialMoment U A μ ν hν P ≤
      (U.m : ℝ) ^ 2 * cellGradientMoment U A μ ν hν P := by
  have hiV : Integrable (fun a => Rect.vertexInner U
      (localPotential U ν hν (A.toFun a) P).1
      (localPotential U ν hν (A.toFun a) P).1) μ :=
    A.integrable_comp (fun g => Rect.vertexInner U
      (localPotential U ν hν g P).1 (localPotential U ν hν g P).1)
  have hiG : Integrable (fun a => ‖Rect.dirichletGradient U
      (localPotential U ν hν (A.toFun a) P)‖ ^ 2) μ :=
    A.integrable_comp (fun g => ‖Rect.dirichletGradient U
      (localPotential U ν hν g P)‖ ^ 2)
  unfold cellPotentialMoment cellGradientMoment
  rw [← integral_const_mul]
  exact integral_mono hiV (hiG.const_mul _) fun a =>
    FiniteCell.Response.Grid.dirichlet_poincare_horizontal U
      (localPotential U ν hν (A.toFun a) P)

/-- The zero-boundary corrector-gradient moment is nonnegative. -/
theorem cellGradientMoment_nonneg {α : Type*} [MeasurableSpace α]
    (U : Rect) (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    0 ≤ cellGradientMoment U A μ ν hν P := by
  unfold cellGradientMoment
  exact integral_nonneg fun a => sq_nonneg _

/-- The massive primal moment is nonnegative when its mass is nonnegative. -/
theorem cellMassivePrimalMoment_nonneg {α : Type*} [MeasurableSpace α]
    (U : Rect) (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) {lambda : ℝ} (hlambda : 0 ≤ lambda) :
    0 ≤ cellMassivePrimalMoment U A μ ν hν P lambda := by
  unfold cellMassivePrimalMoment
  exact add_nonneg
    (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hlambda)
      (cellPotentialMoment_nonneg U A μ ν hν P))
    (mul_nonneg hν.le (cellGradientMoment_nonneg U A μ ν hν P))

/-- Poincare controls the local massive primal moment by its corrector
gradient, with the mass and radius coefficients retained explicitly. -/
theorem cellMassivePrimalMoment_le_two_add_nu_mul_cellGradientMoment
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    {lambda : ℝ} (hlambda : 0 ≤ lambda) :
    cellMassivePrimalMoment U A μ ν hν P lambda ≤
      (2 * lambda * (U.m : ℝ) ^ 2 + ν) *
        cellGradientMoment U A μ ν hν P := by
  have hp := cellPotentialMoment_le_radius_sq_mul_cellGradientMoment
    U A μ ν hν P
  unfold cellMassivePrimalMoment
  calc
    2 * lambda * cellPotentialMoment U A μ ν hν P +
        ν * cellGradientMoment U A μ ν hν P ≤
      2 * lambda * ((U.m : ℝ) ^ 2 * cellGradientMoment U A μ ν hν P) +
        ν * cellGradientMoment U A μ ν hν P := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hp
            (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hlambda)) le_rfl
    _ = _ := by ring

end
end SquareIce.CelisoDuality.AEChangingCellResidual.LocalMass

namespace SquareIce.CelisoDuality.AESaturatedFairLocalMass

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection SquareIce.CelisoTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoDuality.AEChangingCellResidual.LocalMass
open SquareIce.CelisoDuality.AEChangingCellResidual.ResidualSemantics
open SquareIce.CelisoDuality.AESaturatedFairMeanCell
  (fairLocalEnergy fairLocalDifference fairLocalEnergy_eq_fairCentreResponse
    fairLocalDifference_eq_fairCentreResponse)
open SquareIce.CelisoDuality.AESaturatedFairPhysical
open SquareIce.CelisoDuality.AESaturatedFairCelener
open TorusLimit

set_option maxHeartbeats 800000

noncomputable section

local instance fairLocalMassOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The evaluated matched-axis coarse quadratic on the literal augmented
phase-joint cell. This is the `celiso` input, not an assumed response bound. -/
theorem integral_fairMatchedCellCoarse_eq_celiso
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i : Fin 2) :
    let s := fairSbar B hN ν hν
    let d := fairDefect B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect N hN
    (∫ a, inner ℝ P (CelisoDuality.cellCoarse U
      ((augmentedPhaseJointCellDataMap B U 0).toFun a) ν hν P)
      ∂(law D).prod (offsetLaw U)) = 2 * s + s * d / 2 := by
  dsimp only
  rw [integral_augmentedPhaseCellCoarse_eq_fairCentreResponse]
  rw [← fairLocalEnergy_eq_fairCentreResponse]
  exact fairLocalEnergy_pair_axis_fairSbar B hs hreflect htrans hrev hN ν hν i

/-- The matched phase-joint corrector-gradient budget. The only numerical
hypothesis beyond the actual band symmetries is the authentic `d <= 1`. -/
theorem fairMatchedCellGradientMoment_le_two_inv_nu_mul
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (hd1 : fairDefect B hN ν hν ≤ 1) (i : Fin 2) :
    let s := fairSbar B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect N hN
    cellGradientMoment U (augmentedPhaseJointCellDataMap B U 0)
      ((law D).prod (offsetLaw U)) ν hν P ≤ (2 * ν⁻¹) * s := by
  dsimp only
  exact cellGradientMoment_le_two_inv_nu_mul_of_celiso
    (squareRect N hN) (augmentedPhaseJointCellDataMap B (squareRect N hN) 0)
    ((law D).prod (offsetLaw (squareRect N hN))) ν hν
    (nu_le_fairSbar B hreflect htrans hN ν hν)
    (fairDefect_nonneg B hs hreflect htrans hN ν hν) hd1
    (![AEObservableResponse.e0, AEObservableResponse.e1] i)
    (nativeAxis_norm_sq i)
    (integral_fairMatchedCellCoarse_eq_celiso
      B hs hreflect htrans hrev hN ν hν i)

/-- The matched zero-boundary potential estimate, including the actual square
radius `N²`. It is a fixed-cell estimate and makes no changing-scale claim. -/
theorem fairMatchedCellPotentialMoment_le_commonScale
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (hd1 : fairDefect B hN ν hν ≤ 1) (i : Fin 2) :
    let s := fairSbar B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect N hN
    cellPotentialMoment U (augmentedPhaseJointCellDataMap B U 0)
      ((law D).prod (offsetLaw U)) ν hν P ≤
        (N : ℝ) ^ 2 * ((2 * ν⁻¹) * s) := by
  dsimp only
  have hp := cellPotentialMoment_le_radius_sq_mul_cellGradientMoment
    (squareRect N hN) (augmentedPhaseJointCellDataMap B (squareRect N hN) 0)
    ((law D).prod (offsetLaw (squareRect N hN))) ν hν
    (FiniteCell.pair (![AEObservableResponse.e0, AEObservableResponse.e1] i)
      (fairSbar B hN ν hν • ![AEObservableResponse.e0, AEObservableResponse.e1] i))
  have hg := fairMatchedCellGradientMoment_le_two_inv_nu_mul
    B hs hreflect htrans hrev hN ν hν hd1 i
  dsimp only at hg
  exact hp.trans (mul_le_mul_of_nonneg_left hg (sq_nonneg _))

/-- At `lambda * N² * fairSbar² = 1`, the genuine local massive primal moment
has the common-scale bound `((2 + ν) * (2/ν)) * fairSbar`. -/
theorem fairMatchedCellMassivePrimalMoment_le_commonScale
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (hd1 : fairDefect B hN ν hν ≤ 1)
    (hsbar : 1 ≤ fairSbar B hN ν hν) (i : Fin 2)
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hscale : lambda * (N : ℝ) ^ 2 * (fairSbar B hN ν hν) ^ 2 = 1) :
    let s := fairSbar B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect N hN
    cellMassivePrimalMoment U (augmentedPhaseJointCellDataMap B U 0)
      ((law D).prod (offsetLaw U)) ν hν P lambda ≤
        ((2 + ν) * (2 * ν⁻¹)) * s := by
  dsimp only
  let s := fairSbar B hN ν hν
  let U := squareRect N hN
  let A := augmentedPhaseJointCellDataMap B U 0
  let μ := (law D).prod (offsetLaw U)
  let P : Datum2 := FiniteCell.pair
    (![AEObservableResponse.e0, AEObservableResponse.e1] i)
    (s • ![AEObservableResponse.e0, AEObservableResponse.e1] i)
  let X := cellGradientMoment U A μ ν hν P
  have hs1 : 1 ≤ s := hsbar
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hscale' : lambda * (N : ℝ) ^ 2 * s ^ 2 = 1 := hscale
  have hlr0 : 0 ≤ lambda * (N : ℝ) ^ 2 := by positivity
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hlr : lambda * (N : ℝ) ^ 2 ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hs2 hlr0
    simpa only [mul_one, hscale'] using hmul
  have hcoeff : 2 * lambda * (N : ℝ) ^ 2 + ν ≤ 2 + ν := by nlinarith
  have hX0 : 0 ≤ X := cellGradientMoment_nonneg U A μ ν hν P
  have hpr := cellMassivePrimalMoment_le_two_add_nu_mul_cellGradientMoment
    U A μ ν hν P hlambda.le
  have hg := fairMatchedCellGradientMoment_le_two_inv_nu_mul
    B hs hreflect htrans hrev hN ν hν hd1 i
  dsimp only at hg
  change X ≤ (2 * ν⁻¹) * s at hg
  change cellMassivePrimalMoment U A μ ν hν P lambda ≤ _
  calc
    _ ≤ (2 * lambda * (U.m : ℝ) ^ 2 + ν) * X := hpr
    _ = (2 * lambda * (N : ℝ) ^ 2 + ν) * X := by rfl
    _ ≤ (2 + ν) * X := mul_le_mul_of_nonneg_right hcoeff hX0
    _ ≤ (2 + ν) * ((2 * ν⁻¹) * s) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by ring

/-- The two physical residual-current second moments at the same lattice
point. This is the actual `tiledResidualZData` through the phase-dependent
band, not a scalar surrogate or a guessed finite-range face field. -/
def augmentedResidualCurrentSq {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) : ℝ :=
  (∫ a, (augmentedResidualZValue B U ν hν P 0 a x) ^ 2
      ∂(law D).prod (offsetLaw U)) +
    ∫ a, (augmentedResidualZValue B U ν hν P 1 a x) ^ 2
      ∂(law D).prod (offsetLaw U)

/-- The two seam-squaring losses, kept separately from the residual current. -/
def augmentedResidualSeamSq {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) : ℝ :=
  (∫ a, augmentedSeamZeroSqGap B U ν hν P a x
      ∂(law D).prod (offsetLaw U)) +
    ∫ a, augmentedSeamOneSqGap B U ν hν P a x
      ∂(law D).prod (offsetLaw U)

/-- The two transverse local-difference energies on the original augmented
law. They are not relabelled as `N4`, `N2xi`, or residual current. -/
def augmentedResidualTransverseSq {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : ℝ :=
  (∫ a, augmentedHorizontalTransverseEnergy B U ν hν P a ∂law D) +
    ∫ a, augmentedVerticalTransverseEnergy B U ν hν P a ∂law D

/-- Full residual/seam/transverse assembly at a lattice point. -/
def augmentedResidualFullSq {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) : ℝ :=
  augmentedResidualCurrentSq B U ν hν P x +
    augmentedResidualSeamSq B U ν hν P x +
    augmentedResidualTransverseSq B U ν hν P

/-- The complete matched two-axis assembly has exact weighted mass `s*d`.
No seam or transverse term is silently set to zero. -/
theorem nu_mul_fairMatchedResidualFullSq
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (i : Fin 2) (x : Lattice) :
    let s := fairSbar B hN ν hν
    let d := fairDefect B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect N hN
    ν * augmentedResidualFullSq B U ν hν P x = s * d := by
  dsimp only
  have h0 := matched_fairDefect_eq_weighted_residual_seam_transverse_zero
    B hs hreflect htrans hrev hN ν hν i x
  have h1 := matched_fairDefect_eq_weighted_residual_seam_transverse_one
    B hs hreflect htrans hrev hN ν hν i x
  dsimp only at h0 h1
  unfold augmentedResidualFullSq augmentedResidualCurrentSq
    augmentedResidualSeamSq augmentedResidualTransverseSq
  nlinarith

/-- The complete two-component residual-current estimate. It follows from
the exact assembly and nonnegativity of all four retained correction terms. -/
theorem eight_nu_mul_fairMatchedResidualCurrentSq_le
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (i : Fin 2) (x : Lattice) :
    let s := fairSbar B hN ν hν
    let d := fairDefect B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect N hN
    8 * ν * augmentedResidualCurrentSq B U ν hν P x ≤ 8 * s * d := by
  dsimp only
  let U := squareRect N hN
  let P : Datum2 := FiniteCell.pair
    (![AEObservableResponse.e0, AEObservableResponse.e1] i)
    (fairSbar B hN ν hν • ![AEObservableResponse.e0, AEObservableResponse.e1] i)
  have hfull := nu_mul_fairMatchedResidualFullSq
    B hs hreflect htrans hrev hN ν hν i x
  dsimp only at hfull
  have hS0 : 0 ≤ ν * (∫ a, augmentedSeamZeroSqGap B U ν hν P a x
      ∂(law D).prod (offsetLaw U)) :=
    mul_nonneg hν.le (integral_nonneg fun a =>
      augmentedSeamZeroSqGap_nonneg B U ν hν P a x)
  have hS1 : 0 ≤ ν * (∫ a, augmentedSeamOneSqGap B U ν hν P a x
      ∂(law D).prod (offsetLaw U)) :=
    mul_nonneg hν.le (integral_nonneg fun a =>
      augmentedSeamOneSqGap_nonneg B U ν hν P a x)
  have hT0 : 0 ≤ ν * (∫ a, augmentedHorizontalTransverseEnergy B U ν hν P a
      ∂law D) :=
    mul_nonneg hν.le (integral_nonneg fun a =>
      augmentedHorizontalTransverseEnergy_nonneg B U ν hν P a)
  have hT1 : 0 ≤ ν * (∫ a, augmentedVerticalTransverseEnergy B U ν hν P a
      ∂law D) :=
    mul_nonneg hν.le (integral_nonneg fun a =>
      augmentedVerticalTransverseEnergy_nonneg B U ν hν P a)
  dsimp only [U, P] at hS0 hS1 hT0 hT1
  unfold augmentedResidualCurrentSq
  unfold augmentedResidualFullSq augmentedResidualCurrentSq
    augmentedResidualSeamSq augmentedResidualTransverseSq at hfull
  nlinarith

end
end SquareIce.CelisoDuality.AESaturatedFairLocalMass
