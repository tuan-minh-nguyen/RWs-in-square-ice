/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeSuccessorBandCoercivity
import SquareIce.InfiniteVolume.ActualBandOmittedBridge
import SquareIce.Analysis.FiniteCell.ConstantStreamCommonScale
import SquareIce.Analysis.FiniteCell.CellEquivariance

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteDatum

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.SuccessorResponse
open SquareIce.InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- The complete band source is controlled by an absolute face envelope and
both components of the actual old minimizer.  The second component is the old
unscaled residual `R₀ = J₀ - K₀F₀`, not a successor residual. -/
theorem local_bandForcing_sq_le_faceEnvelope_oldMinimizer
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g₀ gb : Rect.Face U → ℝ)
    (Q : Datum2) (δ : ℝ) (hδ : ∀ f, |gb f| ≤ δ) :
    let X₀ := localPrimalMinimizer U ν hν g₀ Q
    let K₀ := Rect.streamOperator U g₀
    let Kb := Rect.streamOperator U gb
    ‖Kb (WithLp.fst X₀)‖ ^ 2 +
        (ν⁻¹) ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2 ≤
      4 * δ ^ 2 * (‖WithLp.fst X₀‖ ^ 2 +
        (ν⁻¹) ^ 2 * ‖WithLp.snd X₀ - K₀ (WithLp.fst X₀)‖ ^ 2) := by
  dsimp only
  let X₀ := localPrimalMinimizer U ν hν g₀ Q
  let K₀ := Rect.streamOperator U g₀
  let Kb := Rect.streamOperator U gb
  let F₀ := WithLp.fst X₀
  let R₀ := WithLp.snd X₀ - K₀ (WithLp.fst X₀)
  have hF : ‖Kb F₀‖ ≤ 2 * δ * ‖F₀‖ :=
    Rect.streamOperator_norm_apply_le U gb F₀ hδ
  have hR : ‖Kb R₀‖ ≤ 2 * δ * ‖R₀‖ :=
    Rect.streamOperator_norm_apply_le U gb R₀ hδ
  have hFsq : ‖Kb F₀‖ ^ 2 ≤ (2 * δ * ‖F₀‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hF 2
  have hRsq : ‖Kb R₀‖ ^ 2 ≤ (2 * δ * ‖R₀‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hR 2
  change ‖Kb F₀‖ ^ 2 + (ν⁻¹) ^ 2 * ‖Kb R₀‖ ^ 2 ≤ _
  calc
    ‖Kb F₀‖ ^ 2 + (ν⁻¹) ^ 2 * ‖Kb R₀‖ ^ 2 ≤
        (2 * δ * ‖F₀‖) ^ 2 + (ν⁻¹) ^ 2 * (2 * δ * ‖R₀‖) ^ 2 := by
      gcongr
    _ = 4 * δ ^ 2 * (‖F₀‖ ^ 2 + (ν⁻¹) ^ 2 * ‖R₀‖ ^ 2) := by ring

/-- An unconditional finite-cell form using the literal sum of absolute band
face values.  This term is invisible to the three native increment budgets. -/
theorem local_bandForcing_sq_le_absSum_oldMinimizer
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g₀ gb : Rect.Face U → ℝ) (Q : Datum2) :
    let X₀ := localPrimalMinimizer U ν hν g₀ Q
    let K₀ := Rect.streamOperator U g₀
    let Kb := Rect.streamOperator U gb
    ‖Kb (WithLp.fst X₀)‖ ^ 2 +
        (ν⁻¹) ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2 ≤
      4 * (∑ f, |gb f|) ^ 2 * (‖WithLp.fst X₀‖ ^ 2 +
        (ν⁻¹) ^ 2 * ‖WithLp.snd X₀ - K₀ (WithLp.fst X₀)‖ ^ 2) := by
  classical
  apply local_bandForcing_sq_le_faceEnvelope_oldMinimizer
  intro f
  exact Finset.single_le_sum (fun i _hi => abs_nonneg (gb i)) (Finset.mem_univ f)

/-- The actual zero-boundary successor gradient is bounded by the same absolute
face datum and old-minimizer energy.  The rate `ν` is kept on the left. -/
theorem local_dirichletGradient_sub_sq_le_faceEnvelope_oldMinimizer
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g₀ gb : Rect.Face U → ℝ)
    (Q : Datum2) (δ : ℝ) (hδ : ∀ f, |gb f| ≤ δ) :
    let g₁ := fun f => g₀ f + gb f
    let X₀ := localPrimalMinimizer U ν hν g₀ Q
    let K₀ := Rect.streamOperator U g₀
    ν ^ 2 * ‖Rect.dirichletGradient U
        (localPotential U ν hν g₁ Q - localPotential U ν hν g₀ Q)‖ ^ 2 ≤
      4 * δ ^ 2 * (‖WithLp.fst X₀‖ ^ 2 +
        (ν⁻¹) ^ 2 * ‖WithLp.snd X₀ - K₀ (WithLp.fst X₀)‖ ^ 2) := by
  dsimp only
  exact (local_dirichletGradient_sub_sq_le_band_forcing U ν hν g₀ gb Q).trans
    (local_bandForcing_sq_le_faceEnvelope_oldMinimizer U ν hν g₀ gb Q δ hδ)

/-- Normalization-equivalent gradient form, retaining both inverse-rate
factors from the coercive comparison and from the residual channel. -/
theorem local_dirichletGradient_sub_sq_le_inv_sq_faceEnvelope_oldMinimizer
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g₀ gb : Rect.Face U → ℝ)
    (Q : Datum2) (δ : ℝ) (hδ : ∀ f, |gb f| ≤ δ) :
    let g₁ := fun f => g₀ f + gb f
    let X₀ := localPrimalMinimizer U ν hν g₀ Q
    let K₀ := Rect.streamOperator U g₀
    ‖Rect.dirichletGradient U
        (localPotential U ν hν g₁ Q - localPotential U ν hν g₀ Q)‖ ^ 2 ≤
      (ν⁻¹) ^ 2 * (4 * δ ^ 2 * (‖WithLp.fst X₀‖ ^ 2 +
        (ν⁻¹) ^ 2 * ‖WithLp.snd X₀ - K₀ (WithLp.fst X₀)‖ ^ 2)) := by
  dsimp only
  exact (local_dirichletGradient_sub_sq_le_inv_sq_mul_band_forcing
    U ν hν g₀ gb Q).trans (mul_le_mul_of_nonneg_left
      (local_bandForcing_sq_le_faceEnvelope_oldMinimizer U ν hν g₀ gb Q δ hδ)
      (sq_nonneg _))

/-- Literal bounded augmented-carrier successor form.  The new band is the
actual normalized dyadic field; only its absolute cell-face envelope is an
input, not an increment-only substitute or a smallness conclusion. -/
theorem cumulativeAugmentedSuccessor_dirichletGradient_sub_sq_le_faceEnvelope_oldMinimizer
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (a : PhaseAugmented.Ω × GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) (δ : ℝ)
    (hδ : ∀ f, |normalizedPhaseCellFaceData
      (AEActualBandData.dyadicBand D hfinite (N + 1)) a.1.2 U a.2 x a.1.1 f| ≤ δ) :
    let g₀ := augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a x
    let K₀ := Rect.streamOperator U g₀
    let X₀ := localPrimalMinimizer U ν hν g₀ Q
    ν ^ 2 * ‖Rect.dirichletGradient U
        (localPotential U ν hν
          (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a x) Q -
        localPotential U ν hν g₀ Q)‖ ^ 2 ≤
      4 * δ ^ 2 * (‖WithLp.fst X₀‖ ^ 2 +
        (ν⁻¹) ^ 2 * ‖WithLp.snd X₀ - K₀ (WithLp.fst X₀)‖ ^ 2) := by
  dsimp only
  exact (cumulativeAugmentedSuccessor_dirichletGradient_sub_sq_le_band_forcing
    D hfinite N U a x ν hν Q).trans
      (local_bandForcing_sq_le_faceEnvelope_oldMinimizer
        U ν hν _ _ Q δ hδ)

/-- The corresponding unconditional actual normalized-dyadic successor bound.
The explicit absolute-face sum is retained on the right; no statistical bound
for that sum is manufactured here. -/
theorem cumulativeAugmentedSuccessor_dirichletGradient_sub_sq_le_absSum_oldMinimizer
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (a : PhaseAugmented.Ω × GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    let g₀ := augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a x
    let gb := normalizedPhaseCellFaceData (AEActualBandData.dyadicBand D hfinite (N + 1))
      a.1.2 U a.2 x a.1.1
    let K₀ := Rect.streamOperator U g₀
    let X₀ := localPrimalMinimizer U ν hν g₀ Q
    ν ^ 2 * ‖Rect.dirichletGradient U
        (localPotential U ν hν
          (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a x) Q -
        localPotential U ν hν g₀ Q)‖ ^ 2 ≤
      4 * (∑ f, |gb f|) ^ 2 * (‖WithLp.fst X₀‖ ^ 2 +
        (ν⁻¹) ^ 2 * ‖WithLp.snd X₀ - K₀ (WithLp.fst X₀)‖ ^ 2) := by
  dsimp only
  exact (cumulativeAugmentedSuccessor_dirichletGradient_sub_sq_le_band_forcing
    D hfinite N U a x ν hν Q).trans
      (local_bandForcing_sq_le_absSum_oldMinimizer U ν hν _ _ Q)

end
end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteDatum
