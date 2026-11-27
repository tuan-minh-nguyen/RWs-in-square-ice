/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeAugmentedSuccessorResponse

set_option maxHeartbeats 800000

/-!
# Coercive band-source dictionary for the successor cell corrector

Self-testing the subtracted minimizer equation gives an exact identity for the
successor-minus-predecessor residual-transform energy.  For skew stream
operators its right-hand side uses only the new-band operator applied to the
old minimizing potential and to the old unscaled residual.  Weighted Young
therefore bounds the actual difference by that band forcing, without replacing
it by the separate old/new gradient budgets.  The rectangular and native
cumulative statements retain the same zero-boundary variation space and datum.
No smallness of the forcing is assumed here.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity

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

variable {E D₂ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D₂] [InnerProductSpace ℝ D₂]
  [FiniteDimensional ℝ D₂]

/-- The band source tested against any pair is the difference of two literal
band images: the old residual against the test potential, and the old
minimizing potential against the new residual.  Skew-adjointness is essential
for the displayed signs and for eliminating the old stream operator from the
second term. -/
theorem inner_bandMinimizerSource_of_skew
    (ν : ℝ) (K₀ Kb : E →ₗ[ℝ] E)
    (hK₀ : SkewAdjoint K₀) (hKb : SkewAdjoint Kb) (X₀ Y : PairSpace E) :
    inner ℝ Y (bandMinimizerSource ν K₀ Kb X₀) =
      ν⁻¹ * (inner ℝ (WithLp.fst Y)
          (Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))) -
        inner ℝ (WithLp.snd Y - (K₀ + Kb) (WithLp.fst Y))
          (Kb (WithLp.fst X₀))) := by
  have hK₁ : SkewAdjoint (K₀ + Kb) := by
    unfold SkewAdjoint at *
    rw [map_add, hK₀, hKb]
    simp [add_comm]
  simp only [bandMinimizerSource, inner_pair_right, real_inner_smul_right,
    inner_add_left, inner_sub_left, inner_sub_right, map_sub, LinearMap.add_apply]
  rw [hKb, hK₁]
  simp only [LinearMap.neg_apply, inner_neg_right]
  have hskew (x y : E) : inner ℝ x ((K₀ + Kb) y) = -inner ℝ ((K₀ + Kb) x) y := by
    have h := LinearMap.adjoint_inner_right (K₀ + Kb) x y
    rw [hK₁] at h
    simp only [LinearMap.neg_apply, inner_neg_right] at h
    linarith
  rw [hskew]
  simp only [LinearMap.add_apply, inner_add_left,
    show WithLp.fst Y = (WithLp.ofLp Y).1 from rfl,
    show WithLp.snd Y = (WithLp.ofLp Y).2 from rfl]
  ring

/-- Exact self-test identity for the two actual minimizers.  The left side is
`ν` times the established `streamEnergy`, hence exactly
`ν²‖F₁-F₀‖² + ‖(J₁-J₀)-(K₀+Kb)(F₁-F₀)‖²`. -/
theorem minimizer_sub_mul_streamEnergy_eq_band_images
    (ν : ℝ) (hν : 0 < ν) (K₀ Kb : E →ₗ[ℝ] E)
    (hK₀ : SkewAdjoint K₀) (hKb : SkewAdjoint Kb)
    (c : D₂ →ₗ[ℝ] E) (V S : Submodule ℝ E) (Q : PairSpace D₂) :
    let X₀ := primalMinimizer ν hν K₀ c V S Q
    let X₁ := primalMinimizer ν hν (K₀ + Kb) c V S Q
    let Y := X₁ - X₀
    ν * streamEnergy ν (K₀ + Kb) Y =
      inner ℝ (WithLp.snd Y - (K₀ + Kb) (WithLp.fst Y))
          (Kb (WithLp.fst X₀)) -
        inner ℝ (WithLp.fst Y)
          (Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))) := by
  dsimp only
  let X₀ := primalMinimizer ν hν K₀ c V S Q
  let X₁ := primalMinimizer ν hν (K₀ + Kb) c V S Q
  let Y := X₁ - X₀
  have h₀ := constant_sub_primalMinimizer_mem ν hν K₀ c V S Q
  have h₁ := constant_sub_primalMinimizer_mem ν hν (K₀ + Kb) c V S Q
  have h₁' : X₁ - constantMap c Q ∈ pairSubspace V S := by
    simpa only [neg_sub] using (pairSubspace V S).neg_mem h₁
  have hY : Y ∈ pairSubspace V S := by
    have hadd := (pairSubspace V S).add_mem h₁' h₀
    dsimp only [Y, X₀, X₁]
    convert hadd using 1
    abel
  have hweak := primalMinimizer_sub_euler_add_operator
    ν hν K₀ Kb c V S Q Y (by simpa only [Y, X₀, X₁] using hY)
  have henergy : streamEnergy ν (K₀ + Kb) Y =
      -inner ℝ Y (bandMinimizerSource ν K₀ Kb X₀) := by
    calc
      streamEnergy ν (K₀ + Kb) Y = ‖residualTransform ν hν (K₀ + Kb) Y‖ ^ 2 :=
        (norm_residualTransform_sq ν hν (K₀ + Kb) Y).symm
      _ = inner ℝ Y (cellOperator ν (K₀ + Kb) Y) := by
        rw [← real_inner_self_eq_norm_sq, inner_cellOperator]
      _ = -inner ℝ Y (bandMinimizerSource ν K₀ Kb X₀) := by
        rw [inner_add_right] at hweak
        linarith
  rw [henergy, inner_bandMinimizerSource_of_skew ν K₀ Kb hK₀ hKb]
  field_simp [hν.ne']
  ring

/-- Weighted Young form of the exact band-source identity.  No operator-norm
bound on `Kb` and no small-defect hypothesis is hidden in the statement. -/
theorem minimizer_sub_normalizedEnergy_le_band_forcing
    (ν : ℝ) (hν : 0 < ν) (K₀ Kb : E →ₗ[ℝ] E)
    (hK₀ : SkewAdjoint K₀) (hKb : SkewAdjoint Kb)
    (c : D₂ →ₗ[ℝ] E) (V S : Submodule ℝ E) (Q : PairSpace D₂) :
    let X₀ := primalMinimizer ν hν K₀ c V S Q
    let X₁ := primalMinimizer ν hν (K₀ + Kb) c V S Q
    let Y := X₁ - X₀
    ν ^ 2 * ‖WithLp.fst Y‖ ^ 2 +
        ‖WithLp.snd Y - (K₀ + Kb) (WithLp.fst Y)‖ ^ 2 ≤
      ‖Kb (WithLp.fst X₀)‖ ^ 2 +
        (ν⁻¹) ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2 := by
  dsimp only
  let X₀ := primalMinimizer ν hν K₀ c V S Q
  let X₁ := primalMinimizer ν hν (K₀ + Kb) c V S Q
  let Y := X₁ - X₀
  let F := WithLp.fst Y
  let R := WithLp.snd Y - (K₀ + Kb) F
  let G := Kb (WithLp.fst X₀)
  let H := Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))
  have hid := minimizer_sub_mul_streamEnergy_eq_band_images
    ν hν K₀ Kb hK₀ hKb c V S Q
  change ν ^ 2 * ‖F‖ ^ 2 + ‖R‖ ^ 2 ≤ ‖G‖ ^ 2 + (ν⁻¹) ^ 2 * ‖H‖ ^ 2
  have hid' : ν ^ 2 * ‖F‖ ^ 2 + ‖R‖ ^ 2 = inner ℝ R G - inner ℝ F H := by
    dsimp only [X₀, X₁, Y] at hid
    unfold streamEnergy at hid
    change ν * (ν * ‖F‖ ^ 2 + ν⁻¹ * ‖R‖ ^ 2) = inner ℝ R G - inner ℝ F H at hid
    rw [show ν * (ν * ‖F‖ ^ 2 + ν⁻¹ * ‖R‖ ^ 2) =
        ν ^ 2 * ‖F‖ ^ 2 + ‖R‖ ^ 2 by field_simp [hν.ne']] at hid
    exact hid
  have hRG : inner ℝ R G ≤ ‖R‖ * ‖G‖ := real_inner_le_norm R G
  have hFH : -inner ℝ F H ≤ ‖F‖ * ‖H‖ := by
    have h := real_inner_le_norm (-F) H
    simpa only [inner_neg_left, norm_neg] using h
  have hcancel : ν * ν⁻¹ = 1 := mul_inv_cancel₀ hν.ne'
  have hweight : (ν * ‖F‖) * (ν⁻¹ * ‖H‖) = ‖F‖ * ‖H‖ := by
    calc
      (ν * ‖F‖) * (ν⁻¹ * ‖H‖) = (ν * ν⁻¹) * (‖F‖ * ‖H‖) := by ring
      _ = ‖F‖ * ‖H‖ := by rw [hcancel, one_mul]
  nlinarith [sq_nonneg (‖R‖ - ‖G‖),
    sq_nonneg (ν * ‖F‖ - ν⁻¹ * ‖H‖)]

/-- In particular, the actual minimizing-potential difference is controlled by
the band forcing. -/
theorem minimizer_sub_potential_sq_le_band_forcing
    (ν : ℝ) (hν : 0 < ν) (K₀ Kb : E →ₗ[ℝ] E)
    (hK₀ : SkewAdjoint K₀) (hKb : SkewAdjoint Kb)
    (c : D₂ →ₗ[ℝ] E) (V S : Submodule ℝ E) (Q : PairSpace D₂) :
    let X₀ := primalMinimizer ν hν K₀ c V S Q
    let X₁ := primalMinimizer ν hν (K₀ + Kb) c V S Q
    let Y := X₁ - X₀
    ν ^ 2 * ‖WithLp.fst Y‖ ^ 2 ≤
      ‖Kb (WithLp.fst X₀)‖ ^ 2 +
        (ν⁻¹) ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2 := by
  dsimp only
  have h := minimizer_sub_normalizedEnergy_le_band_forcing
    ν hν K₀ Kb hK₀ hKb c V S Q
  dsimp only at h
  have hr : 0 ≤ ‖WithLp.snd
      (primalMinimizer ν hν (K₀ + Kb) c V S Q - primalMinimizer ν hν K₀ c V S Q) -
      (K₀ + Kb) (WithLp.fst
      (primalMinimizer ν hν (K₀ + Kb) c V S Q - primalMinimizer ν hν K₀ c V S Q))‖ ^ 2 :=
    sq_nonneg _
  linarith


omit [FiniteDimensional ℝ D₂] in
/-- The difference of the two literal normalized residuals has an extra
`Kb F₀` term.  It is not the new-field residual of the minimizer difference;
conflating the two would silently discard the operator change. -/
theorem minimizer_residual_sub_eq
    (ν : ℝ) (hν : 0 < ν) (K₀ Kb : E →ₗ[ℝ] E)
    (c : D₂ →ₗ[ℝ] E) (V S : Submodule ℝ E) (Q : PairSpace D₂) :
    let X₀ := primalMinimizer ν hν K₀ c V S Q
    let X₁ := primalMinimizer ν hν (K₀ + Kb) c V S Q
    FiniteCell.residual ν (K₀ + Kb) X₁ - FiniteCell.residual ν K₀ X₀ =
      ν⁻¹ • ((WithLp.snd (X₁ - X₀) - (K₀ + Kb) (WithLp.fst (X₁ - X₀))) -
        Kb (WithLp.fst X₀)) := by
  dsimp only
  let X₀ := primalMinimizer ν hν K₀ c V S Q
  let X₁ := primalMinimizer ν hν (K₀ + Kb) c V S Q
  change FiniteCell.residual ν (K₀ + Kb) X₁ - FiniteCell.residual ν K₀ X₀ = _
  unfold FiniteCell.residual
  change ν⁻¹ • (WithLp.snd X₁ - (K₀ + Kb) (WithLp.fst X₁)) -
    ν⁻¹ • (WithLp.snd X₀ - K₀ (WithLp.fst X₀)) =
    ν⁻¹ • ((WithLp.snd (X₁ - X₀) -
      (K₀ + Kb) (WithLp.fst (X₁ - X₀))) - Kb (WithLp.fst X₀))
  rw [show WithLp.snd (X₁ - X₀) = WithLp.snd X₁ - WithLp.snd X₀ from rfl,
    show WithLp.fst (X₁ - X₀) = WithLp.fst X₁ - WithLp.fst X₀ from rfl]
  simp only [map_sub, LinearMap.add_apply, smul_sub]
  module

/-- Coercive control of the actual old/new normalized residual difference.
The additional old-potential band image is retained, with an explicit factor
`2` from the triangle inequality. -/
theorem minimizer_residual_sub_sq_le_band_forcing
    (ν : ℝ) (hν : 0 < ν) (K₀ Kb : E →ₗ[ℝ] E)
    (hK₀ : SkewAdjoint K₀) (hKb : SkewAdjoint Kb)
    (c : D₂ →ₗ[ℝ] E) (V S : Submodule ℝ E) (Q : PairSpace D₂) :
    let X₀ := primalMinimizer ν hν K₀ c V S Q
    let X₁ := primalMinimizer ν hν (K₀ + Kb) c V S Q
    let Sband := ‖Kb (WithLp.fst X₀)‖ ^ 2 +
      (ν⁻¹) ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2
    ‖FiniteCell.residual ν (K₀ + Kb) X₁ - FiniteCell.residual ν K₀ X₀‖ ^ 2 ≤
      2 * (ν⁻¹) ^ 2 * (Sband + ‖Kb (WithLp.fst X₀)‖ ^ 2) := by
  dsimp only
  let X₀ := primalMinimizer ν hν K₀ c V S Q
  let X₁ := primalMinimizer ν hν (K₀ + Kb) c V S Q
  let R := WithLp.snd (X₁ - X₀) - (K₀ + Kb) (WithLp.fst (X₁ - X₀))
  let G := Kb (WithLp.fst X₀)
  let Sband := ‖G‖ ^ 2 +
    (ν⁻¹) ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2
  have henergy := minimizer_sub_normalizedEnergy_le_band_forcing
    ν hν K₀ Kb hK₀ hKb c V S Q
  dsimp only at henergy
  change ν ^ 2 * ‖WithLp.fst (X₁ - X₀)‖ ^ 2 + ‖R‖ ^ 2 ≤ Sband at henergy
  have hres := minimizer_residual_sub_eq ν hν K₀ Kb c V S Q
  dsimp only at hres
  change FiniteCell.residual ν (K₀ + Kb) X₁ - FiniteCell.residual ν K₀ X₀ = ν⁻¹ • (R - G) at hres
  rw [hres, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hν, mul_pow]
  have htri : ‖R - G‖ ^ 2 ≤ 2 * (‖R‖ ^ 2 + ‖G‖ ^ 2) := by
    calc
      ‖R - G‖ ^ 2 ≤ (‖R‖ + ‖G‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      _ ≤ 2 * (‖R‖ ^ 2 + ‖G‖ ^ 2) := add_sq_le
  have hR : ‖R‖ ^ 2 ≤ Sband := by
    have hF : 0 ≤ ν ^ 2 * ‖WithLp.fst (X₁ - X₀)‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hi : 0 ≤ (ν⁻¹) ^ 2 := sq_nonneg _
  calc
    ν⁻¹ ^ 2 * ‖R - G‖ ^ 2 ≤ (ν⁻¹) ^ 2 * (2 * (‖R‖ ^ 2 + ‖G‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left htri hi
    _ ≤ 2 * (ν⁻¹) ^ 2 * (Sband + ‖G‖ ^ 2) := by nlinarith

/-- Vanishing of the complete band forcing forces the two actual minimizers
to agree.  This is the contrapositive used by the nonzero corner client. -/
theorem minimizer_eq_of_band_forcing_eq_zero
    (ν : ℝ) (hν : 0 < ν) (K₀ Kb : E →ₗ[ℝ] E)
    (hK₀ : SkewAdjoint K₀) (hKb : SkewAdjoint Kb)
    (c : D₂ →ₗ[ℝ] E) (V S : Submodule ℝ E) (Q : PairSpace D₂)
    (hband : ‖Kb (WithLp.fst (primalMinimizer ν hν K₀ c V S Q))‖ ^ 2 +
      (ν⁻¹) ^ 2 * ‖Kb (WithLp.snd (primalMinimizer ν hν K₀ c V S Q) -
        K₀ (WithLp.fst (primalMinimizer ν hν K₀ c V S Q)))‖ ^ 2 = 0) :
    primalMinimizer ν hν (K₀ + Kb) c V S Q = primalMinimizer ν hν K₀ c V S Q := by
  have h := minimizer_sub_normalizedEnergy_le_band_forcing
    ν hν K₀ Kb hK₀ hKb c V S Q
  dsimp only at h
  rw [hband] at h
  have hF : WithLp.fst
      (primalMinimizer ν hν (K₀ + Kb) c V S Q - primalMinimizer ν hν K₀ c V S Q) = 0 := by
    have hsq : ‖WithLp.fst
        (primalMinimizer ν hν (K₀ + Kb) c V S Q - primalMinimizer ν hν K₀ c V S Q)‖ ^ 2 = 0 := by
      have hn : 0 < ν ^ 2 := sq_pos_of_pos hν
      have hr : 0 ≤ ‖WithLp.snd
          (primalMinimizer ν hν (K₀ + Kb) c V S Q - primalMinimizer ν hν K₀ c V S Q) -
          (K₀ + Kb) (WithLp.fst
          (primalMinimizer ν hν (K₀ + Kb) c V S Q - primalMinimizer ν hν K₀ c V S Q))‖ ^ 2 :=
        sq_nonneg _
      nlinarith [sq_nonneg ‖WithLp.fst
        (primalMinimizer ν hν (K₀ + Kb) c V S Q - primalMinimizer ν hν K₀ c V S Q)‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hR : WithLp.snd
      (primalMinimizer ν hν (K₀ + Kb) c V S Q - primalMinimizer ν hν K₀ c V S Q) = 0 := by
    have hr : WithLp.snd
        (primalMinimizer ν hν (K₀ + Kb) c V S Q - primalMinimizer ν hν K₀ c V S Q) -
        (K₀ + Kb) (WithLp.fst
        (primalMinimizer ν hν (K₀ + Kb) c V S Q - primalMinimizer ν hν K₀ c V S Q)) = 0 := by
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      have hF0 : 0 ≤ ν ^ 2 * ‖WithLp.fst
          (primalMinimizer ν hν (K₀ + Kb) c V S Q - primalMinimizer ν hν K₀ c V S Q)‖ ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hr0 : 0 ≤ ‖WithLp.snd
          (primalMinimizer ν hν (K₀ + Kb) c V S Q - primalMinimizer ν hν K₀ c V S Q) -
          (K₀ + Kb) (WithLp.fst
          (primalMinimizer ν hν (K₀ + Kb) c V S Q - primalMinimizer ν hν K₀ c V S Q))‖ ^ 2 :=
        sq_nonneg _
      linarith
    rw [hF] at hr
    simpa using hr
  exact sub_eq_zero.mp (FiniteCell.pair_ext hF hR)

/-- On a rectangle, the first component is the actual zero-boundary
Dirichlet corrector gradient. -/
theorem local_dirichletGradient_sub_sq_le_band_forcing
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g₀ gb : Rect.Face U → ℝ) (Q : Datum2) :
    let g₁ := fun f => g₀ f + gb f
    let X₀ := localPrimalMinimizer U ν hν g₀ Q
    let K₀ := Rect.streamOperator U g₀
    let Kb := Rect.streamOperator U gb
    ν ^ 2 * ‖Rect.dirichletGradient U
        (localPotential U ν hν g₁ Q - localPotential U ν hν g₀ Q)‖ ^ 2 ≤
      ‖Kb (WithLp.fst X₀)‖ ^ 2 +
        (ν⁻¹) ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2 := by
  dsimp only
  have h := minimizer_sub_potential_sq_le_band_forcing ν hν
    (Rect.streamOperator U g₀) (Rect.streamOperator U gb)
    (FiniteCell.Grid.stream_skewAdjoint U g₀) (FiniteCell.Grid.stream_skewAdjoint U gb)
    (datumConstant U) (Rect.potZero U) (Rect.solZero U) Q
  rw [← Rect.streamOperator_add] at h
  dsimp only at h
  have hgrad : WithLp.fst
      (localPrimalMinimizer U ν hν (fun f => g₀ f + gb f) Q -
        localPrimalMinimizer U ν hν g₀ Q) =
      Rect.dirichletGradient U
        (localPotential U ν hν (fun f => g₀ f + gb f) Q -
          localPotential U ν hν g₀ Q) := by
    rw [dirichletGradient_localPotential_sub]
    rfl
  rw [← hgrad]
  exact h


/-- Normalization-equivalent gradient form of the coercive band estimate. -/
theorem local_dirichletGradient_sub_sq_le_inv_sq_mul_band_forcing
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g₀ gb : Rect.Face U → ℝ) (Q : Datum2) :
    let g₁ := fun f => g₀ f + gb f
    let X₀ := localPrimalMinimizer U ν hν g₀ Q
    let K₀ := Rect.streamOperator U g₀
    let Kb := Rect.streamOperator U gb
    ‖Rect.dirichletGradient U
        (localPotential U ν hν g₁ Q - localPotential U ν hν g₀ Q)‖ ^ 2 ≤
      (ν⁻¹) ^ 2 * (‖Kb (WithLp.fst X₀)‖ ^ 2 +
        (ν⁻¹) ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2) := by
  dsimp only
  have h := local_dirichletGradient_sub_sq_le_band_forcing U ν hν g₀ gb Q
  dsimp only at h
  have hν2 : 0 < ν ^ 2 := sq_pos_of_pos hν
  apply le_of_mul_le_mul_left (a := ν ^ 2) ?_ hν2
  calc
    ν ^ 2 * ‖Rect.dirichletGradient U
        (localPotential U ν hν (fun f => g₀ f + gb f) Q -
          localPotential U ν hν g₀ Q)‖ ^ 2 ≤
      ‖Rect.streamOperator U gb (WithLp.fst (localPrimalMinimizer U ν hν g₀ Q))‖ ^ 2 +
        (ν⁻¹) ^ 2 * ‖Rect.streamOperator U gb
          (WithLp.snd (localPrimalMinimizer U ν hν g₀ Q) -
            Rect.streamOperator U g₀
              (WithLp.fst (localPrimalMinimizer U ν hν g₀ Q)))‖ ^ 2 := h
    _ = ν ^ 2 * ((ν⁻¹) ^ 2 *
        (‖Rect.streamOperator U gb (WithLp.fst (localPrimalMinimizer U ν hν g₀ Q))‖ ^ 2 +
          (ν⁻¹) ^ 2 * ‖Rect.streamOperator U gb
            (WithLp.snd (localPrimalMinimizer U ν hν g₀ Q) -
              Rect.streamOperator U g₀
                (WithLp.fst (localPrimalMinimizer U ν hν g₀ Q)))‖ ^ 2)) := by
      field_simp [hν.ne']

/-- Exact defect-scale interface: if the complete one-copy band forcing is at
most `ν²ε`, then the actual zero-boundary gradient square is at most `ε`.
This is conditional error control, not a proof that the forcing is small. -/
theorem local_dirichletGradient_sub_sq_le_of_band_forcing_le
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g₀ gb : Rect.Face U → ℝ) (Q : Datum2)
    (ε : ℝ)
    (hband : ‖Rect.streamOperator U gb
          (WithLp.fst (localPrimalMinimizer U ν hν g₀ Q))‖ ^ 2 +
        (ν⁻¹) ^ 2 * ‖Rect.streamOperator U gb
          (WithLp.snd (localPrimalMinimizer U ν hν g₀ Q) -
            Rect.streamOperator U g₀
              (WithLp.fst (localPrimalMinimizer U ν hν g₀ Q)))‖ ^ 2 ≤ ν ^ 2 * ε) :
    ‖Rect.dirichletGradient U
        (localPotential U ν hν (fun f => g₀ f + gb f) Q -
          localPotential U ν hν g₀ Q)‖ ^ 2 ≤ ε := by
  have h := local_dirichletGradient_sub_sq_le_band_forcing U ν hν g₀ gb Q
  dsimp only at h
  apply le_of_mul_le_mul_left (a := ν ^ 2) ?_ (sq_pos_of_pos hν)
  exact h.trans hband

/-- Literal native cumulative-normalized successor version. -/
theorem cumulativeSuccessor_dirichletGradient_sub_sq_le_band_forcing
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (a : PhaseAugmented.Ω × GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    let g₀ := cumulativeNormalizedPhaseCellFaceData D hfinite N U a x
    let gb := normalizedPhaseCellFaceData (AEActualBandData.dyadicBand D hfinite (N + 1))
      a.1.2 U a.2 x a.1.1
    let X₀ := localPrimalMinimizer U ν hν g₀ Q
    let K₀ := Rect.streamOperator U g₀
    let Kb := Rect.streamOperator U gb
    ν ^ 2 * ‖Rect.dirichletGradient U
        (localPotential U ν hν
          (cumulativeNormalizedPhaseCellFaceData D hfinite (N + 1) U a x) Q -
        localPotential U ν hν g₀ Q)‖ ^ 2 ≤
      ‖Kb (WithLp.fst X₀)‖ ^ 2 +
        (ν⁻¹) ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2 := by
  dsimp only
  rw [cumulativeNormalizedPhaseCellFaceData_succ D hfinite N U a x]
  exact local_dirichletGradient_sub_sq_le_band_forcing U ν hν _ _ Q

/-- The same pointwise coercive estimate on the actual bounded augmented
carrier. -/
theorem cumulativeAugmentedSuccessor_dirichletGradient_sub_sq_le_band_forcing
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (a : PhaseAugmented.Ω × GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    let g₀ := augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a x
    let gb := normalizedPhaseCellFaceData (AEActualBandData.dyadicBand D hfinite (N + 1))
      a.1.2 U a.2 x a.1.1
    let X₀ := localPrimalMinimizer U ν hν g₀ Q
    let K₀ := Rect.streamOperator U g₀
    let Kb := Rect.streamOperator U gb
    ν ^ 2 * ‖Rect.dirichletGradient U
        (localPotential U ν hν
          (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a x) Q -
        localPotential U ν hν g₀ Q)‖ ^ 2 ≤
      ‖Kb (WithLp.fst X₀)‖ ^ 2 +
        (ν⁻¹) ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2 := by
  simpa only [augmentedCellFaceData_cumulative] using
    cumulativeSuccessor_dirichletGradient_sub_sq_le_band_forcing
      D hfinite N U a x ν hν Q

end
end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity
