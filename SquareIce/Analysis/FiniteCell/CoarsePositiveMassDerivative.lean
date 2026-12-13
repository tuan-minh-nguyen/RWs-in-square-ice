/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.FiniteCell.CoarseMassDerivative

/-!
# Derivative of the finite-cell coarse quadratic at arbitrary positive mass

At every positive base mass, the exact variational gap and two-mass transport
bound force the minimizing potential and residual components to converge.
Affine competitors at the base and variable masses then squeeze both one-sided
slopes.  The derivative is the potential energy minus the inverse-square-mass
weighted raw residual energy; no differentiability of the minimizer is assumed.
-/

namespace SquareIce.FiniteCell.PositiveMassDerivative

noncomputable section

open scoped BigOperators InnerProductSpace Topology
open Filter TopologicalSpace Set
open SquareIce SquareIce.FiniteCell
open SquareIce.FiniteCell.MassPerturbation
open SquareIce.FiniteCell.MassDerivative
open SquareIce.FiniteCell.VariationalGap

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

private def positivePrimalMinimizer (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) (ν : ℝ) : PairSpace E :=
  if hν : 0 < ν then primalMinimizer ν hν K c U S Q else constantMap c Q

private def positivePotential (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) (ν : ℝ) : E :=
  WithLp.fst (positivePrimalMinimizer K c U S Q ν)

private def positiveResidual (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) (ν : ℝ) : E :=
  WithLp.snd (positivePrimalMinimizer K c U S Q ν) -
    K (positivePotential K c U S Q ν)

omit [FiniteDimensional ℝ D] in
private lemma positivePrimalMinimizer_of_pos (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {ν : ℝ} (hν : 0 < ν) :
    positivePrimalMinimizer K c U S Q ν = primalMinimizer ν hν K c U S Q := by
  simp [positivePrimalMinimizer, hν]

private lemma coarseQuadraticAtUnitExtension_of_pos (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) {ν : ℝ}
    (hν : 0 < ν) :
    coarseQuadraticAtUnitExtension K c U S Q ν =
      inner ℝ Q (coarseOperator ν hν K c U S Q) := by
  simp [MassDerivative.coarseQuadraticAtUnitExtension, hν]

private lemma coarseQuadratic_sub_le_base_competitor (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) {ν ν₀ : ℝ}
    (hν : 0 < ν) (hν₀ : 0 < ν₀) :
    coarseQuadraticAtUnitExtension K c U S Q ν -
        coarseQuadraticAtUnitExtension K c U S Q ν₀ ≤
      (ν - ν₀) * ‖positivePotential K c U S Q ν₀‖ ^ 2 +
        (ν⁻¹ - ν₀⁻¹) * ‖positiveResidual K c U S Q ν₀‖ ^ 2 := by
  let X₀ := primalMinimizer ν₀ hν₀ K c U S Q
  have hv : X₀ - constantMap c Q ∈ pairSubspace U S := by
    simpa only [neg_sub] using (pairSubspace U S).neg_mem
      (constant_sub_primalMinimizer_mem ν₀ hν₀ K c U S Q)
  have hmin := primalMinimizer_energy_le ν hν K c U S Q (X₀ - constantMap c Q) hv
  have heq : constantMap c Q + (X₀ - constantMap c Q) = X₀ := by abel
  rw [heq] at hmin
  rw [coarseQuadraticAtUnitExtension_of_pos K c U S Q hν,
    coarseQuadraticAtUnitExtension_of_pos K c U S Q hν₀,
    coarseOperator_energy ν hν, coarseOperator_energy ν₀ hν₀]
  simp only [positivePotential, positiveResidual,
    positivePrimalMinimizer_of_pos K c U S Q hν₀]
  change streamEnergy ν K (primalMinimizer ν hν K c U S Q) -
      streamEnergy ν₀ K X₀ ≤
    (ν - ν₀) * ‖WithLp.fst X₀‖ ^ 2 +
      (ν⁻¹ - ν₀⁻¹) * ‖WithLp.snd X₀ - K (WithLp.fst X₀)‖ ^ 2
  calc
    streamEnergy ν K (primalMinimizer ν hν K c U S Q) - streamEnergy ν₀ K X₀ ≤
        streamEnergy ν K X₀ - streamEnergy ν₀ K X₀ := sub_le_sub_right hmin _
    _ = _ := by unfold streamEnergy; ring

private lemma base_competitor_sub_le_coarseQuadratic_sub (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) {ν ν₀ : ℝ}
    (hν : 0 < ν) (hν₀ : 0 < ν₀) :
    (ν - ν₀) * ‖positivePotential K c U S Q ν‖ ^ 2 +
        (ν⁻¹ - ν₀⁻¹) * ‖positiveResidual K c U S Q ν‖ ^ 2 ≤
      coarseQuadraticAtUnitExtension K c U S Q ν -
        coarseQuadraticAtUnitExtension K c U S Q ν₀ := by
  let Xν := primalMinimizer ν hν K c U S Q
  have hv : Xν - constantMap c Q ∈ pairSubspace U S := by
    simpa only [neg_sub] using (pairSubspace U S).neg_mem
      (constant_sub_primalMinimizer_mem ν hν K c U S Q)
  have hmin := primalMinimizer_energy_le ν₀ hν₀ K c U S Q
    (Xν - constantMap c Q) hv
  have heq : constantMap c Q + (Xν - constantMap c Q) = Xν := by abel
  rw [heq] at hmin
  rw [coarseQuadraticAtUnitExtension_of_pos K c U S Q hν,
    coarseQuadraticAtUnitExtension_of_pos K c U S Q hν₀,
    coarseOperator_energy ν hν, coarseOperator_energy ν₀ hν₀]
  simp only [positivePotential, positiveResidual,
    positivePrimalMinimizer_of_pos K c U S Q hν]
  change (ν - ν₀) * ‖WithLp.fst Xν‖ ^ 2 +
      (ν⁻¹ - ν₀⁻¹) * ‖WithLp.snd Xν - K (WithLp.fst Xν)‖ ^ 2 ≤
    streamEnergy ν K Xν - streamEnergy ν₀ K (primalMinimizer ν₀ hν₀ K c U S Q)
  have hd : streamEnergy ν₀ K (primalMinimizer ν₀ hν₀ K c U S Q) ≤
      streamEnergy ν₀ K Xν := hmin
  have he : streamEnergy ν K Xν - streamEnergy ν₀ K Xν =
      (ν - ν₀) * ‖WithLp.fst Xν‖ ^ 2 +
        (ν⁻¹ - ν₀⁻¹) * ‖WithLp.snd Xν - K (WithLp.fst Xν)‖ ^ 2 := by
    unfold streamEnergy
    ring
  rw [← he]
  exact sub_le_sub_left hd _

private lemma eventually_pos_at {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    ∀ᶠ ν in 𝓝 ν₀, 0 < ν :=
  isOpen_Ioi.mem_nhds hν₀

omit [FiniteDimensional ℝ E] in
private lemma tendsto_streamEnergy (K : E →ₗ[ℝ] E) (X : PairSpace E)
    {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    Tendsto (fun ν => streamEnergy ν K X) (𝓝 ν₀) (𝓝 (streamEnergy ν₀ K X)) := by
  have h := (tendsto_id.mul_const (‖WithLp.fst X‖ ^ 2)).add
    ((tendsto_id.inv₀ hν₀.ne').mul_const
      (‖WithLp.snd X - K (WithLp.fst X)‖ ^ 2))
  simpa [streamEnergy, id] using h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
private lemma tendsto_coarseMassTransportBound (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (Q : PairSpace D) {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    Tendsto (fun ν => coarseMassTransportBound ν ν₀ K c Q) (𝓝 ν₀)
      (𝓝 (coarseMassTransportBound ν₀ ν₀ K c Q)) := by
  have he := tendsto_streamEnergy K (constantMap c Q) hν₀
  have hi : Tendsto (fun ν : ℝ => ν⁻¹) (𝓝 ν₀) (𝓝 ν₀⁻¹) :=
    tendsto_id.inv₀ hν₀.ne'
  have hii : Tendsto (fun ν : ℝ => (ν * ν₀)⁻¹) (𝓝 ν₀) (𝓝 ((ν₀ * ν₀)⁻¹)) := by
    have hm : Tendsto (fun ν : ℝ => ν * ν₀) (𝓝 ν₀) (𝓝 (ν₀ * ν₀)) :=
      tendsto_id.mul_const ν₀
    exact hm.inv₀ (mul_ne_zero hν₀.ne' hν₀.ne')
  have hmul : Tendsto (fun ν => ν * streamEnergy ν K (constantMap c Q)) (𝓝 ν₀)
      (𝓝 (ν₀ * streamEnergy ν₀ K (constantMap c Q))) := tendsto_id.mul he
  unfold coarseMassTransportBound
  exact ((hi.mul he).add tendsto_const_nhds).add
    (hii.mul (hmul.add tendsto_const_nhds))

private lemma tendsto_coarse_sub (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    Tendsto (fun ν => coarseQuadraticAtUnitExtension K c U S Q ν -
      coarseQuadraticAtUnitExtension K c U S Q ν₀) (𝓝 ν₀) (𝓝 0) := by
  have hbound : Tendsto (fun ν => |ν - ν₀| * coarseMassTransportBound ν ν₀ K c Q)
      (𝓝 ν₀) (𝓝 0) := by
    have hdiff : Tendsto (fun ν : ℝ => ν - ν₀) (𝓝 ν₀) (𝓝 0) := by
      have ht : Tendsto (fun ν : ℝ => ν) (𝓝 ν₀) (𝓝 ν₀) := tendsto_id
      simpa using ht.sub_const ν₀
    have h := hdiff.abs.mul (tendsto_coarseMassTransportBound K c Q hν₀)
    simpa using h
  have habs : Tendsto (fun ν => |coarseQuadraticAtUnitExtension K c U S Q ν -
      coarseQuadraticAtUnitExtension K c U S Q ν₀|) (𝓝 ν₀) (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun ν => abs_nonneg _)) _ hbound
    filter_upwards [eventually_pos_at hν₀] with ν hν
    rw [coarseQuadraticAtUnitExtension_of_pos K c U S Q hν,
      coarseQuadraticAtUnitExtension_of_pos K c U S Q hν₀]
    exact coarseQuadratic_abs_sub_le_transportBound ν hν ν₀ hν₀ K c U S Q
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)

private lemma tendsto_fixed_base_energy (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    Tendsto (fun ν => streamEnergy ν K (positivePrimalMinimizer K c U S Q ν₀))
      (𝓝 ν₀) (𝓝 (coarseQuadraticAtUnitExtension K c U S Q ν₀)) := by
  have h := (tendsto_id.mul_const (‖positivePotential K c U S Q ν₀‖ ^ 2)).add
    ((tendsto_id.inv₀ hν₀.ne').mul_const
      (‖positiveResidual K c U S Q ν₀‖ ^ 2))
  rw [coarseQuadraticAtUnitExtension_of_pos K c U S Q hν₀, coarseOperator_energy]
  simpa [streamEnergy, positivePrimalMinimizer_of_pos K c U S Q hν₀,
    positivePotential, positiveResidual] using h

private lemma tendsto_energy_gap (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    Tendsto (fun ν => streamEnergy ν K
      (positivePrimalMinimizer K c U S Q ν₀ - positivePrimalMinimizer K c U S Q ν))
      (𝓝 ν₀) (𝓝 0) := by
  have hc : Tendsto (coarseQuadraticAtUnitExtension K c U S Q)
      (𝓝 ν₀) (𝓝 (coarseQuadraticAtUnitExtension K c U S Q ν₀)) :=
    tendsto_sub_nhds_zero_iff.mp (tendsto_coarse_sub K c U S Q hν₀)
  have hdiff := (tendsto_fixed_base_energy K c U S Q hν₀).sub hc
  have heq : (fun ν => streamEnergy ν K
      (positivePrimalMinimizer K c U S Q ν₀ - positivePrimalMinimizer K c U S Q ν)) =ᶠ[𝓝 ν₀]
      (fun ν => streamEnergy ν K (positivePrimalMinimizer K c U S Q ν₀) -
        coarseQuadraticAtUnitExtension K c U S Q ν) := by
    filter_upwards [eventually_pos_at hν₀] with ν hν
    let X₀ := primalMinimizer ν₀ hν₀ K c U S Q
    have hv : X₀ - constantMap c Q ∈ pairSubspace U S := by
      simpa only [neg_sub] using (pairSubspace U S).neg_mem
        (constant_sub_primalMinimizer_mem ν₀ hν₀ K c U S Q)
    have hg := streamEnergy_competitor_eq_coarse_add_gap ν hν K c U S Q X₀
      (X₀ - constantMap c Q) (by simp [X₀]) hv
    rw [positivePrimalMinimizer_of_pos K c U S Q hν₀,
      positivePrimalMinimizer_of_pos K c U S Q hν,
      coarseQuadraticAtUnitExtension_of_pos K c U S Q hν]
    rw [norm_residualTransform_sq] at hg
    change streamEnergy ν K (X₀ - primalMinimizer ν hν K c U S Q) =
      streamEnergy ν K X₀ - inner ℝ Q (coarseOperator ν hν K c U S Q)
    linarith
  exact hdiff.congr' heq.symm |> (by simpa using ·)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma tendsto_norm_sq_zero_of_sqrt {l : Filter ℝ} {f : ℝ → E}
    (h : Tendsto (fun ν => ‖f ν‖ ^ 2) l (𝓝 0)) :
    Tendsto (fun ν => ‖f ν‖) l (𝓝 0) := by
  have hs := (Real.continuous_sqrt.tendsto 0).comp h
  change Tendsto (fun ν => √(‖f ν‖ ^ 2)) l (𝓝 (√0)) at hs
  simpa [Real.sqrt_sq (norm_nonneg _)] using hs

private lemma tendsto_positivePotential (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    Tendsto (positivePotential K c U S Q) (𝓝 ν₀)
      (𝓝 (positivePotential K c U S Q ν₀)) := by
  have hgap := tendsto_energy_gap K c U S Q hν₀
  have hright : Tendsto (fun ν : ℝ => ν⁻¹ * streamEnergy ν K
      (positivePrimalMinimizer K c U S Q ν₀ - positivePrimalMinimizer K c U S Q ν))
      (𝓝 ν₀) (𝓝 0) := by
    have hi : Tendsto (fun ν : ℝ => ν⁻¹) (𝓝 ν₀) (𝓝 ν₀⁻¹) :=
      tendsto_id.inv₀ hν₀.ne'
    simpa using hi.mul hgap
  have hsq : Tendsto (fun ν => ‖WithLp.fst
      (positivePrimalMinimizer K c U S Q ν₀ - positivePrimalMinimizer K c U S Q ν)‖ ^ 2)
      (𝓝 ν₀) (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun ν => sq_nonneg _)) _ hright
    filter_upwards [eventually_pos_at hν₀] with ν hν
    have hn : 0 ≤ ν⁻¹ * ‖WithLp.snd
        (positivePrimalMinimizer K c U S Q ν₀ - positivePrimalMinimizer K c U S Q ν) -
        K (WithLp.fst (positivePrimalMinimizer K c U S Q ν₀ -
          positivePrimalMinimizer K c U S Q ν))‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hν.le) (sq_nonneg _)
    have hmul : ν * ‖WithLp.fst
        (positivePrimalMinimizer K c U S Q ν₀ - positivePrimalMinimizer K c U S Q ν)‖ ^ 2 ≤
        streamEnergy ν K (positivePrimalMinimizer K c U S Q ν₀ -
          positivePrimalMinimizer K c U S Q ν) := le_add_of_nonneg_right hn
    calc
      ‖WithLp.fst (positivePrimalMinimizer K c U S Q ν₀ -
        positivePrimalMinimizer K c U S Q ν)‖ ^ 2 =
          ν⁻¹ * (ν * ‖WithLp.fst (positivePrimalMinimizer K c U S Q ν₀ -
            positivePrimalMinimizer K c U S Q ν)‖ ^ 2) := by
              rw [← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hν.le)
  have hnorm := tendsto_norm_sq_zero_of_sqrt hsq
  have hvec : Tendsto (fun ν => positivePotential K c U S Q ν -
      positivePotential K c U S Q ν₀) (𝓝 ν₀) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hnorm' : Tendsto (fun ν => ‖WithLp.fst
        (positivePrimalMinimizer K c U S Q ν₀ - positivePrimalMinimizer K c U S Q ν)‖)
        (𝓝 ν₀) (𝓝 0) := hnorm
    change Tendsto (fun ν => ‖positivePotential K c U S Q ν₀ -
      positivePotential K c U S Q ν‖) (𝓝 ν₀) (𝓝 0) at hnorm'
    simpa only [norm_sub_rev] using hnorm'
  exact tendsto_sub_nhds_zero_iff.mp hvec

private lemma tendsto_positiveResidual (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    Tendsto (positiveResidual K c U S Q) (𝓝 ν₀)
      (𝓝 (positiveResidual K c U S Q ν₀)) := by
  have hgap := tendsto_energy_gap K c U S Q hν₀
  have hright : Tendsto (fun ν : ℝ => ν * streamEnergy ν K
      (positivePrimalMinimizer K c U S Q ν₀ - positivePrimalMinimizer K c U S Q ν))
      (𝓝 ν₀) (𝓝 0) := by simpa using tendsto_id.mul hgap
  have hsq : Tendsto (fun ν => ‖positiveResidual K c U S Q ν₀ -
      positiveResidual K c U S Q ν‖ ^ 2) (𝓝 ν₀) (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun ν => sq_nonneg _)) _ hright
    filter_upwards [eventually_pos_at hν₀] with ν hν
    have hn : 0 ≤ ν * ‖WithLp.fst
        (positivePrimalMinimizer K c U S Q ν₀ - positivePrimalMinimizer K c U S Q ν)‖ ^ 2 :=
      mul_nonneg hν.le (sq_nonneg _)
    have hmul : ν⁻¹ * ‖WithLp.snd
        (positivePrimalMinimizer K c U S Q ν₀ - positivePrimalMinimizer K c U S Q ν) -
        K (WithLp.fst (positivePrimalMinimizer K c U S Q ν₀ -
          positivePrimalMinimizer K c U S Q ν))‖ ^ 2 ≤
        streamEnergy ν K (positivePrimalMinimizer K c U S Q ν₀ -
          positivePrimalMinimizer K c U S Q ν) := le_add_of_nonneg_left hn
    have hres : (WithLp.snd (positivePrimalMinimizer K c U S Q ν₀ -
        positivePrimalMinimizer K c U S Q ν) - K (WithLp.fst
          (positivePrimalMinimizer K c U S Q ν₀ - positivePrimalMinimizer K c U S Q ν))) =
        positiveResidual K c U S Q ν₀ - positiveResidual K c U S Q ν := by
      change (WithLp.snd (positivePrimalMinimizer K c U S Q ν₀) -
        WithLp.snd (positivePrimalMinimizer K c U S Q ν)) -
        K (WithLp.fst (positivePrimalMinimizer K c U S Q ν₀) -
          WithLp.fst (positivePrimalMinimizer K c U S Q ν)) = _
      simp only [positiveResidual, positivePotential, map_sub]
      abel
    rw [← hres]
    calc
      ‖WithLp.snd (positivePrimalMinimizer K c U S Q ν₀ -
          positivePrimalMinimizer K c U S Q ν) - K (WithLp.fst
            (positivePrimalMinimizer K c U S Q ν₀ - positivePrimalMinimizer K c U S Q ν))‖ ^ 2 =
          ν * (ν⁻¹ * ‖WithLp.snd (positivePrimalMinimizer K c U S Q ν₀ -
            positivePrimalMinimizer K c U S Q ν) - K (WithLp.fst
              (positivePrimalMinimizer K c U S Q ν₀ - positivePrimalMinimizer K c U S Q ν))‖ ^ 2) := by
                rw [← mul_assoc, mul_inv_cancel₀ hν.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul hν.le
  have hnorm := tendsto_norm_sq_zero_of_sqrt hsq
  have hvec : Tendsto (fun ν => positiveResidual K c U S Q ν -
      positiveResidual K c U S Q ν₀) (𝓝 ν₀) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_sub_rev] using hnorm
  exact tendsto_sub_nhds_zero_iff.mp hvec

private lemma tendsto_slope_coefficient {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {l : Filter ℝ} (hl : l ≤ 𝓝[≠] ν₀) :
    Tendsto (fun ν : ℝ => (ν⁻¹ - ν₀⁻¹) / (ν - ν₀)) l (𝓝 (-(ν₀ ^ 2)⁻¹)) := by
  have heq : (fun ν : ℝ => (ν⁻¹ - ν₀⁻¹) / (ν - ν₀)) =ᶠ[l]
      (fun ν => -ν₀⁻¹ * ν⁻¹) := by
    filter_upwards [show ∀ᶠ ν in l, ν ≠ ν₀ from hl self_mem_nhdsWithin,
      (eventually_pos_at hν₀).filter_mono (hl.trans nhdsWithin_le_nhds)] with ν hne hpos
    have hν₀ν : ν - ν₀ ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hpos.ne', hν₀.ne', hν₀ν]
    ring
  have ht : Tendsto (fun ν : ℝ => -ν₀⁻¹ * ν⁻¹) l (𝓝 (-(ν₀ ^ 2)⁻¹)) := by
    have hi : Tendsto (fun ν : ℝ => ν⁻¹) (𝓝 ν₀) (𝓝 ν₀⁻¹) :=
      tendsto_id.inv₀ hν₀.ne'
    have hc : Tendsto (fun _ : ℝ => -ν₀⁻¹) (𝓝 ν₀) (𝓝 (-ν₀⁻¹)) := tendsto_const_nhds
    have h := (hc.mul hi).mono_left (hl.trans nhdsWithin_le_nhds)
    have he : -ν₀⁻¹ * ν₀⁻¹ = -(ν₀ ^ 2)⁻¹ := by
      field_simp [hν₀.ne']
    rw [← he]
    exact h
  exact ht.congr' heq.symm

private lemma tendsto_lower_slope (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {l : Filter ℝ} (hl : l ≤ 𝓝[≠] ν₀) :
    Tendsto (fun ν => ‖positivePotential K c U S Q ν‖ ^ 2 +
      ((ν⁻¹ - ν₀⁻¹) / (ν - ν₀)) * ‖positiveResidual K c U S Q ν‖ ^ 2) l
      (𝓝 (‖positivePotential K c U S Q ν₀‖ ^ 2 -
        (ν₀ ^ 2)⁻¹ * ‖positiveResidual K c U S Q ν₀‖ ^ 2)) := by
  have hp := ((tendsto_positivePotential K c U S Q hν₀).norm.pow 2).mono_left
    (hl.trans nhdsWithin_le_nhds)
  have hr := ((tendsto_positiveResidual K c U S Q hν₀).norm.pow 2).mono_left
    (hl.trans nhdsWithin_le_nhds)
  have h := hp.add ((tendsto_slope_coefficient hν₀ hl).mul hr)
  simpa only [neg_mul, sub_eq_add_neg] using h

omit [FiniteDimensional ℝ D] in
private lemma tendsto_upper_slope (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {l : Filter ℝ} (hl : l ≤ 𝓝[≠] ν₀) :
    Tendsto (fun ν => ‖positivePotential K c U S Q ν₀‖ ^ 2 +
      ((ν⁻¹ - ν₀⁻¹) / (ν - ν₀)) * ‖positiveResidual K c U S Q ν₀‖ ^ 2) l
      (𝓝 (‖positivePotential K c U S Q ν₀‖ ^ 2 -
        (ν₀ ^ 2)⁻¹ * ‖positiveResidual K c U S Q ν₀‖ ^ 2)) := by
  have hr : Tendsto (fun _ : ℝ => ‖positiveResidual K c U S Q ν₀‖ ^ 2) l
      (𝓝 (‖positiveResidual K c U S Q ν₀‖ ^ 2)) := tendsto_const_nhds
  have hp : Tendsto (fun _ : ℝ => ‖positivePotential K c U S Q ν₀‖ ^ 2) l
      (𝓝 (‖positivePotential K c U S Q ν₀‖ ^ 2)) := tendsto_const_nhds
  have h := hp.add ((tendsto_slope_coefficient hν₀ hl).mul hr)
  simpa only [neg_mul, sub_eq_add_neg] using h

private lemma lower_slope_le_slope_of_gt (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {ν ν₀ : ℝ} (hν : 0 < ν)
    (hν₀ : 0 < ν₀) (hright : ν₀ < ν) :
    ‖positivePotential K c U S Q ν‖ ^ 2 +
        ((ν⁻¹ - ν₀⁻¹) / (ν - ν₀)) * ‖positiveResidual K c U S Q ν‖ ^ 2 ≤
      slope (coarseQuadraticAtUnitExtension K c U S Q) ν₀ ν := by
  have hdiff := base_competitor_sub_le_coarseQuadratic_sub K c U S Q hν hν₀
  have hne : ν ≠ ν₀ := ne_of_gt hright
  rw [slope_def_field]
  apply (le_div_iff₀ (sub_pos.mpr hright)).mpr
  calc
    (‖positivePotential K c U S Q ν‖ ^ 2 +
        ((ν⁻¹ - ν₀⁻¹) / (ν - ν₀)) * ‖positiveResidual K c U S Q ν‖ ^ 2) * (ν - ν₀) =
        (ν - ν₀) * ‖positivePotential K c U S Q ν‖ ^ 2 +
          (ν⁻¹ - ν₀⁻¹) * ‖positiveResidual K c U S Q ν‖ ^ 2 := by
            field_simp [hν.ne', hν₀.ne', sub_ne_zero.mpr hne]
    _ ≤ _ := hdiff

private lemma slope_le_upper_slope_of_gt (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {ν ν₀ : ℝ} (hν : 0 < ν)
    (hν₀ : 0 < ν₀) (hright : ν₀ < ν) :
    slope (coarseQuadraticAtUnitExtension K c U S Q) ν₀ ν ≤
      ‖positivePotential K c U S Q ν₀‖ ^ 2 +
        ((ν⁻¹ - ν₀⁻¹) / (ν - ν₀)) * ‖positiveResidual K c U S Q ν₀‖ ^ 2 := by
  have hdiff := coarseQuadratic_sub_le_base_competitor K c U S Q hν hν₀
  have hne : ν ≠ ν₀ := ne_of_gt hright
  rw [slope_def_field]
  apply (div_le_iff₀ (sub_pos.mpr hright)).mpr
  calc
    coarseQuadraticAtUnitExtension K c U S Q ν -
        coarseQuadraticAtUnitExtension K c U S Q ν₀ ≤
      (ν - ν₀) * ‖positivePotential K c U S Q ν₀‖ ^ 2 +
        (ν⁻¹ - ν₀⁻¹) * ‖positiveResidual K c U S Q ν₀‖ ^ 2 := hdiff
    _ = (‖positivePotential K c U S Q ν₀‖ ^ 2 +
        ((ν⁻¹ - ν₀⁻¹) / (ν - ν₀)) * ‖positiveResidual K c U S Q ν₀‖ ^ 2) * (ν - ν₀) := by
          field_simp [hν.ne', hν₀.ne', sub_ne_zero.mpr hne]

private lemma upper_slope_le_slope_of_lt (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {ν ν₀ : ℝ} (hν : 0 < ν)
    (hν₀ : 0 < ν₀) (hleft : ν < ν₀) :
    ‖positivePotential K c U S Q ν₀‖ ^ 2 +
        ((ν⁻¹ - ν₀⁻¹) / (ν - ν₀)) * ‖positiveResidual K c U S Q ν₀‖ ^ 2 ≤
      slope (coarseQuadraticAtUnitExtension K c U S Q) ν₀ ν := by
  have hdiff := coarseQuadratic_sub_le_base_competitor K c U S Q hν hν₀
  have hne : ν ≠ ν₀ := ne_of_lt hleft
  rw [slope_def_field]
  apply (le_div_iff_of_neg (sub_neg.mpr hleft)).mpr
  calc
    coarseQuadraticAtUnitExtension K c U S Q ν -
        coarseQuadraticAtUnitExtension K c U S Q ν₀ ≤
      (ν - ν₀) * ‖positivePotential K c U S Q ν₀‖ ^ 2 +
        (ν⁻¹ - ν₀⁻¹) * ‖positiveResidual K c U S Q ν₀‖ ^ 2 := hdiff
    _ = (‖positivePotential K c U S Q ν₀‖ ^ 2 +
        ((ν⁻¹ - ν₀⁻¹) / (ν - ν₀)) * ‖positiveResidual K c U S Q ν₀‖ ^ 2) * (ν - ν₀) := by
          field_simp [hν.ne', hν₀.ne', sub_ne_zero.mpr hne]

private lemma slope_le_lower_slope_of_lt (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {ν ν₀ : ℝ} (hν : 0 < ν)
    (hν₀ : 0 < ν₀) (hleft : ν < ν₀) :
    slope (coarseQuadraticAtUnitExtension K c U S Q) ν₀ ν ≤
      ‖positivePotential K c U S Q ν‖ ^ 2 +
        ((ν⁻¹ - ν₀⁻¹) / (ν - ν₀)) * ‖positiveResidual K c U S Q ν‖ ^ 2 := by
  have hdiff := base_competitor_sub_le_coarseQuadratic_sub K c U S Q hν hν₀
  have hne : ν ≠ ν₀ := ne_of_lt hleft
  rw [slope_def_field]
  apply (div_le_iff_of_neg (sub_neg.mpr hleft)).mpr
  calc
    (‖positivePotential K c U S Q ν‖ ^ 2 +
        ((ν⁻¹ - ν₀⁻¹) / (ν - ν₀)) * ‖positiveResidual K c U S Q ν‖ ^ 2) * (ν - ν₀) =
        (ν - ν₀) * ‖positivePotential K c U S Q ν‖ ^ 2 +
          (ν⁻¹ - ν₀⁻¹) * ‖positiveResidual K c U S Q ν‖ ^ 2 := by
            field_simp [hν.ne', hν₀.ne', sub_ne_zero.mpr hne]
    _ ≤ _ := hdiff

/-- The native coarse quadratic has a two-sided derivative at every positive
mass.  Its value uses the minimizing potential and raw residual at that mass. -/
theorem hasDerivAt_coarseQuadraticAtUnitExtension_of_pos (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D)
    {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    HasDerivAt (coarseQuadraticAtUnitExtension K c U S Q)
      (‖WithLp.fst (primalMinimizer ν₀ hν₀ K c U S Q)‖ ^ 2 -
        (ν₀ ^ 2)⁻¹ * ‖WithLp.snd (primalMinimizer ν₀ hν₀ K c U S Q) -
          K (WithLp.fst (primalMinimizer ν₀ hν₀ K c U S Q))‖ ^ 2) ν₀ := by
  rw [← positivePrimalMinimizer_of_pos K c U S Q hν₀]
  change HasDerivAt (coarseQuadraticAtUnitExtension K c U S Q)
    (‖positivePotential K c U S Q ν₀‖ ^ 2 -
      (ν₀ ^ 2)⁻¹ * ‖positiveResidual K c U S Q ν₀‖ ^ 2) ν₀
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  have hleft : 𝓝[<] (ν₀ : ℝ) ≤ 𝓝[≠] ν₀ :=
    nhdsWithin_mono _ (fun _ h => ne_of_lt h)
  have hright : 𝓝[>] (ν₀ : ℝ) ≤ 𝓝[≠] ν₀ :=
    nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_upper_slope K c U S Q hν₀ hleft)
      (tendsto_lower_slope K c U S Q hν₀ hleft)
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_pos_at hν₀).filter_mono nhdsWithin_le_nhds] with ν hlt hν
      exact upper_slope_le_slope_of_lt K c U S Q hν hν₀ hlt
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_pos_at hν₀).filter_mono nhdsWithin_le_nhds] with ν hlt hν
      exact slope_le_lower_slope_of_lt K c U S Q hν hν₀ hlt
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_lower_slope K c U S Q hν₀ hright)
      (tendsto_upper_slope K c U S Q hν₀ hright)
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_pos_at hν₀).filter_mono nhdsWithin_le_nhds] with ν hgt hν
      exact lower_slope_le_slope_of_gt K c U S Q hν hν₀ hgt
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_pos_at hν₀).filter_mono nhdsWithin_le_nhds] with ν hgt hν
      exact slope_le_upper_slope_of_gt K c U S Q hν hν₀ hgt

open SquareIce.CellGrid

/-- Literal rectangular-stream specialization of the positive-mass derivative. -/
theorem hasDerivAt_grid_coarseQuadraticAtUnitExtension_of_pos
    (R : Rect) (h : R.Face → ℝ) (Q : PairSpace (EuclideanSpace ℝ (Fin 2)))
    {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    HasDerivAt (coarseQuadraticAtUnitExtension (Rect.streamOperator R h)
      (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q)
      (‖WithLp.fst (primalMinimizer ν₀ hν₀ (Rect.streamOperator R h)
        (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q)‖ ^ 2 -
      (ν₀ ^ 2)⁻¹ * ‖WithLp.snd (primalMinimizer ν₀ hν₀ (Rect.streamOperator R h)
        (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q) -
        (Rect.streamOperator R h) (WithLp.fst (primalMinimizer ν₀ hν₀
          (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
          (Rect.potZero R) (Rect.solZero R) Q))‖ ^ 2) ν₀ := by
  exact hasDerivAt_coarseQuadraticAtUnitExtension_of_pos (Rect.streamOperator R h)
    (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q hν₀

end
end SquareIce.FiniteCell.PositiveMassDerivative
