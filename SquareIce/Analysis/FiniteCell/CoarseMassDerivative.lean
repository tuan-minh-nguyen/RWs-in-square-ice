import Mathlib.Analysis.Calculus.Deriv.Slope
/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.FiniteCell.UnitSlitTransport
import SquareIce.Analysis.FiniteCell.VariationalGap

/-!
# Unit-mass derivative of the finite-cell coarse quadratic form

The exact variational gap and unit-slit transport force the minimizing
potential and residual components to converge at unit mass.  Two affine
competitor inequalities then identify the derivative of the minimum, without
assuming that the minimizer itself is differentiable.
-/

namespace SquareIce.FiniteCell.MassDerivative

noncomputable section

open scoped BigOperators InnerProductSpace Topology
open Filter TopologicalSpace Set
open SquareIce SquareIce.FiniteCell
open SquareIce.FiniteCell.MassPerturbation
open SquareIce.FiniteCell.UnitSlitTransport
open SquareIce.FiniteCell.VariationalGap

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

/-- The coarse quadratic on positive masses, extended by zero on the closed
nonpositive half-line.  Only its behaviour near mass one is used below. -/
def coarseQuadraticAtUnitExtension (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) (ν : ℝ) : ℝ :=
  if hν : 0 < ν then inner ℝ Q (coarseOperator ν hν K c U S Q) else 0

private def unitPrimalMinimizer (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) (ν : ℝ) : PairSpace E :=
  if hν : 0 < ν then primalMinimizer ν hν K c U S Q else constantMap c Q

private def unitPotential (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) (ν : ℝ) : E :=
  WithLp.fst (unitPrimalMinimizer K c U S Q ν)

private def unitResidual (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) (ν : ℝ) : E :=
  WithLp.snd (unitPrimalMinimizer K c U S Q ν) - K (unitPotential K c U S Q ν)

omit [FiniteDimensional ℝ D] in
private lemma unitPrimalMinimizer_of_pos (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {ν : ℝ} (hν : 0 < ν) :
    unitPrimalMinimizer K c U S Q ν = primalMinimizer ν hν K c U S Q := by
  simp [unitPrimalMinimizer, hν]

omit [FiniteDimensional ℝ D] in
private lemma unitPrimalMinimizer_one (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) :
    unitPrimalMinimizer K c U S Q 1 = primalMinimizer 1 one_pos K c U S Q := by
  simp [unitPrimalMinimizer]

private lemma coarseQuadraticAtUnitExtension_of_pos (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) {ν : ℝ}
    (hν : 0 < ν) :
    coarseQuadraticAtUnitExtension K c U S Q ν =
      inner ℝ Q (coarseOperator ν hν K c U S Q) := by
  simp [coarseQuadraticAtUnitExtension, hν]

private lemma coarseQuadraticAtUnitExtension_one (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) :
    coarseQuadraticAtUnitExtension K c U S Q 1 =
      inner ℝ Q (coarseOperator 1 one_pos K c U S Q) := by
  simp [coarseQuadraticAtUnitExtension]

private lemma coarseQuadratic_sub_le_unit_competitor (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) {ν : ℝ}
    (hν : 0 < ν) :
    coarseQuadraticAtUnitExtension K c U S Q ν -
        coarseQuadraticAtUnitExtension K c U S Q 1 ≤
      (ν - 1) * ‖unitPotential K c U S Q 1‖ ^ 2 +
        (ν⁻¹ - 1) * ‖unitResidual K c U S Q 1‖ ^ 2 := by
  let Xμ := primalMinimizer 1 one_pos K c U S Q
  have hv : Xμ - constantMap c Q ∈ pairSubspace U S := by
    simpa only [neg_sub] using (pairSubspace U S).neg_mem
      (constant_sub_primalMinimizer_mem 1 one_pos K c U S Q)
  have hmin := primalMinimizer_energy_le ν hν K c U S Q (Xμ - constantMap c Q) hv
  have heq : constantMap c Q + (Xμ - constantMap c Q) = Xμ := by abel
  rw [heq] at hmin
  rw [coarseQuadraticAtUnitExtension_of_pos K c U S Q hν,
    coarseQuadraticAtUnitExtension_one, coarseOperator_energy ν hν,
    coarseOperator_energy 1 one_pos]
  simp only [unitPotential, unitResidual, unitPrimalMinimizer_one]
  change streamEnergy ν K (primalMinimizer ν hν K c U S Q) -
      streamEnergy 1 K Xμ ≤
    (ν - 1) * ‖WithLp.fst Xμ‖ ^ 2 +
      (ν⁻¹ - 1) * ‖WithLp.snd Xμ - K (WithLp.fst Xμ)‖ ^ 2
  calc
    streamEnergy ν K (primalMinimizer ν hν K c U S Q) - streamEnergy 1 K Xμ ≤
        streamEnergy ν K Xμ - streamEnergy 1 K Xμ := sub_le_sub_right hmin _
    _ = _ := by unfold streamEnergy; simp only [inv_one, one_mul]; ring

private lemma unit_competitor_sub_le_coarseQuadratic_sub (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) {ν : ℝ}
    (hν : 0 < ν) :
    (ν - 1) * ‖unitPotential K c U S Q ν‖ ^ 2 +
        (ν⁻¹ - 1) * ‖unitResidual K c U S Q ν‖ ^ 2 ≤
      coarseQuadraticAtUnitExtension K c U S Q ν -
        coarseQuadraticAtUnitExtension K c U S Q 1 := by
  let Xν := primalMinimizer ν hν K c U S Q
  have hv : Xν - constantMap c Q ∈ pairSubspace U S := by
    simpa only [neg_sub] using (pairSubspace U S).neg_mem
      (constant_sub_primalMinimizer_mem ν hν K c U S Q)
  have hmin := primalMinimizer_energy_le 1 one_pos K c U S Q (Xν - constantMap c Q) hv
  have heq : constantMap c Q + (Xν - constantMap c Q) = Xν := by abel
  rw [heq] at hmin
  rw [coarseQuadraticAtUnitExtension_of_pos K c U S Q hν,
    coarseQuadraticAtUnitExtension_one, coarseOperator_energy ν hν,
    coarseOperator_energy 1 one_pos]
  simp only [unitPotential, unitResidual, unitPrimalMinimizer_of_pos K c U S Q hν]
  change (ν - 1) * ‖WithLp.fst Xν‖ ^ 2 +
      (ν⁻¹ - 1) * ‖WithLp.snd Xν - K (WithLp.fst Xν)‖ ^ 2 ≤
    streamEnergy ν K Xν - streamEnergy 1 K (primalMinimizer 1 one_pos K c U S Q)
  have hd : streamEnergy 1 K (primalMinimizer 1 one_pos K c U S Q) ≤
      streamEnergy 1 K Xν := hmin
  have he : streamEnergy ν K Xν - streamEnergy 1 K Xν =
      (ν - 1) * ‖WithLp.fst Xν‖ ^ 2 +
        (ν⁻¹ - 1) * ‖WithLp.snd Xν - K (WithLp.fst Xν)‖ ^ 2 := by
    unfold streamEnergy
    simp only [inv_one, one_mul]
    ring
  rw [← he]
  exact sub_le_sub_left hd _

private lemma eventually_unit_slit :
    ∀ᶠ ν in 𝓝 (1 : ℝ), 0 < ν ∧ (1 / 2 : ℝ) ≤ ν ∧ ν ≤ 3 / 2 := by
  have h := isOpen_Ioo.mem_nhds
    (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Ioo (1 / 2) (3 / 2))
  filter_upwards [h] with ν hν
  exact ⟨by linarith [hν.1], hν.1.le, hν.2.le⟩

private lemma tendsto_unit_coarse_sub (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) :
    Tendsto (fun ν => coarseQuadraticAtUnitExtension K c U S Q ν -
      coarseQuadraticAtUnitExtension K c U S Q 1) (𝓝 1) (𝓝 0) := by
  let C := 9 * streamEnergy 1 K (constantMap c Q)
  have hbound : Tendsto (fun ν : ℝ => |ν - 1| * C) (𝓝 1) (𝓝 0) := by
    have hid : Tendsto (fun ν : ℝ => ν) (𝓝 1) (𝓝 1) := tendsto_id
    have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝 1) (𝓝 1) := tendsto_const_nhds
    have h := ((hid.sub hone).abs).mul_const C
    simpa using h
  have habs : Tendsto (fun ν => |coarseQuadraticAtUnitExtension K c U S Q ν -
      coarseQuadraticAtUnitExtension K c U S Q 1|) (𝓝 1) (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun ν => abs_nonneg _)) _ hbound
    filter_upwards [eventually_unit_slit] with ν hν
    rw [coarseQuadraticAtUnitExtension_of_pos K c U S Q hν.1,
      coarseQuadraticAtUnitExtension_one]
    calc
      _ ≤ 9 * |ν - 1| * streamEnergy 1 K (constantMap c Q) :=
        coarseQuadratic_abs_sub_unit_le_nine ν hν.1 hν.2.1 hν.2.2 K c U S Q
      _ = |ν - 1| * C := by dsimp [C]; ring
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)

private lemma tendsto_fixed_unit_energy (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) :
    Tendsto (fun ν => streamEnergy ν K (unitPrimalMinimizer K c U S Q 1))
      (𝓝 1) (𝓝 (coarseQuadraticAtUnitExtension K c U S Q 1)) := by
  have h := (tendsto_id.mul_const (‖unitPotential K c U S Q 1‖ ^ 2)).add
    ((tendsto_id.inv₀ (by norm_num : (1 : ℝ) ≠ 0)).mul_const
      (‖unitResidual K c U S Q 1‖ ^ 2))
  rw [coarseQuadraticAtUnitExtension_one, coarseOperator_energy]
  simpa [streamEnergy, unitPrimalMinimizer_one, unitPotential, unitResidual] using h

private lemma tendsto_unit_energy_gap (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) :
    Tendsto (fun ν => streamEnergy ν K
      (unitPrimalMinimizer K c U S Q 1 - unitPrimalMinimizer K c U S Q ν))
      (𝓝 1) (𝓝 0) := by
  have hc : Tendsto (coarseQuadraticAtUnitExtension K c U S Q)
      (𝓝 1) (𝓝 (coarseQuadraticAtUnitExtension K c U S Q 1)) :=
    tendsto_sub_nhds_zero_iff.mp (tendsto_unit_coarse_sub K c U S Q)
  have hdiff := (tendsto_fixed_unit_energy K c U S Q).sub hc
  have heq : (fun ν => streamEnergy ν K
      (unitPrimalMinimizer K c U S Q 1 - unitPrimalMinimizer K c U S Q ν)) =ᶠ[𝓝 1]
      (fun ν => streamEnergy ν K (unitPrimalMinimizer K c U S Q 1) -
        coarseQuadraticAtUnitExtension K c U S Q ν) := by
    filter_upwards [eventually_unit_slit] with ν hν
    let X1 := primalMinimizer 1 one_pos K c U S Q
    have hv : X1 - constantMap c Q ∈ pairSubspace U S := by
      simpa only [neg_sub] using (pairSubspace U S).neg_mem
        (constant_sub_primalMinimizer_mem 1 one_pos K c U S Q)
    have hg := streamEnergy_competitor_eq_coarse_add_gap ν hν.1 K c U S Q X1
      (X1 - constantMap c Q) (by simp [X1]) hv
    rw [unitPrimalMinimizer_one, unitPrimalMinimizer_of_pos K c U S Q hν.1,
      coarseQuadraticAtUnitExtension_of_pos K c U S Q hν.1]
    rw [norm_residualTransform_sq] at hg
    change streamEnergy ν K (X1 - primalMinimizer ν hν.1 K c U S Q) =
      streamEnergy ν K X1 - inner ℝ Q (coarseOperator ν hν.1 K c U S Q)
    linarith
  exact hdiff.congr' heq.symm |> (by simpa using ·)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma tendsto_norm_sq_zero_of_sqrt {l : Filter ℝ} {f : ℝ → E}
    (h : Tendsto (fun ν => ‖f ν‖ ^ 2) l (𝓝 0)) :
    Tendsto (fun ν => ‖f ν‖) l (𝓝 0) := by
  have hs := (Real.continuous_sqrt.tendsto 0).comp h
  change Tendsto (fun ν => √(‖f ν‖ ^ 2)) l (𝓝 (√0)) at hs
  simpa [Real.sqrt_sq (norm_nonneg _)] using hs

private lemma tendsto_unitPotential (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) :
    Tendsto (unitPotential K c U S Q) (𝓝 1) (𝓝 (unitPotential K c U S Q 1)) := by
  have hgap := tendsto_unit_energy_gap K c U S Q
  have hright : Tendsto (fun ν : ℝ => ν⁻¹ * streamEnergy ν K
      (unitPrimalMinimizer K c U S Q 1 - unitPrimalMinimizer K c U S Q ν))
      (𝓝 1) (𝓝 0) := by
    have hi := (tendsto_id.inv₀ (by norm_num : (1 : ℝ) ≠ 0))
    simpa using hi.mul hgap
  have hsq : Tendsto (fun ν => ‖WithLp.fst
      (unitPrimalMinimizer K c U S Q 1 - unitPrimalMinimizer K c U S Q ν)‖ ^ 2)
      (𝓝 1) (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun ν => sq_nonneg _)) _ hright
    filter_upwards [eventually_unit_slit] with ν hν
    have hn : 0 ≤ ν⁻¹ * ‖WithLp.snd
        (unitPrimalMinimizer K c U S Q 1 - unitPrimalMinimizer K c U S Q ν) -
        K (WithLp.fst (unitPrimalMinimizer K c U S Q 1 -
          unitPrimalMinimizer K c U S Q ν))‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hν.1.le) (sq_nonneg _)
    have hmul : ν * ‖WithLp.fst
        (unitPrimalMinimizer K c U S Q 1 - unitPrimalMinimizer K c U S Q ν)‖ ^ 2 ≤
        streamEnergy ν K (unitPrimalMinimizer K c U S Q 1 -
          unitPrimalMinimizer K c U S Q ν) := le_add_of_nonneg_right hn
    calc
      ‖WithLp.fst (unitPrimalMinimizer K c U S Q 1 -
        unitPrimalMinimizer K c U S Q ν)‖ ^ 2 =
          ν⁻¹ * (ν * ‖WithLp.fst (unitPrimalMinimizer K c U S Q 1 -
            unitPrimalMinimizer K c U S Q ν)‖ ^ 2) := by
              rw [← mul_assoc, inv_mul_cancel₀ hν.1.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hν.1.le)
  have hnorm := tendsto_norm_sq_zero_of_sqrt hsq
  have hvec : Tendsto (fun ν => unitPotential K c U S Q ν - unitPotential K c U S Q 1)
      (𝓝 1) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hnorm' : Tendsto (fun ν => ‖WithLp.fst
        (unitPrimalMinimizer K c U S Q 1 - unitPrimalMinimizer K c U S Q ν)‖)
        (𝓝 1) (𝓝 0) := hnorm
    change Tendsto (fun ν => ‖unitPotential K c U S Q 1 - unitPotential K c U S Q ν‖)
      (𝓝 1) (𝓝 0) at hnorm'
    simpa only [norm_sub_rev] using hnorm' 
  exact tendsto_sub_nhds_zero_iff.mp hvec

private lemma tendsto_unitResidual (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) :
    Tendsto (unitResidual K c U S Q) (𝓝 1) (𝓝 (unitResidual K c U S Q 1)) := by
  have hgap := tendsto_unit_energy_gap K c U S Q
  have hright : Tendsto (fun ν : ℝ => ν * streamEnergy ν K
      (unitPrimalMinimizer K c U S Q 1 - unitPrimalMinimizer K c U S Q ν))
      (𝓝 1) (𝓝 0) := by simpa using tendsto_id.mul hgap
  have hsq : Tendsto (fun ν => ‖unitResidual K c U S Q 1 -
      unitResidual K c U S Q ν‖ ^ 2) (𝓝 1) (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun ν => sq_nonneg _)) _ hright
    filter_upwards [eventually_unit_slit] with ν hν
    have hn : 0 ≤ ν * ‖WithLp.fst
        (unitPrimalMinimizer K c U S Q 1 - unitPrimalMinimizer K c U S Q ν)‖ ^ 2 :=
      mul_nonneg hν.1.le (sq_nonneg _)
    have hmul : ν⁻¹ * ‖WithLp.snd
        (unitPrimalMinimizer K c U S Q 1 - unitPrimalMinimizer K c U S Q ν) -
        K (WithLp.fst (unitPrimalMinimizer K c U S Q 1 -
          unitPrimalMinimizer K c U S Q ν))‖ ^ 2 ≤
        streamEnergy ν K (unitPrimalMinimizer K c U S Q 1 -
          unitPrimalMinimizer K c U S Q ν) := le_add_of_nonneg_left hn
    have hres : (WithLp.snd (unitPrimalMinimizer K c U S Q 1 -
        unitPrimalMinimizer K c U S Q ν) - K (WithLp.fst
          (unitPrimalMinimizer K c U S Q 1 - unitPrimalMinimizer K c U S Q ν))) =
        unitResidual K c U S Q 1 - unitResidual K c U S Q ν := by
      change (WithLp.snd (unitPrimalMinimizer K c U S Q 1) -
        WithLp.snd (unitPrimalMinimizer K c U S Q ν)) -
        K (WithLp.fst (unitPrimalMinimizer K c U S Q 1) -
          WithLp.fst (unitPrimalMinimizer K c U S Q ν)) = _
      simp only [unitResidual, unitPotential, map_sub]
      abel
    rw [← hres]
    calc
      ‖WithLp.snd (unitPrimalMinimizer K c U S Q 1 -
          unitPrimalMinimizer K c U S Q ν) - K (WithLp.fst
            (unitPrimalMinimizer K c U S Q 1 - unitPrimalMinimizer K c U S Q ν))‖ ^ 2 =
          ν * (ν⁻¹ * ‖WithLp.snd (unitPrimalMinimizer K c U S Q 1 -
            unitPrimalMinimizer K c U S Q ν) - K (WithLp.fst
              (unitPrimalMinimizer K c U S Q 1 - unitPrimalMinimizer K c U S Q ν))‖ ^ 2) := by
                rw [← mul_assoc, mul_inv_cancel₀ hν.1.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul hν.1.le
  have hnorm := tendsto_norm_sq_zero_of_sqrt hsq
  have hvec : Tendsto (fun ν => unitResidual K c U S Q ν - unitResidual K c U S Q 1)
      (𝓝 1) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_sub_rev] using hnorm
  exact tendsto_sub_nhds_zero_iff.mp hvec

private lemma tendsto_unit_slope_coefficient {l : Filter ℝ} (hl : l ≤ 𝓝[≠] 1) :
    Tendsto (fun ν : ℝ => (ν⁻¹ - 1) / (ν - 1)) l (𝓝 (-1)) := by
  have heq : (fun ν : ℝ => (ν⁻¹ - 1) / (ν - 1)) =ᶠ[l] (fun ν => -ν⁻¹) := by
    filter_upwards [show ∀ᶠ ν in l, ν ≠ 1 from hl self_mem_nhdsWithin,
      eventually_unit_slit.filter_mono (hl.trans nhdsWithin_le_nhds)] with ν hne hpos
    have hν1 : ν - 1 ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hpos.1.ne', hν1] 
    ring
  have ht : Tendsto (fun ν : ℝ => -ν⁻¹) l (𝓝 (-1)) := by
    have hi := (tendsto_id.inv₀ (by norm_num : (1 : ℝ) ≠ 0)).neg
    exact (hi.mono_left (hl.trans nhdsWithin_le_nhds)) |> (by simpa using ·)
  exact ht.congr' heq.symm

private lemma tendsto_unit_lower_slope (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {l : Filter ℝ} (hl : l ≤ 𝓝[≠] 1) :
    Tendsto (fun ν => ‖unitPotential K c U S Q ν‖ ^ 2 +
      ((ν⁻¹ - 1) / (ν - 1)) * ‖unitResidual K c U S Q ν‖ ^ 2) l
      (𝓝 (‖unitPotential K c U S Q 1‖ ^ 2 - ‖unitResidual K c U S Q 1‖ ^ 2)) := by
  have hp := ((tendsto_unitPotential K c U S Q).norm.pow 2).mono_left
    (hl.trans nhdsWithin_le_nhds)
  have hr := ((tendsto_unitResidual K c U S Q).norm.pow 2).mono_left
    (hl.trans nhdsWithin_le_nhds)
  have hc := tendsto_unit_slope_coefficient hl
  have h := hp.add (hc.mul hr)
  simpa only [norm_one, pow_two, one_mul, neg_one_mul, one_div, sub_eq_add_neg] using h

omit [FiniteDimensional ℝ D] in
private lemma tendsto_unit_upper_slope (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {l : Filter ℝ} (hl : l ≤ 𝓝[≠] 1) :
    Tendsto (fun ν => ‖unitPotential K c U S Q 1‖ ^ 2 +
      ((ν⁻¹ - 1) / (ν - 1)) * ‖unitResidual K c U S Q 1‖ ^ 2) l
      (𝓝 (‖unitPotential K c U S Q 1‖ ^ 2 - ‖unitResidual K c U S Q 1‖ ^ 2)) := by
  have hr : Tendsto (fun _ : ℝ => ‖unitResidual K c U S Q 1‖ ^ 2) l
      (𝓝 (‖unitResidual K c U S Q 1‖ ^ 2)) := tendsto_const_nhds
  have hp : Tendsto (fun _ : ℝ => ‖unitPotential K c U S Q 1‖ ^ 2) l
      (𝓝 (‖unitPotential K c U S Q 1‖ ^ 2)) := tendsto_const_nhds
  have h := hp.add ((tendsto_unit_slope_coefficient hl).mul hr)
  simpa only [neg_one_mul, one_div, sub_eq_add_neg] using h

private lemma lower_slope_le_slope_of_gt (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {ν : ℝ} (hν : 0 < ν)
    (hright : 1 < ν) :
    ‖unitPotential K c U S Q ν‖ ^ 2 +
        ((ν⁻¹ - 1) / (ν - 1)) * ‖unitResidual K c U S Q ν‖ ^ 2 ≤
      slope (coarseQuadraticAtUnitExtension K c U S Q) 1 ν := by
  have hdiff := unit_competitor_sub_le_coarseQuadratic_sub K c U S Q hν
  have hne : ν ≠ 1 := ne_of_gt hright
  rw [slope_def_field]
  apply (le_div_iff₀ (sub_pos.mpr hright)).mpr
  calc
    (‖unitPotential K c U S Q ν‖ ^ 2 +
        ((ν⁻¹ - 1) / (ν - 1)) * ‖unitResidual K c U S Q ν‖ ^ 2) * (ν - 1) =
        (ν - 1) * ‖unitPotential K c U S Q ν‖ ^ 2 +
          (ν⁻¹ - 1) * ‖unitResidual K c U S Q ν‖ ^ 2 := by
            field_simp [hν.ne', sub_ne_zero.mpr hne] 
    _ ≤ _ := hdiff

private lemma slope_le_upper_slope_of_gt (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {ν : ℝ} (hν : 0 < ν)
    (hright : 1 < ν) :
    slope (coarseQuadraticAtUnitExtension K c U S Q) 1 ν ≤
      ‖unitPotential K c U S Q 1‖ ^ 2 +
        ((ν⁻¹ - 1) / (ν - 1)) * ‖unitResidual K c U S Q 1‖ ^ 2 := by
  have hdiff := coarseQuadratic_sub_le_unit_competitor K c U S Q hν
  have hne : ν ≠ 1 := ne_of_gt hright
  rw [slope_def_field]
  apply (div_le_iff₀ (sub_pos.mpr hright)).mpr
  calc
    coarseQuadraticAtUnitExtension K c U S Q ν -
        coarseQuadraticAtUnitExtension K c U S Q 1 ≤
      (ν - 1) * ‖unitPotential K c U S Q 1‖ ^ 2 +
        (ν⁻¹ - 1) * ‖unitResidual K c U S Q 1‖ ^ 2 := hdiff
    _ = (‖unitPotential K c U S Q 1‖ ^ 2 +
        ((ν⁻¹ - 1) / (ν - 1)) * ‖unitResidual K c U S Q 1‖ ^ 2) * (ν - 1) := by
          field_simp [hν.ne', sub_ne_zero.mpr hne] 

private lemma upper_slope_le_slope_of_lt (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {ν : ℝ} (hν : 0 < ν)
    (hleft : ν < 1) :
    ‖unitPotential K c U S Q 1‖ ^ 2 +
        ((ν⁻¹ - 1) / (ν - 1)) * ‖unitResidual K c U S Q 1‖ ^ 2 ≤
      slope (coarseQuadraticAtUnitExtension K c U S Q) 1 ν := by
  have hdiff := coarseQuadratic_sub_le_unit_competitor K c U S Q hν
  have hne : ν ≠ 1 := ne_of_lt hleft
  rw [slope_def_field]
  apply (le_div_iff_of_neg (sub_neg.mpr hleft)).mpr
  calc
    coarseQuadraticAtUnitExtension K c U S Q ν -
        coarseQuadraticAtUnitExtension K c U S Q 1 ≤
      (ν - 1) * ‖unitPotential K c U S Q 1‖ ^ 2 +
        (ν⁻¹ - 1) * ‖unitResidual K c U S Q 1‖ ^ 2 := hdiff
    _ = (‖unitPotential K c U S Q 1‖ ^ 2 +
        ((ν⁻¹ - 1) / (ν - 1)) * ‖unitResidual K c U S Q 1‖ ^ 2) * (ν - 1) := by
          field_simp [hν.ne', sub_ne_zero.mpr hne] 

private lemma slope_le_lower_slope_of_lt (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) {ν : ℝ} (hν : 0 < ν)
    (hleft : ν < 1) :
    slope (coarseQuadraticAtUnitExtension K c U S Q) 1 ν ≤
      ‖unitPotential K c U S Q ν‖ ^ 2 +
        ((ν⁻¹ - 1) / (ν - 1)) * ‖unitResidual K c U S Q ν‖ ^ 2 := by
  have hdiff := unit_competitor_sub_le_coarseQuadratic_sub K c U S Q hν
  have hne : ν ≠ 1 := ne_of_lt hleft
  rw [slope_def_field]
  apply (div_le_iff_of_neg (sub_neg.mpr hleft)).mpr
  calc
    (‖unitPotential K c U S Q ν‖ ^ 2 +
        ((ν⁻¹ - 1) / (ν - 1)) * ‖unitResidual K c U S Q ν‖ ^ 2) * (ν - 1) =
        (ν - 1) * ‖unitPotential K c U S Q ν‖ ^ 2 +
          (ν⁻¹ - 1) * ‖unitResidual K c U S Q ν‖ ^ 2 := by
            field_simp [hν.ne', sub_ne_zero.mpr hne] 
    _ ≤ _ := hdiff

/-- The native coarse quadratic has a two-sided unit-mass derivative.  The
subtrahend is the raw residual `J - K F` at the unit-mass primal minimizer. -/
theorem hasDerivAt_coarseQuadraticAtUnitExtension (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) :
    HasDerivAt (coarseQuadraticAtUnitExtension K c U S Q)
      (‖WithLp.fst (primalMinimizer 1 one_pos K c U S Q)‖ ^ 2 -
        ‖WithLp.snd (primalMinimizer 1 one_pos K c U S Q) -
          K (WithLp.fst (primalMinimizer 1 one_pos K c U S Q))‖ ^ 2) 1 := by
  rw [← unitPrimalMinimizer_one K c U S Q]
  change HasDerivAt (coarseQuadraticAtUnitExtension K c U S Q)
    (‖unitPotential K c U S Q 1‖ ^ 2 - ‖unitResidual K c U S Q 1‖ ^ 2) 1
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  have hleft : 𝓝[<] (1 : ℝ) ≤ 𝓝[≠] 1 :=
    nhdsWithin_mono _ (fun _ h => ne_of_lt h)
  have hright : 𝓝[>] (1 : ℝ) ≤ 𝓝[≠] 1 :=
    nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_unit_upper_slope K c U S Q hleft)
      (tendsto_unit_lower_slope K c U S Q hleft)
    · filter_upwards [self_mem_nhdsWithin,
        eventually_unit_slit.filter_mono nhdsWithin_le_nhds] with ν hlt hν
      exact upper_slope_le_slope_of_lt K c U S Q hν.1 hlt
    · filter_upwards [self_mem_nhdsWithin,
        eventually_unit_slit.filter_mono nhdsWithin_le_nhds] with ν hlt hν
      exact slope_le_lower_slope_of_lt K c U S Q hν.1 hlt
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_unit_lower_slope K c U S Q hright)
      (tendsto_unit_upper_slope K c U S Q hright)
    · filter_upwards [self_mem_nhdsWithin,
        eventually_unit_slit.filter_mono nhdsWithin_le_nhds] with ν hgt hν
      exact lower_slope_le_slope_of_gt K c U S Q hν.1 hgt
    · filter_upwards [self_mem_nhdsWithin,
        eventually_unit_slit.filter_mono nhdsWithin_le_nhds] with ν hgt hν
      exact slope_le_upper_slope_of_gt K c U S Q hν.1 hgt

open SquareIce.CellGrid

/-- Literal rectangular-stream specialization of the unit-mass derivative. -/
theorem hasDerivAt_grid_coarseQuadraticAtUnitExtension
    (R : Rect) (h : R.Face → ℝ) (Q : PairSpace (EuclideanSpace ℝ (Fin 2))) :
    HasDerivAt (coarseQuadraticAtUnitExtension (Rect.streamOperator R h)
      (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q)
      (‖WithLp.fst (primalMinimizer 1 one_pos (Rect.streamOperator R h)
        (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q)‖ ^ 2 -
      ‖WithLp.snd (primalMinimizer 1 one_pos (Rect.streamOperator R h)
        (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q) -
        (Rect.streamOperator R h) (WithLp.fst (primalMinimizer 1 one_pos
          (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
          (Rect.potZero R) (Rect.solZero R) Q))‖ ^ 2) 1 := by
  exact hasDerivAt_coarseQuadraticAtUnitExtension (Rect.streamOperator R h)
    (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q

end
end SquareIce.FiniteCell.MassDerivative
