/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2ActualCurrentMoments
import Mathlib.MeasureTheory.Integral.MeanInequalities

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Linear-horizon second moments of the actual residual current

The accepted forward/backward path estimate has eighth power and `T^4`
normalization.  The power-mean inequality gives a whole-horizon second-moment
estimate with the corresponding fourth root.  Thus the time factor is linear,
but the stationary budget remains the fourth root of the literal incident
`currentBudget` eighth moment.  This is not the sharper `qcur` estimate with
`T * E |V|^2` on the right.

The proof uses the original annealed clock/choice path, including all completed
and unfinished drift terms in `qfbCurrentOccupation`.  It does not replace the
current by a bounded one and does not use the massive/half-Dirichlet `qlow8`
occupation estimate.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.Analysis.O2ActualLinearResidual

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments

noncomputable section

private lemma measurable_divergence {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) : Measurable (qfbCurrentDivergence U V) := by
  unfold qfbCurrentDivergence qfbCurrentTranslate
  apply Finset.measurable_sum
  intro i _hi
  exact ((hV i).comp (measurable_qfbJointTranslate U (-step i))).sub (hV i)

/-- Continuity in time reduces the path supremum of any fixed power to a
countable dense supremum on the actual clock/choice path. -/
private lemma measurable_iSup_divergence_pow {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) {T : ℝ} (n : ℕ) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
        (qfbCurrentOccupation U (qfbCurrentDivergence U V)
          q.1 start t.val q.2 ^ n)) := by
  let θ := Set.Icc (0 : ℝ) T
  let G : ((Environment × GridOffset U) × QuenchedSpace) → θ → ℝ≥0∞ := fun q t =>
    ENNReal.ofReal (qfbCurrentOccupation U (qfbCurrentDivergence U V)
      q.1 start t.val q.2 ^ n)
  obtain ⟨S, hS_count, hS_dense⟩ := TopologicalSpace.exists_countable_dense θ
  have hcontinuous (q : (Environment × GridOffset U) × QuenchedSpace) :
      Continuous (G q) := by
    let path : ℝ → Environment × GridOffset U := fun u =>
      tiledClockSkeletonState U q.1 start ((realizedJumpClock q.2.1).count u, q.2.2)
    have hI : IntegrableOn (fun u => qfbCurrentDivergence U V (path u))
        (Set.Icc 0 T) := by
      apply (integrableOn_Icc_iff_integrableOn_Ioc).2
      exact integrableOn_qfbCurrentOccupand U (qfbCurrentDivergence U V) q.1 start q.2
    have hc : ContinuousOn (fun t => qfbCurrentOccupation U
        (qfbCurrentDivergence U V) q.1 start t q.2) (Set.Icc 0 T) :=
      intervalIntegral.continuousOn_primitive hI
    exact ENNReal.continuous_ofReal.comp
      ((continuousOn_iff_continuous_domRestrict.mp hc).pow n)
  have hsup (q : (Environment × GridOffset U) × QuenchedSpace) :
      (⨆ t : θ, G q t) = ⨆ s : S, G q s :=
    (hS_dense.ciSup' (hcontinuous q)).symm
  change Measurable (fun q => ⨆ t : θ, G q t)
  simp_rw [hsup]
  let _ : Countable S := hS_count.to_subtype
  apply Measurable.iSup
  intro s
  exact ENNReal.measurable_ofReal.comp
    ((measurable_qfbCurrentOccupation (qfbCurrentDivergence U V)
      (measurable_divergence V hV) start s.val.property.1).pow_const n)

private lemma ofReal_sq_eq_eighth_root (x : ℝ) :
    ENNReal.ofReal (x ^ 2) = (ENNReal.ofReal (x ^ 8)) ^ (1 / 4 : ℝ) := by
  rw [show x ^ 8 = (x ^ 2) ^ 4 by ring, ENNReal.ofReal_pow (sq_nonneg x),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **Maximal second moment from the actual residual-current eighth moment.**
The fourth root of `C*T^4*E[currentBudget^8]` is the exact remaining budget.
In particular the time scaling is linear, but this theorem does not identify
that budget with the smaller second-moment budget required by `qcur`. -/
theorem exists_divergence_occupation_second_moment_le_eighth_budget
    (D : StationaryModel) (U : Rect)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (V : Axis → (Environment × GridOffset U) → ℝ)
      (_hV : ∀ i, Measurable (V i))
      (_hI : Integrable (fun a => currentBudget V a ^ 8) (jointLaw D U))
      (start : Lattice) (T : ℝ), 1 ≤ T →
      (∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
        ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
          ((qfbCurrentOccupation U (qfbCurrentDivergence U V)
            q.1 start t.val q.2) ^ 2) ∂tiledAugmentedQuenchedLaw D U start) ≤
      (ENNReal.ofReal (C * T ^ 4 *
        (∫ a, currentBudget V a ^ 8 ∂jointLaw D U))) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_divergence_occupation_eighth_moment_le D U hrev
  refine ⟨C, hC, ?_⟩
  intro V hV hI start T hT
  let μ := tiledAugmentedQuenchedLaw D U start
  let H : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
      ((qfbCurrentOccupation U (qfbCurrentDivergence U V)
        q.1 start t.val q.2) ^ 8)
  have hHm : Measurable H := measurable_iSup_divergence_pow V hV start 8
  have hH : (∫⁻ q, H q ∂μ) ≤ ENNReal.ofReal (C * T ^ 4 *
      (∫ a, currentBudget V a ^ 8 ∂jointLaw D U)) := h V hV hI start T hT
  calc
    _ ≤ ∫⁻ q, H q ^ (1 / 4 : ℝ) ∂μ := by
      apply lintegral_mono
      intro q
      apply iSup_le
      intro t
      rw [ofReal_sq_eq_eighth_root]
      exact ENNReal.rpow_le_rpow
        (le_iSup (fun s : Set.Icc (0 : ℝ) T => ENNReal.ofReal
          ((qfbCurrentOccupation U (qfbCurrentDivergence U V)
            q.1 start s.val q.2) ^ 8)) t) (by norm_num)
    _ = ∫⁻ q, H q ^ (1 / 4 : ℝ) * (1 : ℝ≥0∞) ^ (3 / 4 : ℝ) ∂μ := by simp
    _ ≤ (∫⁻ q, H q ∂μ) ^ (1 / 4 : ℝ) *
        (∫⁻ _q : (Environment × GridOffset U) × QuenchedSpace,
          (1 : ℝ≥0∞) ∂μ) ^ (3 / 4 : ℝ) := by
      exact ENNReal.lintegral_mul_norm_pow_le hHm.aemeasurable
        aemeasurable_const (by norm_num) (by norm_num) (by norm_num)
    _ = (∫⁻ q, H q ∂μ) ^ (1 / 4 : ℝ) := by simp [μ]
    _ ≤ (ENNReal.ofReal (C * T ^ 4 *
        (∫ a, currentBudget V a ^ 8 ∂jointLaw D U))) ^ (1 / 4 : ℝ) :=
      ENNReal.rpow_le_rpow hH (by norm_num)

private lemma ofReal_budget_quarter (C T b : ℝ)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hb : 0 ≤ b) :
    (ENNReal.ofReal (C * T ^ 4 * b)) ^ (1 / 4 : ℝ) =
      ENNReal.ofReal (C ^ (1 / 4 : ℝ) * T * b ^ (1 / 4 : ℝ)) := by
  have hT4 : 0 ≤ T ^ 4 := pow_nonneg hT 4
  have hX : 0 ≤ C * T ^ 4 * b := mul_nonneg (mul_nonneg hC hT4) hb
  rw [ENNReal.ofReal_rpow_of_nonneg hX (by norm_num)]
  congr 1
  rw [Real.mul_rpow (mul_nonneg hC hT4) hb, Real.mul_rpow hC hT4,
    ← Real.rpow_natCast, ← Real.rpow_mul hT]
  norm_num

/-- Literal tiled-current client in explicitly linear-time form.  The left
side is the original `tiledQuenchedDivergenceCurrentIntegral`; the right side
retains its exact incident eighth-moment budget. -/
theorem exists_tiledDivergenceCurrent_second_moment_le_eighth_budget
    (D : StationaryModel) (U : Rect)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (G : FiniteRangeFaceField) (ν : ℝ) (hν : 0 < ν)
      (P : Datum2) (start : Lattice) (T : ℝ), 1 ≤ T →
      (∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
        ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
          ((tiledQuenchedDivergenceCurrentIntegral G U ν hν P
            q.1 start t.val q.2) ^ 2) ∂tiledAugmentedQuenchedLaw D U start) ≤
      ENNReal.ofReal (C ^ (1 / 4 : ℝ) * T *
        (∫ a, currentBudget (tiledArrowWeightedOriginCurrent G U ν hν P) a ^ 8
          ∂jointLaw D U) ^ (1 / 4 : ℝ)) := by
  obtain ⟨C, hC, h⟩ :=
    exists_divergence_occupation_second_moment_le_eighth_budget D U hrev
  refine ⟨C, hC, ?_⟩
  intro G ν hν P start T hT
  let V := tiledArrowWeightedOriginCurrent G U ν hν P
  have hVm : ∀ i, Measurable (V i) := measurable_tiledArrowWeightedOriginCurrent G U ν hν P
  obtain ⟨B, hB⟩ := exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P
  have hI : Integrable (fun a => currentBudget V a ^ 8) (jointLaw D U) := by
    apply Integrable.of_bound
      ((measurable_currentBudget V hVm).pow_const 8).aestronglyMeasurable ((4 * B) ^ 8)
    filter_upwards [] with a
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (currentBudget_nonneg V a) (currentBudget_le_four V hB a) 8
  have hbase := h V hVm hI start T hT
  have hb : 0 ≤ ∫ a, currentBudget V a ^ 8 ∂jointLaw D U :=
    integral_nonneg (fun a => by positivity)
  apply le_trans _ (hbase.trans_eq
    (ofReal_budget_quarter C T _ hC (by linarith) hb))
  apply lintegral_mono
  intro q
  apply iSup_le
  intro t
  rw [← qfb_residuals_add_tiledQuenchedDivergenceCurrent G U ν hν P
    q.1 start t.val q.2, qfb_residuals_add]
  exact le_iSup (fun s : Set.Icc (0 : ℝ) T => ENNReal.ofReal
    ((qfbCurrentOccupation U (qfbCurrentDivergence U V)
      q.1 start s.val q.2) ^ 2)) t

end

end SquareIce.Analysis.O2ActualLinearResidual
