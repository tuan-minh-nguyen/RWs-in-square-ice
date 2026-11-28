import SquareIce.Analysis.NonperiodicResponseLogWindow
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Nonconstant evaluated client of the nonperiodic walk energy

The checkerboard character on the constant observable is a unit, nonzero
odd-phase vector.  It is an eigenvector of the actual phase Dirichlet operator
with eigenvalue eight.  Its Green-resolvent energy is exactly `(μ+8)⁻¹`.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter
open Classical

namespace SquareIce.Analysis.NonperiodicWalkEnergy.Client

open SquareIce SquareIce.InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect
open SquareIce.Analysis.NonperiodicWalkEnergy

noncomputable section

/-- The nonconstant checkerboard observable on the actual augmented carrier. -/
noncomputable def checkerboard (D : StationaryModel) : phaseH D := oddLift D D.one

/-- The checkerboard has exact unit norm. -/
@[simp] theorem norm_checkerboard (D : StationaryModel) : ‖checkerboard D‖ = 1 := by
  change ‖oddLiftL D D.one‖ = 1
  rw [norm_oddLift, StationaryModel.one,
    Lp.norm_const 2 D.π (1 : ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
  simp [MeasureTheory.measureReal_def]

/-- In particular the evaluated client is nonzero. -/
theorem checkerboard_ne_zero (D : StationaryModel) : checkerboard D ≠ 0 := by
  intro h
  have hn := norm_checkerboard D
  rw [h, norm_zero] at hn
  norm_num at hn

/-- Translation acts by the checkerboard character; no independent arrow
choice or spatial independence is used. -/
theorem phaseTranslate_checkerboard (D : StationaryModel) (z : Lattice) :
    phaseTranslate D z (checkerboard D) =
      phaseSign (phaseIncrement z) • checkerboard D := by
  rw [checkerboard, phaseTranslate_oddLift, D.translateL_one]

/-- The actual phase Dirichlet eigenvalue is eight. -/
theorem phaseDirichlet_checkerboard (D : StationaryModel) :
    phaseDirichlet D 2 (checkerboard D) = (8 : ℂ) • checkerboard D := by
  change (4 : ℂ) • checkerboard D - phaseTranslate D (step 0) (checkerboard D) -
    phaseTranslate D (-step 0) (checkerboard D) -
    phaseTranslate D (step 1) (checkerboard D) -
    phaseTranslate D (-step 1) (checkerboard D) = _
  simp only [phaseTranslate_checkerboard]
  norm_num [PhaseAugmented.phaseSign, phaseIncrement, step]
  module

/-- Exact Green resolvent of the checkerboard eigenvector. -/
theorem walkResolvent_checkerboard (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    walkResolvent D 2 μ (checkerboard D) =
      (((μ + 8 : ℝ)⁻¹ : ℝ) : ℂ) • checkerboard D := by
  let c : ℂ := (((μ + 8 : ℝ)⁻¹ : ℝ) : ℂ)
  have hleft := walkResolvent_phaseMassiveOperator_apply D 2 hμ (c • checkerboard D)
  have hc : ((μ + 8 : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have heq : phaseMassiveOperator D 2 μ (c • checkerboard D) = checkerboard D := by
    calc
      phaseMassiveOperator D 2 μ (c • checkerboard D) =
          (((μ + 8 : ℝ) : ℂ) * c) • checkerboard D := by
        simp only [phaseMassiveOperator, add_apply, smul_apply,
          ContinuousLinearMap.id_apply, map_smul, phaseDirichlet_checkerboard]
        dsimp [c]
        push_cast
        module
      _ = checkerboard D := by
        have hcval : c = ((μ + 8 : ℝ) : ℂ)⁻¹ := by
          dsimp [c]
          rw [Complex.ofReal_inv]
        have hone : ((μ + 8 : ℝ) : ℂ) * c = 1 := by
          rw [hcval]
          exact mul_inv_cancel₀ hc
        rw [hone, one_smul]
  rw [heq] at hleft
  exact hleft

/-- Exact nonconstant energy `(μ+8)⁻¹` for every positive mass. -/
theorem walkDualEnergy_checkerboard (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    walkDualEnergy D μ (checkerboard D) = (μ + 8)⁻¹ := by
  rw [walkDualEnergy, walkResolvent_checkerboard D hμ, inner_smul_right]
  have hi : ⟪checkerboard D, checkerboard D⟫_ℂ = 1 := by
    apply Complex.ext
    · change re ⟪checkerboard D, checkerboard D⟫_ℂ = 1
      rw [inner_self_eq_norm_sq, norm_checkerboard]
      norm_num
    · change im ⟪checkerboard D, checkerboard D⟫_ℂ = 0
      exact inner_self_im (𝕜 := ℂ) (checkerboard D)
  rw [hi]
  simp only [mul_one, RCLike.re_to_complex, Complex.ofReal_re]

/-- Numerically evaluated mass-one client: the exact value is `1/9`. -/
theorem walkDualEnergy_checkerboard_mass_one (D : StationaryModel) :
    walkDualEnergy D 1 (checkerboard D) = 1 / 9 := by
  rw [walkDualEnergy_checkerboard D (by norm_num)]
  norm_num

end

end SquareIce.Analysis.NonperiodicWalkEnergy.Client
