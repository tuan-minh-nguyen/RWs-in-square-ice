import SquareIce.Analysis.PlanarCurrentClock
import SquareIce.Probability.BoundedFreedmanExponential
import SquareIce.Probability.ExponentialMean

/-! # Exponential estimate over one holding interval -/

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- The signed jump and the next holding time are conditionally independent.
We integrate in the holding time exactly, including negative compensators. -/
theorem current_exponential_step (U : Rect) (V : Axis → Environment × GridOffset U → ℝ)
    (θ : ℝ) (b : Environment × GridOffset U) (hV : ∀ i a, |θ * V i a| ≤ 1)
    (ν : Measure Choice) [IsProbabilityMeasure ν]
    (h₁ : (∫ c, qfbSignedJump V b c ∂ν) = qfbForwardCompensator U V b / 2)
    (h₂ : (∫ c, qfbSignedJump V b c ^ 2 ∂ν) = qfbForwardBracketDensity U V b / 2) :
    (∫⁻ y : ℝ × Choice, ENNReal.ofReal (Real.exp (θ * qfbSignedJump V b y.2 -
      y.1 * (θ * qfbForwardCompensator U V b + θ ^ 2 * qfbForwardBracketDensity U V b)))
      ∂(expMeasure 2).prod ν) ≤ 1 := by
  let J := qfbSignedJump V b
  let A := θ * qfbForwardCompensator U V b + θ ^ 2 * qfbForwardBracketDensity U V b
  let f (c : Choice) := Real.exp (θ * J c)
  have hj (c : Choice) : |θ * J c| ≤ 1 := by
    rcases c with ⟨i, e⟩
    cases e
    · unfold J
      rw [qfbSignedJump, mul_neg, abs_neg]
      exact hV i _
    · exact hV i _
  have hf : Integrable f ν := Integrable.of_finite
  have hE : (∫ c, f c ∂ν) ≤ (2 + A) / 2 := by
    calc
      _ ≤ ∫ c, 1 + θ * J c + θ ^ 2 * J c ^ 2 ∂ν := by
        apply integral_mono hf Integrable.of_finite
        intro c
        have he := Probability.BoundedFreedman.exp_le_one_add_add_sq_div
          (1 / 2) (θ * J c) (by norm_num) (by linarith only [hj c])
        norm_num [mul_pow] at he
        exact he
      _ = _ := by
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
          integral_const_mul]
        unfold J A
        rw [h₁, h₂]
        simp only [integral_const, probReal_univ, one_smul]
        ring
  have hA : 0 < 2 + A := by
    have hlo : Real.exp (-1) ≤ ∫ c, f c ∂ν := by
      simpa using (integral_mono (integrable_const (Real.exp (-1))) hf
        (fun c => Real.exp_le_exp.mpr (abs_le.mp (hj c)).1))
    linarith only [Real.exp_pos (-1), hlo, hE]
  obtain ⟨hg, he⟩ := Probability.expMeasure_laplace (by norm_num : (0 : ℝ) < 2) hA
  have heq (y : ℝ × Choice) : Real.exp (θ * J y.2 - y.1 * A) =
      Real.exp (-(A * y.1)) * f y.2 := by
    unfold f
    rw [← Real.exp_add]
    congr 1
    ring
  change (∫⁻ y : ℝ × Choice, ENNReal.ofReal (Real.exp (θ * J y.2 - y.1 * A))
    ∂(expMeasure 2).prod ν) ≤ 1
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal (hg.mul_prod hf)
    (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
    integral_prod_mul (fun r : ℝ => Real.exp (-(A * r))) f, he]
  calc
    _ ≤ ENNReal.ofReal (2 / (2 + A) * ((2 + A) / 2)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hE (by positivity))
    _ = 1 := by rw [show 2 / (2 + A) * ((2 + A) / 2) = 1 by field_simp, ENNReal.ofReal_one]

/-- Before the first jump we evaluate the current at the starting
vertex. We integrate over the independent first gap and outgoing choice. -/
theorem currentScore_one_le (U : Rect) (V : Axis → Environment × GridOffset U → ℝ) (θ : ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (hV : ∀ i b, |θ * V i b| ≤ 1) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (currentScore U V θ a start z 1))
      ∂independentQuenchedLaw a.1 start) ≤ 1 := by
  let b := jointTranslate U start a
  let ν := (choicePMF a.1 start).toMeasure
  have he (f : Choice → ℝ) : (∫ c, f c ∂ν) =
      ∑ c : Choice, (currentRate b.1 0 c / 2) * f c := by
    rw [show ν = (choicePMF a.1 start).toMeasure from rfl, PMF.integral_eq_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [choicePMF_apply, ENNReal.toReal_ofReal
      (div_nonneg (currentRate_nonneg a.1 start c) (by norm_num)), smul_eq_mul,
      currentRate_translate a.1 start]
    rfl
  let Y (z : QuenchedSpace) := (z.1 0, z.2 0)
  have hY : Measurable Y :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk
      ((measurable_pi_apply 0).comp measurable_snd)
  have hmap : (independentQuenchedLaw a.1 start).map Y = (expMeasure 2).prod ν := by
    change (rateTwoGapLaw.prod (skeletonLaw a.1 start)).map
      (Prod.map (fun T : ℕ → ℝ => T 0) (fun C : ℕ → Choice => C 0)) = _
    rw [← Measure.map_prod_map rateTwoGapLaw (skeletonLaw a.1 start)
      (measurable_pi_apply 0) (measurable_pi_apply 0), (hasLaw_rateTwoGap 0).map_eq,
      skeletonLaw_map_zero]
  let A := θ * qfbForwardCompensator U V b + θ ^ 2 * qfbForwardBracketDensity U V b
  let F (y : ℝ × Choice) := ENNReal.ofReal (Real.exp (θ * qfbSignedJump V b y.2 - y.1 * A))
  have hF : Measurable F :=
    ((((measurable_of_finite (qfbSignedJump V b)).comp measurable_snd).const_mul θ).sub
      (measurable_fst.mul_const A)).exp.ennreal_ofReal
  simp only [currentScore, Finset.sum_range_one, tiledSkeletonState, walkState_zero]
  change (∫⁻ z, F (Y z) ∂independentQuenchedLaw a.1 start) ≤ 1
  rw [← lintegral_map hF hY, hmap]
  exact current_exponential_step U V θ b hV ν
    ((he _).trans (qfbSignedJump_weightedMean V b))
    ((he _).trans (qfbSignedJump_weightedSecondMoment V b))

end
end SquareIce.FiniteCell.ShortInterval
