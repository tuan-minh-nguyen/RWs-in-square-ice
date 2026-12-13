import Mathlib.Analysis.Complex.ExponentialBounds
import SquareIce.Analysis.Drift.CurrentMaximal
import SquareIce.Analysis.Drift.CurrentReversal

/-! # Exponential inequality for the integrated divergence

We compare the two signs of the compensated current with its exponential
process at the arrival times. We then apply the same estimate after reversing
the arrows, using a single bound for both terminal brackets.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000

open Filter MeasureTheory Set
open SquareIce.CellGrid
open SquareIce.InfiniteVolume StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- We bound the two signs on the same event for the terminal bracket.
We allow a loss of one unit in the exponent at the next jump. -/
theorem forward_current_exponential_le (U : Rect) (V : Axis → Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {θ T x v : ℝ} (hθ : 0 < θ)
    (hV : ∀ i b, |θ * V i b| ≤ 1) :
    (independentQuenchedLaw a.1 start).real {z | (∃ t ∈ Icc 0 T,
      x < |qfbForwardResidual U V a start t z|) ∧
      qfbCurrentOccupation U (qfbForwardBracketDensity U V) a start T z ≤ v} ≤
      2 * Real.exp (1 - θ * x + θ ^ 2 * v) := by
  let μ := independentQuenchedLaw a.1 start
  let h := θ * x - θ ^ 2 * v
  let A (s : ℝ) := {z : QuenchedSpace | ∃ n, h - 1 < currentScore U V s a start z n}
  have hV' (i b) : |(-θ) * V i b| ≤ 1 := by
    rw [neg_mul, abs_neg]
    exact hV i b
  have hp (s : ℝ) (hs : ∀ i b, |s * V i b| ≤ 1) :
      μ.real (A s) ≤ Real.exp (1 - θ * x + θ ^ 2 * v) := by
    rw [show 1 - θ * x + θ ^ 2 * v = -(h - 1) by unfold h; ring]
    exact currentScore_crossing_le U V s a start hs (h - 1)
  rw [two_mul]
  refine le_trans ?_ ((measureReal_union_le (μ := μ) (A θ) (A (-θ))).trans
    (add_le_add (hp θ hV) (hp (-θ) hV')))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [PhysicalOccupationBracket.ae_goodRateTwoGaps_independentQuenchedLaw
    a.1 start] with z hg
  rintro ⟨⟨t, ht, hx⟩, hv⟩
  have hb := mul_le_mul_of_nonneg_left hv (sq_nonneg θ)
  rcases le_total 0 (qfbForwardResidual U V a start t z) with he | he
  · rw [abs_of_nonneg he] at hx
    exact Or.inl (exists_currentScore_of_forward_excess U V θ a start z hg hV ht.1 ht.2
      (h := h) ((sub_lt_sub_right (mul_lt_mul_of_pos_left hx hθ) _).trans_le
        (sub_le_sub_left hb _)))
  · rw [abs_of_nonpos he] at hx
    right
    apply exists_currentScore_of_forward_excess U V (-θ) a start z hg hV' ht.1 ht.2
    rw [neg_sq, neg_mul, ← mul_neg]
    exact (sub_lt_sub_right (mul_lt_mul_of_pos_left hx hθ) _).trans_le
        (sub_le_sub_left hb _)

variable (D : StationaryModel) (U : Rect) (V : Axis → Environment × GridOffset U → ℝ)
    (hm : ∀ i, Measurable (V i)) (start : Lattice) {T : ℝ} (hT : 0 ≤ T)
    {b : ℝ}

include hm hT

/-- The forward and reverse currents have the same uniform jump bound. -/
theorem divergence_bracket_exponential_le (hV : ∀ i a, |V i a| ≤ b) {θ x v : ℝ}
    (hx : 0 < x)
    (hθ : 0 < θ) (hbθ : θ * b ≤ 1) :
    (tiledAugmentedQuenchedLaw D U start).real {q | (∃ t ∈ Icc 0 T,
      x < |qfbCurrentOccupation U (qfbCurrentDivergence U V) q.1 start t q.2|) ∧
      qfbCurrentOccupation U (qfbCurrentEnergy U V) q.1 start T q.2 ≤ v} ≤
      4 * Real.exp (1 - θ * (x / 64) + θ ^ 2 * v) := by
  have h (i a) : |θ * V i a| ≤ 1 := by
    rw [abs_mul, abs_of_pos hθ]
    exact (mul_le_mul_of_nonneg_left (hV i a) hθ.le).trans hbθ
  refine (divergence_bracket_crossing_le D U V hm start hT hx
    (p := 2 * Real.exp (1 - θ * (x / 64) + θ ^ 2 * v))
    (fun a => forward_current_exponential_le U V a start hθ h)
    (fun a => forward_current_exponential_le U (qfbReverseCurrent V) a 0 hθ
      (fun i b => h i (qfbJointReverse b)))).trans_eq ?_
  ring

/-- Inequality (qfreed) for the original walk. We take
$θ=x/(128(v+bx))$ and absorb the loss at the next arrival in the constant. -/
theorem planar_qfreed (hb : 0 ≤ b) (hV : ∀ i a, |V i a| ≤ b)
    {x v : ℝ} (hx : 0 < x) (hv : 0 < v) :
    (tiledAugmentedQuenchedLaw D U start).real {q | (∃ t ∈ Icc 0 T,
      x < |qfbCurrentOccupation U (qfbCurrentDivergence U V) q.1 start t q.2|) ∧
      qfbCurrentOccupation U (qfbCurrentEnergy U V) q.1 start T q.2 ≤ v} ≤
      16384 * Real.exp (-(x ^ 2 / (16384 * (v + b * x)))) := by
  let d := v + b * x
  let θ := x / (128 * d)
  have hd : 0 < d := by unfold d; positivity
  have hθ : 0 < θ := by unfold θ; positivity
  have hbθ : θ * b ≤ 1 := by
    rw [show θ = x / (128 * d) from rfl, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    unfold d
    nlinarith only [hv, mul_nonneg hb hx.le]
  have he : 1 - θ * (x / 64) + θ ^ 2 * v ≤ 1 + -(x ^ 2 / (16384 * d)) := by
    refine (add_le_add_right (mul_le_mul_of_nonneg_left
      (show v ≤ d from le_add_of_nonneg_right (mul_nonneg hb hx.le)) (sq_nonneg θ)) _).trans_eq ?_
    unfold θ
    field_simp
    ring
  refine (divergence_bracket_exponential_le D U V hm start hT hV hx hθ hbθ).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_three]) (Real.exp_pos _).le

end
end SquareIce.FiniteCell.ShortInterval
