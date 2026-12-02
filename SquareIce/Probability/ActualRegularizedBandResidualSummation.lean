import SquareIce.Probability.ActualBandResidualCurrent
import SquareIce.Analysis.O2DyadicSummation

/-!
# Regularized summation of actual band residual currents

The current representation in `ActualBandResidualCurrent` is applied to a
sequence of genuine bounded stream bands. A dyadic `L4` majorant on their
three literal increments gives absolute `L2` summation of both represented
current components and of the separately retained scalar forcing. The summed
stream operator is the forward divergence of the two summed currents.

The dyadic majorant is an explicit analytic input. This file does not assert
it for the native component bands and does not identify those bands with a
fully covariant finite-range cutoff. In particular, formal convergence of the
phase low-frequency forcing is not used as evidence for this raw `L2` limit.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce
open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.Analysis.O2DyadicSummation

noncomputable section

local instance regularizedCurrentFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) :=
  ⟨by norm_num⟩

/-- Probability normalization compares the raw `L2` and `L4` norms of every
literal band increment. -/
theorem norm_increment_toLp_two_le_four (D : StationaryModel)
    (β : StreamBoundedFace D) (z : Lattice) :
    ‖(β.increment z).toLp 2‖ ≤ ‖(β.increment z).toLp 4‖ := by
  rw [StreamBoundedFace.toLp, StreamBoundedFace.toLp,
    Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono ((β.increment z).memLp 4).2.ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      (β.increment z).measurable_complex.aestronglyMeasurable)

/-- The two-axis scalar forcing of an actual stream band has the literal
three-increment `bandAxisL2` bound. -/
theorem norm_streamForcing_le_bandAxisL2 (D : StationaryModel)
    (β : StreamBoundedFace D) (xi : Axis → ℝ) :
    ‖streamForcing D β xi‖ ≤ bandAxisL2 D β xi := by
  rw [streamForcing_eq_increments]
  calc
    _ ≤ ‖(((xi 0 + xi 1 : ℝ) : ℂ) •
          ((β.increment (-step 1)).toLp 2 - (β.increment (-step 0)).toLp 2))‖ +
        ‖(((xi 0 - xi 1 : ℝ) : ℂ) •
          (β.increment (-(step 0 + step 1))).toLp 2)‖ := norm_add_le _ _
    _ = |xi 0 + xi 1| *
          ‖(β.increment (-step 1)).toLp 2 - (β.increment (-step 0)).toLp 2‖ +
        |xi 0 - xi 1| * ‖(β.increment (-(step 0 + step 1))).toLp 2‖ := by
      rw [norm_smul, norm_smul]
      simp only [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |xi 0 + xi 1| *
          (‖(β.increment (-step 1)).toLp 2‖ +
            ‖(β.increment (-step 0)).toLp 2‖) +
        |xi 0 - xi 1| * ‖(β.increment (-(step 0 + step 1))).toLp 2‖ := by
      gcongr
      exact norm_sub_le _ _
    _ = bandAxisL2 D β xi := rfl

/-- The axis-weighted raw `L2` forcing budget is controlled by the same raw
`L4` band budget that controls the current representation. -/
theorem bandAxisL2_le_axisWeight_mul_bandFaceL4 (D : StationaryModel)
    (β : StreamBoundedFace D) (xi : Axis → ℝ) :
    bandAxisL2 D β xi ≤
      (|xi 0 + xi 1| + |xi 0 - xi 1|) * bandFaceL4 D β := by
  have hy := norm_increment_toLp_two_le_four D β (-step 1)
  have hx := norm_increment_toLp_two_le_four D β (-step 0)
  have hd := norm_increment_toLp_two_le_four D β (-(step 0 + step 1))
  let a := |xi 0 + xi 1|
  let b := |xi 0 - xi 1|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hcrossY : 0 ≤ a * ‖(β.increment (-(step 0 + step 1))).toLp 4‖ :=
    mul_nonneg ha (norm_nonneg _)
  have hcrossX : 0 ≤ b *
      (‖(β.increment (-step 1)).toLp 4‖ +
        ‖(β.increment (-step 0)).toLp 4‖) :=
    mul_nonneg hb (add_nonneg (norm_nonneg _) (norm_nonneg _))
  unfold bandAxisL2 bandFaceL4
  change a * _ + b * _ ≤ (a + b) * _
  calc
    _ ≤ a * (‖(β.increment (-step 1)).toLp 4‖ +
          ‖(β.increment (-step 0)).toLp 4‖) +
        b * ‖(β.increment (-(step 0 + step 1))).toLp 4‖ := by gcongr
    _ ≤ _ := by nlinarith

/-- The scalar source is retained explicitly, with the same regularized band
majorant as the represented current. -/
theorem norm_streamForcing_le_axisWeight_mul_bandFaceL4 (D : StationaryModel)
    (β : StreamBoundedFace D) (xi : Axis → ℝ) :
    ‖streamForcing D β xi‖ ≤
      (|xi 0 + xi 1| + |xi 0 - xi 1|) * bandFaceL4 D β :=
  (norm_streamForcing_le_bandAxisL2 D β xi).trans
    (bandAxisL2_le_axisWeight_mul_bandFaceL4 D β xi)

/-! ### Absolute summation of the actual regularized slice -/

/-- A dyadic majorant on the three literal `L4` band increments sums the raw
band-current slice in `L2`. The scalar forcing is summed separately and is
not absorbed into the current. The two selected current components converge
absolutely, and the sum of the actual stream operators is exactly their
forward divergence.

`hβ` is the sole regularization input. It is deliberately left as an
assumption on the actual band sequence; no native component/covariant-cutoff
identification or `qtail` conclusion is claimed. -/
theorem actualBandResidualCurrent_regularized_summableSlice
    (D : StationaryModel) (β : ℕ → StreamBoundedFace D)
    (xi : Axis → ℝ) (u : Lp ℂ 4 D.π) (a N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hβ : ∀ k : ℕ, bandFaceL4 D (β (N + k)) ≤
      C * dyadicRate a (N + k)) :
    let A := |xi 0 + xi 1| + |xi 0 - xi 1|
    let K := 4 * Real.sqrt 2 * C * ‖u‖
    ∃ c0 c1 : ℕ → D.H,
      (∀ k : ℕ, streamOperator D (β (N + k)) (fourToTwo D u) =
        forwardDivergence D (c0 k) (c1 k)) ∧
      Summable (fun k : ℕ => streamForcing D (β (N + k)) xi) ∧
      ‖∑' k : ℕ, streamForcing D (β (N + k)) xi‖ ≤
        (A * C) * dyadicRate a N * dyadicRateSum a ∧
      Summable c0 ∧ Summable c1 ∧
      Summable (fun k : ℕ => streamOperator D (β (N + k)) (fourToTwo D u)) ∧
      (∑' k : ℕ, streamOperator D (β (N + k)) (fourToTwo D u)) =
        forwardDivergence D (∑' k : ℕ, c0 k) (∑' k : ℕ, c1 k) ∧
      ‖∑' k : ℕ, c0 k‖ ≤ K * dyadicRate a N * dyadicRateSum a ∧
      ‖∑' k : ℕ, c1 k‖ ≤ K * dyadicRate a N * dyadicRateSum a := by
  dsimp only
  have hex (k : ℕ) := exists_streamOperator_current D (β (N + k)) u
  choose c0 c1 hstream hnorm using hex
  let A : ℝ := |xi 0 + xi 1| + |xi 0 - xi 1|
  let K : ℝ := 4 * Real.sqrt 2 * C * ‖u‖
  have hA : 0 ≤ A := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hsource_nonneg (k : ℕ) :
      0 ≤ 4 * Real.sqrt 2 * bandFaceL4 D (β (N + k)) * ‖u‖ := by
    have h := bandFaceL4_nonneg D (β (N + k))
    positivity
  have hsource (k : ℕ) :
      4 * Real.sqrt 2 * bandFaceL4 D (β (N + k)) * ‖u‖ ≤
        K * dyadicRate a (N + k) := by
    calc
      _ ≤ 4 * Real.sqrt 2 * (C * dyadicRate a (N + k)) * ‖u‖ := by
        gcongr
        exact hβ k
      _ = K * dyadicRate a (N + k) := by
        dsimp [K]
        ring
  have hcurrent0 (k : ℕ) : ‖c0 k‖ ≤ K * dyadicRate a (N + k) := by
    have hs : (4 * Real.sqrt 2 * bandFaceL4 D (β (N + k)) * ‖u‖) ^ 2 ≤
        (K * dyadicRate a (N + k)) ^ 2 :=
      pow_le_pow_left₀ (hsource_nonneg k) (hsource k) 2
    apply (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hK (dyadicRate_nonneg a (N + k)))).mp
    exact (le_add_of_nonneg_right (sq_nonneg ‖c1 k‖)).trans ((hnorm k).trans hs)
  have hcurrent1 (k : ℕ) : ‖c1 k‖ ≤ K * dyadicRate a (N + k) := by
    have hs : (4 * Real.sqrt 2 * bandFaceL4 D (β (N + k)) * ‖u‖) ^ 2 ≤
        (K * dyadicRate a (N + k)) ^ 2 :=
      pow_le_pow_left₀ (hsource_nonneg k) (hsource k) 2
    apply (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hK (dyadicRate_nonneg a (N + k)))).mp
    exact (le_add_of_nonneg_left (sq_nonneg ‖c0 k‖)).trans ((hnorm k).trans hs)
  have hforcing (k : ℕ) : ‖streamForcing D (β (N + k)) xi‖ ≤
      (A * C) * dyadicRate a (N + k) := by
    calc
      _ ≤ A * bandFaceL4 D (β (N + k)) := by
        exact norm_streamForcing_le_axisWeight_mul_bandFaceL4 D _ _
      _ ≤ A * (C * dyadicRate a (N + k)) :=
        mul_le_mul_of_nonneg_left (hβ k) hA
      _ = (A * C) * dyadicRate a (N + k) := by ring
  have hsumForcing := summable_and_norm_tsum_le_dyadicRate a N (A * C)
    (mul_nonneg hA hC) (fun k => streamForcing D (β (N + k)) xi) hforcing
  have hsum0 := summable_and_norm_tsum_le_dyadicRate a N K hK c0 hcurrent0
  have hsum1 := summable_and_norm_tsum_le_dyadicRate a N K hK c1 hcurrent1
  have hmap0 : Summable (fun k => D.difference (-step 0) (c0 k)) :=
    hsum0.1.mapL (D.difference (-step 0))
  have hmap1 : Summable (fun k => D.difference (-step 1) (c1 k)) :=
    hsum1.1.mapL (D.difference (-step 1))
  have hsumOperator : Summable
      (fun k : ℕ => streamOperator D (β (N + k)) (fourToTwo D u)) := by
    apply (hmap0.add hmap1).congr
    intro k
    rw [← forwardDivergence_eq, ← hstream k]
  refine ⟨c0, c1, hstream, hsumForcing.1, hsumForcing.2,
    hsum0.1, hsum1.1, hsumOperator, ?_, hsum0.2, hsum1.2⟩
  calc
    (∑' k : ℕ, streamOperator D (β (N + k)) (fourToTwo D u)) =
        ∑' k : ℕ, forwardDivergence D (c0 k) (c1 k) := tsum_congr hstream
    _ = ∑' k : ℕ, (D.difference (-step 0) (c0 k) +
          D.difference (-step 1) (c1 k)) := by
      apply tsum_congr
      intro k
      rw [forwardDivergence_eq]
    _ = (∑' k : ℕ, D.difference (-step 0) (c0 k)) +
          (∑' k : ℕ, D.difference (-step 1) (c1 k)) := hmap0.tsum_add hmap1
    _ = D.difference (-step 0) (∑' k : ℕ, c0 k) +
          D.difference (-step 1) (∑' k : ℕ, c1 k) := by
      rw [← (D.difference (-step 0)).map_tsum hsum0.1,
        ← (D.difference (-step 1)).map_tsum hsum1.1]
    _ = forwardDivergence D (∑' k : ℕ, c0 k) (∑' k : ℕ, c1 k) := by
      rw [forwardDivergence_eq]

end

end SquareIce.InfiniteVolume.StationaryModel
