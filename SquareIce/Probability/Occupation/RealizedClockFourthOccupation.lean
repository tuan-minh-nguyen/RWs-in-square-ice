/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.Occupation.TiledQuenchedOccupationClock
import SquareIce.Probability.Martingale.CorrectedSkeletonRealFreedman
import SquareIce.Probability.Stopping.ObservedFiniteSegmentMoments

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Fourth-moment control of realized-clock occupation fluctuations

On a fixed completed skeleton interval, subtracting the spatial compensator
from holding-time occupation gives a sum of independent centred exponential
variables with spatially dependent weights.  Conditioning on the entire
outgoing-choice path gives an exact fourth-moment formula.  Integration over
the original skeleton law retains all correlations between occupied states.

The real corrected path is its corrected skeleton minus this compensated
holding defect and minus its literal unfinished drift.  The pathwise occupied
integral also contains the spatial compensator and, away from arrival times,
the unfinished holding contribution.  Neither is bounded by the
clock-fluctuation estimate.  No random-count estimate, `qgood`
complement tail, normalized bracket limit, or tightness is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.RealizedClockFourthOccupation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Moments
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.CorrectedSkeletonRealFreedman
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell

/-- The rate-two exponential law is a probability measure, made explicit for
all finite and infinite product APIs used in this module. -/
instance rateTwoFourthExpProbability : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

/-- The fourth power of the centred rate-two holding residual is integrable. -/
lemma integrable_rateTwoCenteredResidual_fourth :
    Integrable (fun r => (rateTwoCenteredResidual r) ^ 4) (expMeasure (2 : ℝ)) := by
  have h1 := SquareIce.Probability.integrable_pow_expMeasure_of_pos
    (r := (2 : ℝ)) (by norm_num) 1
  have h2 := SquareIce.Probability.integrable_pow_expMeasure_of_pos
    (r := (2 : ℝ)) (by norm_num) 2
  have h3 := SquareIce.Probability.integrable_pow_expMeasure_of_pos
    (r := (2 : ℝ)) (by norm_num) 3
  have h4 := SquareIce.Probability.integrable_pow_expMeasure_of_pos
    (r := (2 : ℝ)) (by norm_num) 4
  have hpoly : (fun r => (rateTwoCenteredResidual r) ^ 4) = fun r : ℝ =>
      r ^ 4 - 2 * r ^ 3 + (3 / 2 : ℝ) * r ^ 2 - (1 / 2 : ℝ) * r + 1 / 16 := by
    funext r
    unfold rateTwoCenteredResidual
    ring
  have h1' : Integrable (fun r : ℝ => r) (expMeasure (2 : ℝ)) := by
    simpa only [pow_one] using h1
  rw [hpoly]
  exact (((h4.sub (h3.const_mul 2)).add (h2.const_mul (3 / 2))).sub
    (h1'.const_mul (1 / 2))).add (integrable_const _)

/-- The exact fourth central moment of the source exponential holding law. -/
theorem integral_rateTwoCenteredResidual_fourth :
    (∫ r, (rateTwoCenteredResidual r) ^ 4 ∂expMeasure (2 : ℝ)) = 9 / 16 := by
  have h1 := SquareIce.Probability.integrable_id_expMeasure_two
  have h2 := SquareIce.Probability.integrable_pow_expMeasure_of_pos
    (r := (2 : ℝ)) (by norm_num) 2
  have h3 := SquareIce.Probability.integrable_pow_expMeasure_of_pos
    (r := (2 : ℝ)) (by norm_num) 3
  have h4 := SquareIce.Probability.integrable_pow_expMeasure_of_pos
    (r := (2 : ℝ)) (by norm_num) 4
  have hm2 : (∫ r : ℝ, r ^ 2 ∂expMeasure (2 : ℝ)) = 1 / 2 := by
    rw [SquareIce.Probability.integral_pow_expMeasure_of_pos (by norm_num)]
    norm_num [Nat.factorial]
  have hm3 : (∫ r : ℝ, r ^ 3 ∂expMeasure (2 : ℝ)) = 3 / 4 := by
    rw [SquareIce.Probability.integral_pow_expMeasure_of_pos (by norm_num)]
    norm_num [Nat.factorial]
  have hm4 : (∫ r : ℝ, r ^ 4 ∂expMeasure (2 : ℝ)) = 3 / 2 := by
    rw [SquareIce.Probability.integral_pow_expMeasure_of_pos (by norm_num)]
    norm_num [Nat.factorial]
  have hpoly : (fun r => (rateTwoCenteredResidual r) ^ 4) = fun r : ℝ =>
      r ^ 4 - 2 * r ^ 3 + (3 / 2 : ℝ) * r ^ 2 - (1 / 2 : ℝ) * r + 1 / 16 := by
    funext r
    unfold rateTwoCenteredResidual
    ring
  have hA : (∫ r : ℝ, r ^ 4 - 2 * r ^ 3 + (3 / 2 : ℝ) * r ^ 2 -
      (1 / 2 : ℝ) * r + 1 / 16 ∂expMeasure (2 : ℝ)) =
      (∫ r : ℝ, r ^ 4 - 2 * r ^ 3 + (3 / 2 : ℝ) * r ^ 2 -
        (1 / 2 : ℝ) * r ∂expMeasure (2 : ℝ)) +
        ∫ _r : ℝ, (1 / 16 : ℝ) ∂expMeasure (2 : ℝ) := by
    exact integral_add (((h4.sub (h3.const_mul 2)).add (h2.const_mul (3 / 2))).sub
      (h1.const_mul (1 / 2))) (integrable_const _)
  have hB : (∫ r : ℝ, r ^ 4 - 2 * r ^ 3 + (3 / 2 : ℝ) * r ^ 2 -
      (1 / 2 : ℝ) * r ∂expMeasure (2 : ℝ)) =
      (∫ r : ℝ, r ^ 4 - 2 * r ^ 3 + (3 / 2 : ℝ) * r ^ 2 ∂expMeasure (2 : ℝ)) -
        ∫ r : ℝ, (1 / 2 : ℝ) * r ∂expMeasure (2 : ℝ) := by
    exact integral_sub ((h4.sub (h3.const_mul 2)).add (h2.const_mul (3 / 2)))
      (h1.const_mul (1 / 2))
  have hC : (∫ r : ℝ, r ^ 4 - 2 * r ^ 3 + (3 / 2 : ℝ) * r ^ 2 ∂expMeasure (2 : ℝ)) =
      (∫ r : ℝ, r ^ 4 - 2 * r ^ 3 ∂expMeasure (2 : ℝ)) +
        ∫ r : ℝ, (3 / 2 : ℝ) * r ^ 2 ∂expMeasure (2 : ℝ) := by
    exact integral_add (h4.sub (h3.const_mul 2)) (h2.const_mul (3 / 2))
  have hD : (∫ r : ℝ, r ^ 4 - 2 * r ^ 3 ∂expMeasure (2 : ℝ)) =
      (∫ r : ℝ, r ^ 4 ∂expMeasure (2 : ℝ)) -
        ∫ r : ℝ, 2 * r ^ 3 ∂expMeasure (2 : ℝ) := by
    exact integral_sub h4 (h3.const_mul 2)
  rw [hpoly, hA, hB, hC, hD]
  rw [integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hm4, hm3, hm2, SquareIce.Probability.integral_id_expMeasure_two]
  simp only [integral_const, probReal_univ, one_smul]
  norm_num

/-- The centred residual belongs to `L⁴`. -/
lemma memLp_rateTwoCenteredResidual_four :
    MemLp rateTwoCenteredResidual 4 (expMeasure (2 : ℝ)) := by
  apply (integrable_norm_rpow_iff measurable_rateTwoCenteredResidual.aestronglyMeasurable
    (p := 4) (by norm_num) (by norm_num)).mp
  convert integrable_rateTwoCenteredResidual_fourth using 1
  ext r
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  convert (abs_pow (rateTwoCenteredResidual r) 4).symm.trans
    (abs_of_nonneg (by positivity)) using 1
  all_goals norm_num [Real.rpow_natCast]

/-- Lower natural powers are integrable from an `L⁴` bound on a finite
measure.  The signed power, not merely its norm, is returned. -/
lemma integrable_pow_of_memLp_four {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : MemLp f 4 μ)
    {n : ℕ} (hn : n ≤ 4) : Integrable (fun ω => f ω ^ n) μ := by
  have hfn : MemLp f n μ := hf.mono_exponent (by exact_mod_cast hn)
  have hnorm : Integrable (fun ω => ‖f ω ^ n‖) μ := by
    simpa only [norm_pow] using hfn.integrable_norm_pow'
  exact (integrable_norm_iff (hf.1.pow n)).mp hnorm

/-- A sum of two independent centred variables has no mixed second moment. -/
theorem integral_add_pow_two_of_indepFun_of_centered {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hXY : IndepFun X Y μ) (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ)
    (hmX : (∫ ω, X ω ∂μ) = 0) (hmY : (∫ ω, Y ω ∂μ) = 0) :
    (∫ ω, (X ω + Y ω) ^ 2 ∂μ) =
      (∫ ω, X ω ^ 2 ∂μ) + (∫ ω, Y ω ^ 2 ∂μ) := by
  have hX1 := integrable_pow_of_memLp_four hX (n := 1) (by omega)
  have hX2 := integrable_pow_of_memLp_four hX (n := 2) (by omega)
  have hY1 := integrable_pow_of_memLp_four hY (n := 1) (by omega)
  have hY2 := integrable_pow_of_memLp_four hY (n := 2) (by omega)
  have hX1' : Integrable X μ := by simpa only [pow_one] using hX1
  have hY1' : Integrable Y μ := by simpa only [pow_one] using hY1
  have hprod : Integrable (fun ω => X ω * Y ω) μ := hXY.integrable_mul hX1' hY1'
  have hprodint : (∫ ω, X ω * Y ω ∂μ) = 0 := by
    rw [hXY.integral_fun_mul_eq_mul_integral hX.1 hY.1, hmX, hmY, zero_mul]
  calc
    (∫ ω, (X ω + Y ω) ^ 2 ∂μ) =
        ∫ ω, (X ω ^ 2 + 2 * (X ω * Y ω) + Y ω ^ 2) ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      ring
    _ = (∫ ω, X ω ^ 2 ∂μ) + (∫ ω, Y ω ^ 2 ∂μ) := by
      rw [integral_add (f := fun ω => X ω ^ 2 + 2 * (X ω * Y ω))
        (g := fun ω => Y ω ^ 2) (hX2.add (hprod.const_mul 2)) hY2,
        integral_add (f := fun ω => X ω ^ 2) (g := fun ω => 2 * (X ω * Y ω))
          hX2 (hprod.const_mul 2), integral_const_mul, hprodint]
      ring

/-- Addition formula for the fourth moment of two independent centred real
random variables.  Only the diagonal and two-two mixed terms survive. -/
theorem integral_add_pow_four_of_indepFun_of_centered {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hXY : IndepFun X Y μ) (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ)
    (hmX : (∫ ω, X ω ∂μ) = 0) (hmY : (∫ ω, Y ω ∂μ) = 0) :
    (∫ ω, (X ω + Y ω) ^ 4 ∂μ) =
      (∫ ω, X ω ^ 4 ∂μ) + 6 * (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ) +
        (∫ ω, Y ω ^ 4 ∂μ) := by
  have hX1 := integrable_pow_of_memLp_four hX (n := 1) (by omega)
  have hX2 := integrable_pow_of_memLp_four hX (n := 2) (by omega)
  have hX3 := integrable_pow_of_memLp_four hX (n := 3) (by omega)
  have hX4 := integrable_pow_of_memLp_four hX (n := 4) (by omega)
  have hY1 := integrable_pow_of_memLp_four hY (n := 1) (by omega)
  have hY2 := integrable_pow_of_memLp_four hY (n := 2) (by omega)
  have hY3 := integrable_pow_of_memLp_four hY (n := 3) (by omega)
  have hY4 := integrable_pow_of_memLp_four hY (n := 4) (by omega)
  have h31 : IndepFun (fun ω => X ω ^ 3) Y μ :=
    hXY.comp (measurable_id.pow_const 3) measurable_id
  have h22 : IndepFun (fun ω => X ω ^ 2) (fun ω => Y ω ^ 2) μ :=
    hXY.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have h13 : IndepFun X (fun ω => Y ω ^ 3) μ :=
    hXY.comp measurable_id (measurable_id.pow_const 3)
  have hX1' : Integrable X μ := by simpa only [pow_one] using hX1
  have hY1' : Integrable Y μ := by simpa only [pow_one] using hY1
  have h31i : Integrable (fun ω => X ω ^ 3 * Y ω) μ := h31.integrable_mul hX3 hY1'
  have h22i : Integrable (fun ω => X ω ^ 2 * Y ω ^ 2) μ := h22.integrable_mul hX2 hY2
  have h13i : Integrable (fun ω => X ω * Y ω ^ 3) μ := h13.integrable_mul hX1' hY3
  have h31int : (∫ ω, X ω ^ 3 * Y ω ∂μ) = 0 := by
    rw [h31.integral_fun_mul_eq_mul_integral (hX.1.pow 3) hY.1, hmY, mul_zero]
  have h22int : (∫ ω, X ω ^ 2 * Y ω ^ 2 ∂μ) =
      (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ) := by
    exact h22.integral_fun_mul_eq_mul_integral (hX.1.pow 2) (hY.1.pow 2)
  have h13int : (∫ ω, X ω * Y ω ^ 3 ∂μ) = 0 := by
    rw [h13.integral_fun_mul_eq_mul_integral hX.1 (hY.1.pow 3), hmX, zero_mul]
  calc
    (∫ ω, (X ω + Y ω) ^ 4 ∂μ) = ∫ ω,
        (X ω ^ 4 + 4 * (X ω ^ 3 * Y ω) + 6 * (X ω ^ 2 * Y ω ^ 2) +
          4 * (X ω * Y ω ^ 3) + Y ω ^ 4) ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      ring
    _ = (∫ ω, X ω ^ 4 ∂μ) + 6 * (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ) +
        (∫ ω, Y ω ^ 4 ∂μ) := by
      rw [integral_add (f := fun ω => X ω ^ 4 + 4 * (X ω ^ 3 * Y ω) +
        6 * (X ω ^ 2 * Y ω ^ 2) + 4 * (X ω * Y ω ^ 3)) (g := fun ω => Y ω ^ 4)
        ((((hX4.add (h31i.const_mul 4)).add (h22i.const_mul 6)).add
          (h13i.const_mul 4))) hY4]
      rw [integral_add (f := fun ω => X ω ^ 4 + 4 * (X ω ^ 3 * Y ω) +
        6 * (X ω ^ 2 * Y ω ^ 2)) (g := fun ω => 4 * (X ω * Y ω ^ 3))
        ((hX4.add (h31i.const_mul 4)).add (h22i.const_mul 6)) (h13i.const_mul 4)]
      rw [integral_add (f := fun ω => X ω ^ 4 + 4 * (X ω ^ 3 * Y ω))
        (g := fun ω => 6 * (X ω ^ 2 * Y ω ^ 2))
        (hX4.add (h31i.const_mul 4)) (h22i.const_mul 6),
        integral_add (f := fun ω => X ω ^ 4) (g := fun ω => 4 * (X ω ^ 3 * Y ω))
          hX4 (h31i.const_mul 4)]
      simp_rw [integral_const_mul]
      rw [h31int, h22int, h13int]
      ring


/-- The sum of exponentially centred holdings with deterministic spatial
weights on an arbitrary finite set of actual clock coordinates. -/
def rateTwoWeightedSum (s : Finset ℕ) (b : ℕ → ℝ) (g : RateTwoClockSpace) : ℝ :=
  ∑ k ∈ s, rateTwoCenteredResidual (g k) * b k

/-- One weighted clock coordinate has the expected exponential law in `L⁴`. -/
lemma memLp_rateTwoWeightedCoordinate (k : ℕ) (b : ℝ) :
    MemLp (fun g : RateTwoClockSpace => rateTwoCenteredResidual (g k) * b) 4
      rateTwoGapLaw := by
  have hmeasure : MeasurePreserving (fun g : RateTwoClockSpace => g k)
      rateTwoGapLaw (expMeasure (2 : ℝ)) :=
    (hasLaw_rateTwoGap k).measurePreserving (measurable_pi_apply k)
  have h := memLp_rateTwoCenteredResidual_four.comp_measurePreserving hmeasure
  have h' : MemLp (fun g : RateTwoClockSpace => rateTwoCenteredResidual (g k)) 4
      rateTwoGapLaw := by
    simpa only [Function.comp_def] using h
  exact h'.mul_const b

/-- Every finite weighted clock sum is in `L⁴`; the weights need not be
independent because they are deterministic on this fibre. -/
lemma memLp_rateTwoWeightedSum_four (s : Finset ℕ) (b : ℕ → ℝ) :
    MemLp (rateTwoWeightedSum s b) 4 rateTwoGapLaw := by
  unfold rateTwoWeightedSum
  exact memLp_finsetSum s (fun k _hk => memLp_rateTwoWeightedCoordinate k (b k))

/-- The first, second, and fourth moments of one weighted coordinate. -/
theorem integral_rateTwoWeightedCoordinate (k : ℕ) (b : ℝ) :
    (∫ g, (rateTwoCenteredResidual (g k) * b) ^ 1 ∂rateTwoGapLaw) = 0 ∧
    (∫ g, (rateTwoCenteredResidual (g k) * b) ^ 2 ∂rateTwoGapLaw) =
      (1 / 4 : ℝ) * b ^ 2 ∧
    (∫ g, (rateTwoCenteredResidual (g k) * b) ^ 4 ∂rateTwoGapLaw) =
      (9 / 16 : ℝ) * b ^ 4 := by
  have hmap (n : ℕ) :
      (∫ g, (rateTwoCenteredResidual (g k) * b) ^ n ∂rateTwoGapLaw) =
        ∫ r, (rateTwoCenteredResidual r * b) ^ n ∂expMeasure (2 : ℝ) := by
    exact (hasLaw_rateTwoGap k).integral_comp
      ((measurable_rateTwoCenteredResidual.mul_const b).pow_const n).aestronglyMeasurable
  refine ⟨?_, ?_, ?_⟩
  · rw [hmap 1]
    calc
      (∫ r, (rateTwoCenteredResidual r * b) ^ 1 ∂expMeasure (2 : ℝ)) =
          (∫ r, rateTwoCenteredResidual r ∂expMeasure (2 : ℝ)) * b := by
        simp only [pow_one, integral_mul_const]
      _ = 0 := by rw [integral_rateTwoCenteredResidual, zero_mul]
  · rw [hmap 2]
    calc
      (∫ r, (rateTwoCenteredResidual r * b) ^ 2 ∂expMeasure (2 : ℝ)) =
          ∫ r, (rateTwoCenteredResidual r) ^ 2 * b ^ 2 ∂expMeasure (2 : ℝ) := by
        apply integral_congr_ae
        filter_upwards with r
        ring
      _ = (∫ r, (rateTwoCenteredResidual r) ^ 2 ∂expMeasure (2 : ℝ)) * b ^ 2 :=
        integral_mul_const _ _
      _ = (1 / 4 : ℝ) * b ^ 2 := by rw [integral_rateTwoCenteredResidual_sq]
  · rw [hmap 4]
    calc
      (∫ r, (rateTwoCenteredResidual r * b) ^ 4 ∂expMeasure (2 : ℝ)) =
          ∫ r, (rateTwoCenteredResidual r) ^ 4 * b ^ 4 ∂expMeasure (2 : ℝ) := by
        apply integral_congr_ae
        filter_upwards with r
        ring
      _ = (∫ r, (rateTwoCenteredResidual r) ^ 4 ∂expMeasure (2 : ℝ)) * b ^ 4 :=
        integral_mul_const _ _
      _ = (9 / 16 : ℝ) * b ^ 4 := by rw [integral_rateTwoCenteredResidual_fourth]

/-- The compensated finite clock sum has conditional mean zero. -/
theorem integral_rateTwoWeightedSum (s : Finset ℕ) (b : ℕ → ℝ) :
    (∫ g, rateTwoWeightedSum s b g ∂rateTwoGapLaw) = 0 := by
  unfold rateTwoWeightedSum
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro k hk
    have h := (integral_rateTwoWeightedCoordinate k (b k)).1
    simpa only [pow_one] using h
  · intro k hk
    have h := memLp_rateTwoWeightedCoordinate k (b k)
    simpa only [pow_one] using integrable_pow_of_memLp_four h (n := 1) (by omega)

/-- The exact second moment on every finite subset of the original infinite
clock.  No independence of spatial weights is used. -/
theorem integral_rateTwoWeightedSum_sq (s : Finset ℕ) (b : ℕ → ℝ) :
    (∫ g, (rateTwoWeightedSum s b g) ^ 2 ∂rateTwoGapLaw) =
      (1 / 4 : ℝ) * ∑ k ∈ s, (b k) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty =>
      simp [rateTwoWeightedSum]
  | cons a s ha ih =>
      have hweighted : iIndepFun
          (fun k (g : RateTwoClockSpace) => rateTwoCenteredResidual (g k) * b k)
          rateTwoGapLaw := by
        have h := iIndepFun_rateTwoGap.comp
          (fun k r => rateTwoCenteredResidual r * b k)
          (fun k => measurable_rateTwoCenteredResidual.mul_const (b k))
        simpa only [Function.comp_def] using h
      have hindep : IndepFun (rateTwoWeightedSum s b)
          (fun g : RateTwoClockSpace => rateTwoCenteredResidual (g a) * b a)
          rateTwoGapLaw := by
        have h := hweighted.indepFun_finsetSum_of_notMem
          (fun k => (measurable_rateTwoCenteredResidual.comp
            (measurable_pi_apply k)).mul_const (b k)) ha
        have hsumfun : rateTwoWeightedSum s b = ∑ k ∈ s,
            (fun g : RateTwoClockSpace => rateTwoCenteredResidual (g k) * b k) := by
          funext g
          simp only [rateTwoWeightedSum, Finset.sum_apply]
        rw [hsumfun]
        exact h
      have hfun : rateTwoWeightedSum (Finset.cons a s ha) b = fun g =>
          rateTwoWeightedSum s b g + rateTwoCenteredResidual (g a) * b a := by
        funext g
        simp only [rateTwoWeightedSum, Finset.sum_cons]
        ring
      rw [hfun, integral_add_pow_two_of_indepFun_of_centered hindep
        (memLp_rateTwoWeightedSum_four s b) (memLp_rateTwoWeightedCoordinate a (b a))
        (integral_rateTwoWeightedSum s b) (by
          simpa only [pow_one] using (integral_rateTwoWeightedCoordinate a (b a)).1)]
      rw [ih, (integral_rateTwoWeightedCoordinate a (b a)).2.1]
      simp only [Finset.sum_cons]
      ring

/-- **Exact fourth moment of the compensated realized-clock sum.**  The only
mixed terms are products of second moments on distinct coordinates. -/
theorem integral_rateTwoWeightedSum_fourth (s : Finset ℕ) (b : ℕ → ℝ) :
    (∫ g, (rateTwoWeightedSum s b g) ^ 4 ∂rateTwoGapLaw) =
      (3 / 16 : ℝ) * (∑ k ∈ s, (b k) ^ 2) ^ 2 +
        (3 / 8 : ℝ) * ∑ k ∈ s, (b k) ^ 4 := by
  induction s using Finset.cons_induction with
  | empty =>
      simp [rateTwoWeightedSum]
  | cons a s ha ih =>
      have hweighted : iIndepFun
          (fun k (g : RateTwoClockSpace) => rateTwoCenteredResidual (g k) * b k)
          rateTwoGapLaw := by
        have h := iIndepFun_rateTwoGap.comp
          (fun k r => rateTwoCenteredResidual r * b k)
          (fun k => measurable_rateTwoCenteredResidual.mul_const (b k))
        simpa only [Function.comp_def] using h
      have hindep : IndepFun (rateTwoWeightedSum s b)
          (fun g : RateTwoClockSpace => rateTwoCenteredResidual (g a) * b a)
          rateTwoGapLaw := by
        have h := hweighted.indepFun_finsetSum_of_notMem
          (fun k => (measurable_rateTwoCenteredResidual.comp
            (measurable_pi_apply k)).mul_const (b k)) ha
        have hsumfun : rateTwoWeightedSum s b = ∑ k ∈ s,
            (fun g : RateTwoClockSpace => rateTwoCenteredResidual (g k) * b k) := by
          funext g
          simp only [rateTwoWeightedSum, Finset.sum_apply]
        rw [hsumfun]
        exact h
      have hfun : rateTwoWeightedSum (Finset.cons a s ha) b = fun g =>
          rateTwoWeightedSum s b g + rateTwoCenteredResidual (g a) * b a := by
        funext g
        simp only [rateTwoWeightedSum, Finset.sum_cons]
        ring
      rw [hfun, integral_add_pow_four_of_indepFun_of_centered hindep
        (memLp_rateTwoWeightedSum_four s b) (memLp_rateTwoWeightedCoordinate a (b a))
        (integral_rateTwoWeightedSum s b) (by
          simpa only [pow_one] using (integral_rateTwoWeightedCoordinate a (b a)).1)]
      rw [ih, integral_rateTwoWeightedSum_sq,
        (integral_rateTwoWeightedCoordinate a (b a)).2.1,
        (integral_rateTwoWeightedCoordinate a (b a)).2.2]
      simp only [Finset.sum_cons]
      ring

/-- A simpler uniform fourth-moment majorant. -/
theorem integral_rateTwoWeightedSum_fourth_le (s : Finset ℕ) (b : ℕ → ℝ) :
    (∫ g, (rateTwoWeightedSum s b g) ^ 4 ∂rateTwoGapLaw) ≤
      (9 / 16 : ℝ) * (∑ k ∈ s, (b k) ^ 2) ^ 2 := by
  rw [integral_rateTwoWeightedSum_fourth]
  have hs : (∑ k ∈ s, ((b k) ^ 2) ^ 2) ≤ (∑ k ∈ s, (b k) ^ 2) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun k _hk => sq_nonneg (b k))
  have hs' : (∑ k ∈ s, (b k) ^ 4) ≤ (∑ k ∈ s, (b k) ^ 2) ^ 2 := by
    simpa only [← pow_mul, Nat.mul_comm 2] using hs
  have hnonneg : 0 ≤ (∑ k ∈ s, (b k) ^ 2) ^ 2 := sq_nonneg _
  nlinarith

/-- Fourth-moment Markov bound with the actual threshold normalization. -/
theorem measureReal_abs_le_of_fourth_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 4 μ)
    {K x : ℝ} (hx : 0 < x) (hmoment : (∫ ω, f ω ^ 4 ∂μ) ≤ K) :
    μ.real {ω | x ≤ |f ω|} ≤ K / x ^ 4 := by
  have hf4 := integrable_pow_of_memLp_four hf (n := 4) (by omega)
  have hsubset : {ω | x ≤ |f ω|} ⊆ {ω | x ^ 4 ≤ f ω ^ 4} := by
    intro ω hω
    change x ≤ |f ω| at hω
    change x ^ 4 ≤ f ω ^ 4
    calc
      x ^ 4 ≤ |f ω| ^ 4 := pow_le_pow_left₀ hx.le hω 4
      _ = f ω ^ 4 := (abs_pow (f ω) 4).symm.trans (abs_of_nonneg (by positivity))
  have hreal : μ.real {ω | x ≤ |f ω|} ≤ μ.real {ω | x ^ 4 ≤ f ω ^ 4} :=
    measureReal_mono hsubset (measure_ne_top _ _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω => f ω ^ 4)
    (ae_of_all _ (fun ω => by positivity)) hf4 (x ^ 4)
  apply (le_div_iff₀ (by positivity : 0 < x ^ 4)).2
  calc
    μ.real {ω | x ≤ |f ω|} * x ^ 4 ≤ μ.real {ω | x ^ 4 ≤ f ω ^ 4} * x ^ 4 :=
      mul_le_mul_of_nonneg_right hreal (by positivity)
    _ = x ^ 4 * μ.real {ω | x ^ 4 ≤ f ω ^ 4} := by ring
    _ ≤ ∫ ω, f ω ^ 4 ∂μ := hmarkov
    _ ≤ K := hmoment

/-- **Quenched clock-fluctuation tail on the actual infinite gap law.** -/
theorem measureReal_rateTwoWeightedSum_abs_le (s : Finset ℕ) (b : ℕ → ℝ)
    {x : ℝ} (hx : 0 < x) :
    rateTwoGapLaw.real {g | x ≤ |rateTwoWeightedSum s b g|} ≤
      ((9 / 16 : ℝ) * (∑ k ∈ s, (b k) ^ 2) ^ 2) / x ^ 4 := by
  exact measureReal_abs_le_of_fourth_moment_bound (memLp_rateTwoWeightedSum_four s b)
    hx (integral_rateTwoWeightedSum_fourth_le s b)


/-- Uniform square bounds on the weights give the cardinality-scaled budget. -/
theorem integral_rateTwoWeightedSum_fourth_le_of_bound (s : Finset ℕ) (b : ℕ → ℝ)
    {B : ℝ} (hB : ∀ k, (b k) ^ 2 ≤ B ^ 2) :
    (∫ g, (rateTwoWeightedSum s b g) ^ 4 ∂rateTwoGapLaw) ≤
      (9 / 16 : ℝ) * (s.card * B ^ 2) ^ 2 := by
  have hs : (∑ k ∈ s, (b k) ^ 2) ≤ s.card * B ^ 2 := by
    calc
      (∑ k ∈ s, (b k) ^ 2) ≤ ∑ _k ∈ s, B ^ 2 := Finset.sum_le_sum (fun k _hk => hB k)
      _ = s.card * B ^ 2 := by simp
  have hs0 : 0 ≤ ∑ k ∈ s, (b k) ^ 2 := Finset.sum_nonneg (fun k _hk => sq_nonneg _)
  have hcard : 0 ≤ (s.card : ℝ) * B ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  calc
    (∫ g, (rateTwoWeightedSum s b g) ^ 4 ∂rateTwoGapLaw) ≤
        (9 / 16 : ℝ) * (∑ k ∈ s, (b k) ^ 2) ^ 2 :=
      integral_rateTwoWeightedSum_fourth_le s b
    _ ≤ (9 / 16 : ℝ) * (s.card * B ^ 2) ^ 2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs 2) (by norm_num)

/-- The compensated completed-holding fluctuation on the actual augmented
skeleton, with `N` completed states and no random re-indexing. -/
def tiledClockCompensated (U : Rect) (a : Environment × GridOffset U)
    (start : Lattice) (Φ : Environment × GridOffset U → ℝ) (N : ℕ)
    (z : QuenchedSpace) : ℝ :=
  rateTwoWeightedSum (Finset.range N)
    (fun k => Φ (tiledSkeletonState U a start z.2 k)) z.1

/-- The path-dependent spatial compensator paired with
`tiledClockCompensated`. -/
def tiledClockSpatialCompensator (U : Rect) (a : Environment × GridOffset U)
    (start : Lattice) (Φ : Environment × GridOffset U → ℝ) (N : ℕ)
    (z : QuenchedSpace) : ℝ :=
  (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, Φ (tiledSkeletonState U a start z.2 k)

/-- Exact realized occupation at an arbitrary nonnegative time.  On the good
fibre, the completed holdings split into clock fluctuation and spatial
compensator.  The final unfinished term remains explicit. -/
theorem integral_realizedTiledOccupation_eq_compensated_add_spatial_add_unfinished
    (U : Rect) (ω : Environment) (θ : GridOffset U) (start : Lattice)
    (Φ : Environment × GridOffset U → ℝ) (z : QuenchedSpace) {T : ℝ}
    (hT : 0 ≤ T) (hg : GoodRateTwoGaps z.1) :
    (∫ u, Φ (tiledSkeletonState U (ω, θ) start z.2
      ((realizedJumpClock z.1).count u)) ∂(volume.restrict (Set.Ioc 0 T))) =
      tiledClockCompensated U (ω, θ) start Φ ((realizedJumpClock z.1).count T) z +
      tiledClockSpatialCompensator U (ω, θ) start Φ
        ((realizedJumpClock z.1).count T) z +
      (T - (realizedJumpClock z.1).holdingStart ((realizedJumpClock z.1).count T)) •
        Φ (tiledSkeletonState U (ω, θ) start z.2 ((realizedJumpClock z.1).count T)) := by
  rw [integral_realizedTiledSkeletonOccupation_eq_holdingSum U ω θ start Φ z hT]
  have hclock := realizedJumpClock_of_good z.1 hg
  have hhold (k : ℕ) : (realizedJumpClock z.1).holdingTime k = z.1 k := by
    rw [hclock, goodJumpClock_holdingTime_eq_quenchedGap z hg k]
    rfl
  simp_rw [hhold]
  have hdecomp :
      (∑ k ∈ Finset.range ((realizedJumpClock z.1).count T),
        z.1 k • Φ (tiledSkeletonState U (ω, θ) start z.2 k)) =
      tiledClockCompensated U (ω, θ) start Φ ((realizedJumpClock z.1).count T) z +
      tiledClockSpatialCompensator U (ω, θ) start Φ
        ((realizedJumpClock z.1).count T) z := by
    unfold tiledClockCompensated tiledClockSpatialCompensator rateTwoWeightedSum
      rateTwoCenteredResidual
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hdecomp]

/-- At the `n`-th realized arrival the unfinished term vanishes, leaving the
completed clock fluctuation plus its spatial compensator. -/
theorem integral_realizedTiledOccupation_jumpTime_eq_compensated_add_spatial
    (U : Rect) (ω : Environment) (θ : GridOffset U) (start : Lattice)
    (Φ : Environment × GridOffset U → ℝ) (z : QuenchedSpace) (n : ℕ)
    (hg : GoodRateTwoGaps z.1) :
    (∫ u, Φ (tiledSkeletonState U (ω, θ) start z.2
      ((realizedJumpClock z.1).count u))
      ∂(volume.restrict (Set.Ioc 0 ((realizedJumpClock z.1).jumpTime n)))) =
      tiledClockCompensated U (ω, θ) start Φ (n + 1) z +
      tiledClockSpatialCompensator U (ω, θ) start Φ (n + 1) z := by
  have hT : 0 ≤ (realizedJumpClock z.1).jumpTime n := by
    cases n with
    | zero => exact (realizedJumpClock z.1).first_pos.le
    | succ n => exact ((realizedJumpClock z.1).first_pos.trans
      ((realizedJumpClock z.1).strictMono (Nat.zero_lt_succ n))).le
  have h := integral_realizedTiledOccupation_eq_compensated_add_spatial_add_unfinished
    U ω θ start Φ z hT hg
  rw [(realizedJumpClock z.1).count_jumpTime] at h
  simpa only [JumpClock.holdingStart, sub_self, zero_smul, add_zero] using h

/-- Joint `L⁴` integrability of a bounded real tiled occupation fluctuation.
The spatial weights can have arbitrary correlations under `skeletonLaw`. -/
lemma memLp_tiledClockCompensated_four (U : Rect) (ω : Environment) (θ : GridOffset U)
    (start : Lattice) (Φ : Environment × GridOffset U → ℝ)
    (hΦmeas : Measurable Φ) {B : ℝ} (hB : ∀ a, ‖Φ a‖ ≤ B) (N : ℕ) :
    MemLp (tiledClockCompensated U (ω, θ) start Φ N) 4
      (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  have hclock (k : ℕ) : MemLp (fun z : QuenchedSpace => rateTwoCenteredResidual (z.1 k)) 4 P := by
    have hmeasure : MeasurePreserving (fun z : QuenchedSpace => z.1 k) P (expMeasure (2 : ℝ)) :=
      (hasLaw_independentQuenched_gap ω start k).measurePreserving
        ((measurable_pi_apply k).comp measurable_fst)
    have h := memLp_rateTwoCenteredResidual_four.comp_measurePreserving hmeasure
    simpa only [Function.comp_def] using h
  have hweight (k : ℕ) : Measurable (fun z : QuenchedSpace =>
      Φ (tiledSkeletonState U (ω, θ) start z.2 k)) := by
    exact hΦmeas.comp ((measurable_tiledSkeletonProcess_at U (ω, θ) start k).comp measurable_snd)
  have hweightInf (k : ℕ) : MemLp (fun z : QuenchedSpace =>
      Φ (tiledSkeletonState U (ω, θ) start z.2 k)) ∞ P :=
    MemLp.of_bound (hweight k).aestronglyMeasurable B
      (ae_of_all _ (fun z => hB (tiledSkeletonState U (ω, θ) start z.2 k)))
  have hterm (k : ℕ) : MemLp (fun z : QuenchedSpace =>
      rateTwoCenteredResidual (z.1 k) * Φ (tiledSkeletonState U (ω, θ) start z.2 k)) 4 P :=
    (hweightInf k).mul' (hclock k)
  unfold tiledClockCompensated rateTwoWeightedSum
  exact memLp_finsetSum (Finset.range N) (fun k _hk => hterm k)

/-- **Exact fourth moment on the actual quenched clock/choice product.**
Conditioning on the complete choice path retains the original spatial law. -/
theorem integral_tiledClockCompensated_fourth (U : Rect) (ω : Environment)
    (θ : GridOffset U) (start : Lattice) (Φ : Environment × GridOffset U → ℝ)
    (hΦmeas : Measurable Φ) {B : ℝ} (hB : ∀ a, ‖Φ a‖ ≤ B) (N : ℕ) :
    (∫ z, (tiledClockCompensated U (ω, θ) start Φ N z) ^ 4
      ∂independentQuenchedLaw ω start) =
      ∫ C, ((3 / 16 : ℝ) *
        (∑ k ∈ Finset.range N, (Φ (tiledSkeletonState U (ω, θ) start C k)) ^ 2) ^ 2 +
        (3 / 8 : ℝ) * ∑ k ∈ Finset.range N,
          (Φ (tiledSkeletonState U (ω, θ) start C k)) ^ 4) ∂skeletonLaw ω start := by
  have hm := memLp_tiledClockCompensated_four U ω θ start Φ hΦmeas hB N
  have hint := integrable_pow_of_memLp_four hm (n := 4) (by omega)
  unfold tiledClockCompensated at hm hint ⊢
  unfold independentQuenchedLaw at hm hint ⊢
  rw [integral_prod_symm _ hint]
  apply integral_congr_ae
  filter_upwards with C
  exact integral_rateTwoWeightedSum_fourth (Finset.range N)
    (fun k => Φ (tiledSkeletonState U (ω, θ) start C k))

/-- The uniform occupied-observable bound yields an explicit `N²B⁴`
fourth-moment budget on the original quenched path. -/
theorem integral_tiledClockCompensated_fourth_le (U : Rect) (ω : Environment)
    (θ : GridOffset U) (start : Lattice) (Φ : Environment × GridOffset U → ℝ)
    (hΦmeas : Measurable Φ) {B : ℝ} (hB : ∀ a, ‖Φ a‖ ≤ B) (N : ℕ) :
    (∫ z, (tiledClockCompensated U (ω, θ) start Φ N z) ^ 4
      ∂independentQuenchedLaw ω start) ≤ (9 / 16 : ℝ) * (N * B ^ 2) ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg (Φ (ω, θ))).trans (hB (ω, θ))
  have hm := memLp_tiledClockCompensated_four U ω θ start Φ hΦmeas hB N
  have hint := integrable_pow_of_memLp_four hm (n := 4) (by omega)
  unfold tiledClockCompensated at hm hint ⊢
  unfold independentQuenchedLaw at hm hint ⊢
  rw [integral_prod_symm _ hint]
  have hconst : Integrable (fun _C : ℕ → Choice => (9 / 16 : ℝ) * (N * B ^ 2) ^ 2)
      (skeletonLaw ω start) := integrable_const _
  calc
    _ ≤ ∫ _C : ℕ → Choice, (9 / 16 : ℝ) * (N * B ^ 2) ^ 2 ∂skeletonLaw ω start := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ (fun C => integral_nonneg (fun g => by positivity))
      · exact hconst
      · filter_upwards with C
        have hbound : ∀ k, (Φ (tiledSkeletonState U (ω, θ) start C k)) ^ 2 ≤ B ^ 2 := by
          intro k
          have hk := hB (tiledSkeletonState U (ω, θ) start C k)
          have hk' : |Φ (tiledSkeletonState U (ω, θ) start C k)| ≤ B := by
            simpa only [Real.norm_eq_abs] using hk
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB0).2 hk'
        simpa only [Finset.card_range] using
          (integral_rateTwoWeightedSum_fourth_le_of_bound (Finset.range N)
            (fun k => Φ (tiledSkeletonState U (ω, θ) start C k)) hbound)
    _ = (9 / 16 : ℝ) * (N * B ^ 2) ^ 2 := by simp

/-- **Actual quenched tail of the completed clock fluctuation.**  This is not
a tail for the spatial compensator, a random terminal count, or the unfinished
holding contribution. -/
theorem measureReal_tiledClockCompensated_abs_le (U : Rect) (ω : Environment)
    (θ : GridOffset U) (start : Lattice) (Φ : Environment × GridOffset U → ℝ)
    (hΦmeas : Measurable Φ) {B : ℝ} (hB : ∀ a, ‖Φ a‖ ≤ B) (N : ℕ)
    {x : ℝ} (hx : 0 < x) :
    (independentQuenchedLaw ω start).real
      {z | x ≤ |tiledClockCompensated U (ω, θ) start Φ N z|} ≤
        ((9 / 16 : ℝ) * (N * B ^ 2) ^ 2) / x ^ 4 := by
  exact measureReal_abs_le_of_fourth_moment_bound
    (memLp_tiledClockCompensated_four U ω θ start Φ hΦmeas hB N) hx
    (integral_tiledClockCompensated_fourth_le U ω θ start Φ hΦmeas hB N)


/-- Real completed holding defect of the actual corrected process.  Its sign
is the negative of the Dynkin occupation defect, so the continuous process is
skeleton minus this term minus its unfinished drift. -/
def correctedRealClockCompensated (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (N : ℕ) (z : QuenchedSpace) : ℝ :=
  rateTwoWeightedSum (Finset.range N)
    (fun k => (continuousCorrectedDrift i F ω start z.2 k).re) z.1

/-- The corrected real holding defect has the exact advertised fourth-moment
budget, with no separate bounded-observable premise beyond `F`. -/
lemma memLp_correctedRealClockCompensated_four (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (N : ℕ) :
    MemLp (correctedRealClockCompensated i F ω start N) 4
      (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  have hclock (k : ℕ) : MemLp (fun z : QuenchedSpace => rateTwoCenteredResidual (z.1 k)) 4 P := by
    have hmeasure : MeasurePreserving (fun z : QuenchedSpace => z.1 k) P (expMeasure (2 : ℝ)) :=
      (hasLaw_independentQuenched_gap ω start k).measurePreserving
        ((measurable_pi_apply k).comp measurable_fst)
    have h := memLp_rateTwoCenteredResidual_four.comp_measurePreserving hmeasure
    simpa only [Function.comp_def] using h
  have hweight (k : ℕ) : Measurable (fun z : QuenchedSpace =>
      (continuousCorrectedDrift i F ω start z.2 k).re) := by
    exact Complex.continuous_re.measurable.comp
      ((stronglyMeasurable_continuousCorrectedDrift i F ω start k).measurable.comp measurable_snd)
  have hweightInf (k : ℕ) : MemLp (fun z : QuenchedSpace =>
      (continuousCorrectedDrift i F ω start z.2 k).re) ∞ P := by
    apply MemLp.of_bound (hweight k).aestronglyMeasurable (1 + 8 * F.bound)
    exact ae_of_all _ (fun z => (Complex.abs_re_le_norm _).trans
      (norm_continuousCorrectedDrift_le i F ω start z.2 k))
  have hterm (k : ℕ) : MemLp (fun z : QuenchedSpace => rateTwoCenteredResidual (z.1 k) *
      (continuousCorrectedDrift i F ω start z.2 k).re) 4 P :=
    (hweightInf k).mul' (hclock k)
  unfold correctedRealClockCompensated rateTwoWeightedSum
  exact memLp_finsetSum (Finset.range N) (fun k _hk => hterm k)

/-- Uniform `N²(1+8‖F‖)⁴` control of the real holding defect on the original
quenched law; spatial drift correlations are integrated, not discarded. -/
theorem integral_correctedRealClockCompensated_fourth_le (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (N : ℕ) :
    (∫ z, (correctedRealClockCompensated i F ω start N z) ^ 4
      ∂independentQuenchedLaw ω start) ≤
        (9 / 16 : ℝ) * (N * (1 + 8 * F.bound) ^ 2) ^ 2 := by
  have hF : 0 ≤ F.bound :=
    (norm_nonneg (F.toFun (translate start ω))).trans (F.norm_le _)
  have hB0 : 0 ≤ 1 + 8 * F.bound := by linarith
  have hm := memLp_correctedRealClockCompensated_four i F ω start N
  have hint := integrable_pow_of_memLp_four hm (n := 4) (by omega)
  unfold correctedRealClockCompensated at hm hint ⊢
  unfold independentQuenchedLaw at hm hint ⊢
  rw [integral_prod_symm _ hint]
  calc
    _ ≤ ∫ _C : ℕ → Choice, (9 / 16 : ℝ) * (N * (1 + 8 * F.bound) ^ 2) ^ 2
        ∂skeletonLaw ω start := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ (fun C => integral_nonneg (fun g => by positivity))
      · exact integrable_const _
      · filter_upwards with C
        have hbound : ∀ k, ((continuousCorrectedDrift i F ω start C k).re) ^ 2 ≤
            (1 + 8 * F.bound) ^ 2 := by
          intro k
          have hk := (Complex.abs_re_le_norm (continuousCorrectedDrift i F ω start C k)).trans
            (norm_continuousCorrectedDrift_le i F ω start C k)
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB0).2 hk
        simpa only [Finset.card_range] using
          (integral_rateTwoWeightedSum_fourth_le_of_bound (Finset.range N)
            (fun k => (continuousCorrectedDrift i F ω start C k).re) hbound)
    _ = (9 / 16 : ℝ) * (N * (1 + 8 * F.bound) ^ 2) ^ 2 := by simp

/-- Actual tail bound for the real completed holding defect of the corrected
process, still at a deterministic completed count `N`. -/
theorem measureReal_correctedRealClockCompensated_abs_le (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (N : ℕ)
    {x : ℝ} (hx : 0 < x) :
    (independentQuenchedLaw ω start).real
      {z | x ≤ |correctedRealClockCompensated i F ω start N z|} ≤
        ((9 / 16 : ℝ) * (N * (1 + 8 * F.bound) ^ 2) ^ 2) / x ^ 4 := by
  exact measureReal_abs_le_of_fourth_moment_bound
    (memLp_correctedRealClockCompensated_four i F ω start N) hx
    (integral_correctedRealClockCompensated_fourth_le i F ω start N)

/-- **Exact real continuous-time bridge.**  The actual corrected path is its
real corrected skeleton minus the compensated exponential-holding defect and
minus the literal unfinished-current drift.  No random-count Freedman bound
is asserted by this identity. -/
theorem continuousCorrectedProcess_re_eq_skeleton_sub_compensated_sub_unfinished
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) (T : ℝ) (hg : GoodRateTwoGaps z.1) :
    (continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 T).re =
      correctedSkeletonRealCoordinate i F ω start ((realizedJumpClock z.1).count T) z.2 -
      correctedRealClockCompensated i F ω start ((realizedJumpClock z.1).count T) z -
      (((T - (realizedJumpClock z.1).holdingStart ((realizedJumpClock z.1).count T) : ℝ) : ℂ) *
        continuousCorrectedDrift i F ω start z.2 ((realizedJumpClock z.1).count T)).re := by
  have hclock := realizedJumpClock_of_good z.1 hg
  have hhold (k : ℕ) : (realizedJumpClock z.1).holdingTime k = z.1 k := by
    rw [hclock, goodJumpClock_holdingTime_eq_quenchedGap z hg k]
    rfl
  have hdefect :
      ((∑ k ∈ Finset.range ((realizedJumpClock z.1).count T),
        (((1 / 2 - (realizedJumpClock z.1).holdingTime k : ℝ) : ℂ) *
          continuousCorrectedDrift i F ω start z.2 k))).re =
        -correctedRealClockCompensated i F ω start ((realizedJumpClock z.1).count T) z := by
    simp_rw [hhold]
    unfold correctedRealClockCompensated rateTwoWeightedSum rateTwoCenteredResidual
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [continuousCorrectedProcess_eq_skeleton_add_occupationDefect]
  simp only [Complex.add_re, Complex.sub_re]
  rw [hdefect]
  rfl

end

end SquareIce.FullPlaneWalk.RealizedClockFourthOccupation
