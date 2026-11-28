/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorQbrsumDivergenceProbability
import SquareIce.Probability.ContinuousCorrectedNaturalFiltration

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Terminal integrability of the divergence current

The finite-range joint-field bounds make the arrow-weighted current density
bounded on every augmented tile.  On the original realized clock/choice path,
its terminal occupation is therefore bounded deterministically on every finite
horizon.  The holding-sum formula also gives joint measurability, including the
unfinished terminal holding interval.  Consequently the square of the terminal
current is integrable under every finite measure on the augmented path space.

The bound proved here is quadratic in the horizon.  It does not prove the
linear-horizon `qcur` second-moment estimate, its constant, or any normalized
covariation limit.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- The literal arrow-weighted divergence density is jointly measurable on the
augmented environment/offset space. -/
theorem measurable_tiledDivergenceCurrentDensity
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Measurable (fun a => currentDivergenceData
      (fun i => tiledArrowWeightedSquare G U ν hν P i a) 0) := by
  have hm (i : Axis) (x : Lattice) : Measurable (fun a =>
      tiledArrowWeightedSquare G U ν hν P i a x) := by
    unfold tiledArrowWeightedSquare
    have harrow : Measurable (fun a : Environment × GridOffset U =>
        (arrow i a.1 x : ℝ)) :=
      (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        ((measurable_arrow i x).comp measurable_fst)
    exact harrow.mul
      ((measurable_tiledMinimizingValue_apply G U ν hν P i x).pow_const (2 : ℕ))
  exact ((hm 0 (0 - step 0)).sub (hm 0 0)).add ((hm 1 (0 - step 1)).sub (hm 1 0))

/-- The same density has an explicit finite, nonnegative uniform bound.  The
four terms are precisely the backward and forward bonds in the two axes. -/
theorem exists_tiledDivergenceCurrentDensity_bound
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a, ‖currentDivergenceData
      (fun i => tiledArrowWeightedSquare G U ν hν P i a) 0‖ ≤ B := by
  let A : Axis → Lattice → ℝ := fun i x =>
    Classical.choose (exists_tiledMinimizingValue_bound G U ν hν P i x)
  have hA (i : Axis) (x : Lattice) (a : Environment × GridOffset U) :
      ‖tiledMinimizingValue G U ν hν P i a x‖ ≤ A i x :=
    Classical.choose_spec (exists_tiledMinimizingValue_bound G U ν hν P i x) a
  let B : ℝ := ∑ i : Axis, ((A i (0 - step i)) ^ 2 + (A i 0) ^ 2)
  have hB0 : 0 ≤ B := by
    dsimp [B]
    positivity
  have hsquare {y C : ℝ} (hy : ‖y‖ ≤ C) : y ^ 2 ≤ C ^ 2 := by
    have hC : 0 ≤ C := (norm_nonneg y).trans hy
    have hya : |y| ≤ C := by simpa only [Real.norm_eq_abs] using hy
    have hs := (sq_le_sq₀ (abs_nonneg y) hC).2 hya
    simpa only [sq_abs] using hs
  have hbond (i : Axis) (x : Lattice) (a : Environment × GridOffset U) :
      ‖tiledArrowWeightedSquare G U ν hν P i a x‖ ≤ (A i x) ^ 2 := by
    have harrow : ‖(arrow i a.1 x : ℝ)‖ = 1 := by
      rcases arrow_pm i a.1 x with h | h <;> simp [h]
    unfold tiledArrowWeightedSquare
    rw [norm_mul, harrow, one_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hsquare (hA i x a)
  refine ⟨B, hB0, fun a => ?_⟩
  unfold currentDivergenceData
  calc
    _ ≤ ‖tiledArrowWeightedSquare G U ν hν P 0 a (0 - step 0) -
          tiledArrowWeightedSquare G U ν hν P 0 a 0‖ +
        ‖tiledArrowWeightedSquare G U ν hν P 1 a (0 - step 1) -
          tiledArrowWeightedSquare G U ν hν P 1 a 0‖ := norm_add_le _ _
    _ ≤ (‖tiledArrowWeightedSquare G U ν hν P 0 a (0 - step 0)‖ +
          ‖tiledArrowWeightedSquare G U ν hν P 0 a 0‖) +
        (‖tiledArrowWeightedSquare G U ν hν P 1 a (0 - step 1)‖ +
          ‖tiledArrowWeightedSquare G U ν hν P 1 a 0‖) :=
      add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ ≤ ((A 0 (0 - step 0)) ^ 2 + (A 0 0) ^ 2) +
        ((A 1 (0 - step 1)) ^ 2 + (A 1 0) ^ 2) :=
      add_le_add (add_le_add (hbond 0 _ a) (hbond 0 _ a))
        (add_le_add (hbond 1 _ a) (hbond 1 _ a))
    _ = B := by simp only [B, Fin.sum_univ_two]

/-- Terminal occupation is jointly measurable in the initial augmented cell
and the original clock/choice path.  The proof stratifies only the count; the
state values remain those of the unchanged prefix-dependent trajectory. -/
theorem measurable_tiledQuenchedDivergenceCurrentIntegral
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (start : Lattice) (T : ℝ) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      tiledQuenchedDivergenceCurrentIntegral G U ν hν P q.1 start T q.2) := by
  let Φ : Environment × GridOffset U → ℝ := fun a => currentDivergenceData
    (fun i => tiledArrowWeightedSquare G U ν hν P i a) 0
  have hΦ : Measurable Φ := measurable_tiledDivergenceCurrentDensity G U ν hν P
  by_cases hT : 0 ≤ T
  · have hval (k : ℕ) : Measurable (fun q :
        (Environment × GridOffset U) × QuenchedSpace =>
        Φ (tiledSkeletonState U q.1 start q.2.2 k)) := by
      have hpair : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
          (q.1, q.2.2)) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
      exact hΦ.comp ((measurable_tiledSkeletonState_uncurry U start k).comp hpair)
    have hhold (k : ℕ) : Measurable (fun q :
        (Environment × GridOffset U) × QuenchedSpace =>
        (realizedJumpClock q.2.1).holdingTime k) := by
      exact (measurable_realizedHoldingTime k).comp (measurable_fst.comp measurable_snd)
    have hcount : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        (realizedJumpClock q.2.1).count T) := by
      have hc : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
          ClockBridge.realizedCount q.2.1 (Real.toNNReal T)) :=
        (measurable_realizedCount (Real.toNNReal T)).comp
          (measurable_fst.comp measurable_snd)
      rw [show (fun q : (Environment × GridOffset U) × QuenchedSpace =>
          (realizedJumpClock q.2.1).count T) =
          (fun q => ClockBridge.realizedCount q.2.1 (Real.toNNReal T)) by
        funext q
        exact ClockBridge.realizedRealCount_eq_toNNReal q.2.1 T]
      exact hc
    let Y : ((Environment × GridOffset U) × QuenchedSpace) × ℕ → ℝ := fun qn =>
      (∑ k ∈ Finset.range qn.2,
        (realizedJumpClock qn.1.2.1).holdingTime k •
          Φ (tiledSkeletonState U qn.1.1 start qn.1.2.2 k)) +
      (T - ∑ k ∈ Finset.range qn.2,
        (realizedJumpClock qn.1.2.1).holdingTime k) •
        Φ (tiledSkeletonState U qn.1.1 start qn.1.2.2 qn.2)
    have hY : Measurable Y := by
      apply measurable_from_prod_countable_left
      intro n
      have hsum : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
          ∑ k ∈ Finset.range n, (realizedJumpClock q.2.1).holdingTime k •
            Φ (tiledSkeletonState U q.1 start q.2.2 k)) := by
        apply Finset.measurable_sum
        intro k _hk
        exact (hhold k).smul (hval k)
      have htimes : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
          ∑ k ∈ Finset.range n, (realizedJumpClock q.2.1).holdingTime k) := by
        apply Finset.measurable_sum
        intro k _hk
        exact hhold k
      exact hsum.add ((measurable_const.sub htimes).smul (hval n))
    have hcomp := hY.comp (measurable_id.prodMk hcount)
    rw [show (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        tiledQuenchedDivergenceCurrentIntegral G U ν hν P q.1 start T q.2) =
        (fun q => Y (q, (realizedJumpClock q.2.1).count T)) by
      funext q
      rw [tiledQuenchedDivergenceCurrentIntegral_eq_holdingSum
        G U ν hν P q.1 start q.2 hT]
      rw [jumpClock_holdingStart_eq_sum_holdingTime]
      rfl]
    exact hcomp
  · have hset : Set.Ioc 0 T = ∅ := Set.Ioc_eq_empty_of_le (le_of_lt (lt_of_not_ge hT))
    simp only [tiledQuenchedDivergenceCurrentIntegral, hset, Measure.restrict_empty,
      integral_zero_measure]
    exact measurable_const

/-- Bounded density gives a deterministic bound on the original terminal
current.  The unfinished holding interval is included on the left. -/
theorem norm_tiledQuenchedDivergenceCurrentIntegral_le
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ) (z : QuenchedSpace)
    {B : ℝ}
    (hB : ∀ b, ‖currentDivergenceData
      (fun i => tiledArrowWeightedSquare G U ν hν P i b) 0‖ ≤ B) :
    ‖tiledQuenchedDivergenceCurrentIntegral G U ν hν P a start T z‖ ≤
      B * max T 0 := by
  unfold tiledQuenchedDivergenceCurrentIntegral
  calc
    _ ≤ B * volume.real (Set.Ioc 0 T) :=
      norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top (fun u _hu => hB _)
    _ = B * max T 0 := by rw [Real.volume_real_Ioc, sub_zero]

/-- The terminal square is integrable under every finite measure on the actual
augmented path space, with no sign or magnitude assumption on the horizon. -/
theorem integrable_tiledQuenchedDivergenceCurrentIntegral_sq
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (start : Lattice) (T : ℝ)
    {μ : Measure ((Environment × GridOffset U) × QuenchedSpace)} [IsFiniteMeasure μ] :
    Integrable (fun q => (tiledQuenchedDivergenceCurrentIntegral
      G U ν hν P q.1 start T q.2) ^ 2) μ := by
  obtain ⟨B, hB0, hB⟩ := exists_tiledDivergenceCurrentDensity_bound G U ν hν P
  have hmeas := (measurable_tiledQuenchedDivergenceCurrentIntegral
    G U ν hν P start T).pow_const (2 : ℕ)
  apply Integrable.of_bound hmeas.aestronglyMeasurable ((B * max T 0) ^ 2)
  filter_upwards [] with q
  have hq : |tiledQuenchedDivergenceCurrentIntegral G U ν hν P q.1 start T q.2| ≤
      B * max T 0 := by
    simpa only [Real.norm_eq_abs] using
      norm_tiledQuenchedDivergenceCurrentIntegral_le G U ν hν P q.1 start T q.2 hB
  have hprod : 0 ≤ B * max T 0 := mul_nonneg hB0 (le_max_right _ _)
  have hs := (sq_le_sq₀ (abs_nonneg _) hprod).2 hq
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs] using hs


/-- The resulting second moment has a fully explicit deterministic quadratic
horizon bound.  This is not the separate linear-horizon `qcur` estimate. -/
theorem integral_tiledQuenchedDivergenceCurrentIntegral_sq_le
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (start : Lattice) (T : ℝ)
    {μ : Measure ((Environment × GridOffset U) × QuenchedSpace)}
    [IsProbabilityMeasure μ] {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ b, ‖currentDivergenceData
      (fun i => tiledArrowWeightedSquare G U ν hν P i b) 0‖ ≤ B) :
    (∫ q, (tiledQuenchedDivergenceCurrentIntegral
      G U ν hν P q.1 start T q.2) ^ 2 ∂μ) ≤ (B * max T 0) ^ 2 := by
  have hInt := integrable_tiledQuenchedDivergenceCurrentIntegral_sq
    G U ν hν P start T (μ := μ)
  have hpoint (q : (Environment × GridOffset U) × QuenchedSpace) :
      (tiledQuenchedDivergenceCurrentIntegral
        G U ν hν P q.1 start T q.2) ^ 2 ≤ (B * max T 0) ^ 2 := by
    have hq : |tiledQuenchedDivergenceCurrentIntegral
        G U ν hν P q.1 start T q.2| ≤ B * max T 0 := by
      simpa only [Real.norm_eq_abs] using
        norm_tiledQuenchedDivergenceCurrentIntegral_le G U ν hν P q.1 start T q.2 hB
    have hprod : 0 ≤ B * max T 0 := mul_nonneg hB0 (le_max_right _ _)
    have hs := (sq_le_sq₀ (abs_nonneg _) hprod).2 hq
    simpa only [sq_abs] using hs
  calc
    _ ≤ ∫ _q : (Environment × GridOffset U) × QuenchedSpace,
        (B * max T 0) ^ 2 ∂μ :=
      integral_mono hInt (integrable_const _) hpoint
    _ = (B * max T 0) ^ 2 := by simp

/-- The terminal square-integrability premise of the changing dyadic family is
now proved on every original augmented path law. -/
theorem integrable_dyadic_tiledQuenchedDivergenceCurrentIntegral_sq
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField) (U : ℕ → Rect)
    (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (P : ℕ → Datum2)
    (start : Lattice) (m : ℝ) :
    ∀ n, Integrable (fun q : (Environment × GridOffset (U n)) × QuenchedSpace =>
      (tiledQuenchedDivergenceCurrentIntegral (G n) (U n) (ν n) (hν n)
        (P n) q.1 start ((2 : ℝ) ^ n * m) q.2) ^ 2)
      (tiledAugmentedQuenchedLaw D (U n) start) := by
  intro n
  exact integrable_tiledQuenchedDivergenceCurrentIntegral_sq
    (G n) (U n) (ν n) (hν n) (P n) start ((2 : ℝ) ^ n * m)

/-- Physical-scale divergence-current tails with terminal integrability
supplied by the pathwise proof above.  The linear-horizon second-moment
estimate `hcur`, scalar summability, normalization limit, and all their
original quantifiers remain explicit inputs. -/
theorem summable_measureReal_tiledAnnealedDivergenceCurrent_exception_of_paperScale_terminalIntegrable
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField) (U : ℕ → Rect)
    (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (P : ℕ → Datum2)
    (r sCell : ℕ → ℝ) (sbar : ℝ → ℝ) (C m : ℝ)
    (hsCell : ∀ n, 0 < sCell n)
    (hsbar : ∀ n, 0 < sbar (Real.sqrt ((2 : ℝ) ^ n)))
    (hqtnorm : Tendsto (paperDyadicNormalizationRatio sCell sbar) atTop (𝓝 1))
    (start : Lattice)
    (hcur : ∀ n, (∫ q : (Environment × GridOffset (U n)) × QuenchedSpace,
      (tiledQuenchedDivergenceCurrentIntegral (G n) (U n) (ν n) (hν n)
        (P n) q.1 start ((2 : ℝ) ^ n * m) q.2) ^ 2
      ∂tiledAugmentedQuenchedLaw D (U n) start) ≤
        C * ((2 : ℝ) ^ n * m) * r n ^ 2 * sCell n ^ 8)
    (hscale : Summable (fun n => r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n))
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n => (tiledAugmentedQuenchedLaw D (U n) start).real
      {q | ε < |tiledQuenchedDivergenceCurrentIntegral
        (G n) (U n) (ν n) (hν n) (P n) q.1 start ((2 : ℝ) ^ n * m) q.2| /
          physicalDyadicSpatialScale sbar n ^ 2}) := by
  exact summable_measureReal_tiledAnnealedDivergenceCurrent_exception_of_paperScale
    D G U ν hν P r sCell sbar C m hsCell hsbar hqtnorm start
    (integrable_dyadic_tiledQuenchedDivergenceCurrentIntegral_sq
      D G U ν hν P start m) hcur hscale hε

end
end SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
