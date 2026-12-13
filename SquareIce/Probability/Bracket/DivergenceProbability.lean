/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.Occupation.TiledQuenchedOccupationClock
import SquareIce.Probability.J1.Annealing

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Probability reduction for the bracket's divergence current

The signed cell residual is only one term in `(qbrack)`.  This module retains
the complementary arrow-weighted squared-field current on the literal changing
clock/choice trajectory.  Its continuous-time occupation is defined on the
same augmented environment and grid offset as the cell minimizer.

A terminal forward/backward-current second-moment estimate gives, by
Chebyshev's inequality, a tail at the source threshold `2^n * sCell n`.
Summability of `r^2 * sCell^6 / 2^n` therefore gives summable exceptional
probabilities.  The last theorem transports this statement to the physical
`a_T^2` normalization using precisely `paperDyadicNormalizationRatio`.

The actual second-moment estimate and its integrability are retained as
inputs.  No forward/backward martingale, supremum over time, quenched
selection, full `(qbrsum)`, normalized covariation limit or QIP is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- The original independent rate-two gap and outgoing-skeleton experiment as
one kernel on the augmented cell environment.  The grid offset is carried
along unchanged; it is not independently resampled along the trajectory. -/
noncomputable def tiledAugmentedQuenchedKernel (U : Rect) (start : Lattice) :
    Kernel (Environment × GridOffset U) QuenchedSpace :=
  (QuenchedJ1.quenchedClockSkeletonKernel start).comap Prod.fst measurable_fst

/-- The grid offset needed by the joint cell law is the existing uniform
probability law.  Naming this instance keeps the annealed construction
reproducible without opening a second classical namespace. -/
instance tiledDivergenceOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

instance tiledAugmentedQuenchedKernel_isMarkov (U : Rect) (start : Lattice) :
    IsMarkovKernel (tiledAugmentedQuenchedKernel U start) := by
  unfold tiledAugmentedQuenchedKernel
  infer_instance

@[simp] theorem tiledAugmentedQuenchedKernel_apply
    (U : Rect) (a : Environment × GridOffset U) (start : Lattice) :
    tiledAugmentedQuenchedKernel U start a = independentQuenchedLaw a.1 start := by
  rw [tiledAugmentedQuenchedKernel, Kernel.comap_apply,
    QuenchedJ1.quenchedClockSkeletonKernel_apply]

/-- Annealed law of the actual augmented initial state and its original
clock/choice path.  Conditionally on `(ω,θ)`, this is exactly
`independentQuenchedLaw ω start`. -/
noncomputable def tiledAugmentedQuenchedLaw (D : StationaryModel)
    (U : Rect) (start : Lattice) :
    Measure ((Environment × GridOffset U) × QuenchedSpace) :=
  (jointLaw D U) ⊗ₘ tiledAugmentedQuenchedKernel U start

instance tiledAugmentedQuenchedLaw_isProbability (D : StationaryModel)
    (U : Rect) (start : Lattice) :
    IsProbabilityMeasure (tiledAugmentedQuenchedLaw D U start) := by
  unfold tiledAugmentedQuenchedLaw
  infer_instance

/-- Occupation of the genuine arrow-weighted squared-field current divergence
on the changing augmented skeleton subordinated by the realized clock. -/
noncomputable def tiledQuenchedDivergenceCurrentIntegral
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ)
    (z : QuenchedSpace) : ℝ :=
  ∫ u, currentDivergenceData
    (fun i => tiledArrowWeightedSquare G U ν hν P i
      (tiledClockSkeletonState U a start
        ((realizedJumpClock z.1).count u, z.2))) 0
    ∂(volume.restrict (Set.Ioc 0 T))

/-- The arbitrary-real-observable clock theorem applies verbatim to this
current density on every finite interval. -/
theorem integrableOn_tiledQuenchedDivergenceCurrent
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (start : Lattice) (z : QuenchedSpace)
    {A B : ℝ} :
    IntegrableOn (fun u => currentDivergenceData
      (fun i => tiledArrowWeightedSquare G U ν hν P i
        (tiledClockSkeletonState U a start
          ((realizedJumpClock z.1).count u, z.2))) 0) (Set.Ioc A B) := by
  let Φ : Environment × GridOffset U → ℝ := fun b => currentDivergenceData
    (fun i => tiledArrowWeightedSquare G U ν hν P i b) 0
  exact integrableOn_realizedTiledSkeletonOccupation U a.1 a.2 start Φ z

/-- Completed holding intervals and the unfinished terminal holding interval
are retained exactly; the last cell is not silently dropped. -/
theorem tiledQuenchedDivergenceCurrentIntegral_eq_holdingSum
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (start : Lattice) (z : QuenchedSpace)
    {T : ℝ} (hT : 0 ≤ T) :
    tiledQuenchedDivergenceCurrentIntegral G U ν hν P a start T z =
      (∑ k ∈ Finset.range ((realizedJumpClock z.1).count T),
        (realizedJumpClock z.1).holdingTime k • currentDivergenceData
          (fun i => tiledArrowWeightedSquare G U ν hν P i
            (tiledClockSkeletonState U a start (k, z.2))) 0) +
      (T - (realizedJumpClock z.1).holdingStart ((realizedJumpClock z.1).count T)) •
        currentDivergenceData
          (fun i => tiledArrowWeightedSquare G U ν hν P i
            (tiledClockSkeletonState U a start
              ((realizedJumpClock z.1).count T, z.2))) 0 := by
  let Φ : Environment × GridOffset U → ℝ := fun b => currentDivergenceData
    (fun i => tiledArrowWeightedSquare G U ν hν P i b) 0
  exact integral_realizedTiledSkeletonOccupation_eq_holdingSum
    U a.1 a.2 start Φ z hT

/-- Chebyshev's inequality in the strict-threshold, real-measure form used by
the changing family.  No measurability of the level set is required. -/
theorem measureReal_abs_gt_le_integral_sq_div_sq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Integrable (fun z => f z ^ 2) μ) {x : ℝ} (hx : 0 < x) :
    μ.real {z | x < |f z|} ≤ (∫ z, f z ^ 2 ∂μ) / x ^ 2 := by
  have hsubset : {z | x < |f z|} ⊆ {z | x ^ 2 ≤ f z ^ 2} := by
    intro z hz
    change x < |f z| at hz
    change x ^ 2 ≤ f z ^ 2
    have hxabs : 0 ≤ |f z| := abs_nonneg _
    nlinarith [sq_abs (f z)]
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun z => f z ^ 2)
    (ae_of_all _ fun z => sq_nonneg (f z)) hf (x ^ 2)
  have hmain : x ^ 2 * μ.real {z | x < |f z|} ≤ ∫ z, f z ^ 2 ∂μ :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsubset) (sq_nonneg x)).trans hmark
  apply (le_div_iff₀ (sq_pos_of_pos hx)).2
  nlinarith

/-- **Dyadic source-scale current tail.**  The horizon in the second-moment
bound is `2^n*m`, while the source bracket threshold is exactly `2^n*sCell n`.
Thus the constant acquires one factor `m`, and the scalar summability input is
precisely `r_n^2*sCell_n^6/2^n`. -/
theorem summable_measureReal_dyadic_source_exception_of_secondMoment
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (I : ∀ n, Ω n → ℝ) (r sCell : ℕ → ℝ) (C m : ℝ)
    (hsCell : ∀ n, 0 < sCell n)
    (hInt : ∀ n, Integrable (fun z => I n z ^ 2) (P n))
    (hcur : ∀ n, (∫ z, I n z ^ 2 ∂P n) ≤
      C * ((2 : ℝ) ^ n * m) * r n ^ 2 * sCell n ^ 8)
    (hscale : Summable (fun n => r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n))
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n => (P n).real {z | ε < |I n z| / ((2 : ℝ) ^ n * sCell n)}) := by
  have hpoint (n : ℕ) :
      (P n).real {z | ε < |I n z| / ((2 : ℝ) ^ n * sCell n)} ≤
        (C * m / ε ^ 2) * (r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) := by
    have hx : 0 < ε * ((2 : ℝ) ^ n * sCell n) :=
      mul_pos hε (mul_pos (by positivity) (hsCell n))
    have hcheb := measureReal_abs_gt_le_integral_sq_div_sq
      (P n) (I n) (hInt n) hx
    have hevent : {z | ε < |I n z| / ((2 : ℝ) ^ n * sCell n)} =
        {z | ε * ((2 : ℝ) ^ n * sCell n) < |I n z|} := by
      ext z
      have hden : 0 < (2 : ℝ) ^ n * sCell n := mul_pos (by positivity) (hsCell n)
      change ε < |I n z| / ((2 : ℝ) ^ n * sCell n) ↔
        ε * ((2 : ℝ) ^ n * sCell n) < |I n z|
      exact lt_div_iff₀ hden
    rw [hevent]
    calc
      _ ≤ (∫ z, I n z ^ 2 ∂P n) /
          (ε * ((2 : ℝ) ^ n * sCell n)) ^ 2 := hcheb
      _ ≤ (C * ((2 : ℝ) ^ n * m) * r n ^ 2 * sCell n ^ 8) /
          (ε * ((2 : ℝ) ^ n * sCell n)) ^ 2 :=
        div_le_div_of_nonneg_right (hcur n) (sq_nonneg _)
      _ = (C * m / ε ^ 2) * (r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) := by
        have hε0 : ε ≠ 0 := hε.ne'
        have hT0 : (2 : ℝ) ^ n ≠ 0 := by positivity
        have hs0 : sCell n ≠ 0 := (hsCell n).ne'
        field_simp
  exact (hscale.mul_left (C * m / ε ^ 2)).of_nonneg_of_le
    (fun _ => measureReal_nonneg) hpoint

/-- **Physical-scale divergence-current exceptional probabilities on the
actual changing path.** us `q.1` supplies the initial augmented cell and `q.2`
the original clock/choice trajectory.  The occupation at index `n` uses
`G n`, `U n` and `P n`; no fixed-cell or newly sampled trajectory is inserted.

The sole analytic inputs are the terminal second-moment package and the scalar
series.  The source-to-physical comparison uses only `qtnorm`: eventually the
ratio is below two, hence a physical exception at threshold `ε` lies in the
source exception at threshold `ε/2`. -/
theorem summable_measureReal_tiledAnnealedDivergenceCurrent_exception_of_paperScale
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField) (U : ℕ → Rect)
    (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (P : ℕ → Datum2)
    (r sCell : ℕ → ℝ) (sbar : ℝ → ℝ) (C m : ℝ)
    (hsCell : ∀ n, 0 < sCell n)
    (hsbar : ∀ n, 0 < sbar (Real.sqrt ((2 : ℝ) ^ n)))
    (hqtnorm : Tendsto (paperDyadicNormalizationRatio sCell sbar) atTop (𝓝 1))
    (start : Lattice)
    (hInt : ∀ n, Integrable (fun q : (Environment × GridOffset (U n)) × QuenchedSpace =>
      (tiledQuenchedDivergenceCurrentIntegral (G n) (U n) (ν n) (hν n)
        (P n) q.1 start ((2 : ℝ) ^ n * m) q.2) ^ 2)
      (tiledAugmentedQuenchedLaw D (U n) start))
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
  let μ : ∀ n, Measure ((Environment × GridOffset (U n)) × QuenchedSpace) :=
    fun n => tiledAugmentedQuenchedLaw D (U n) start
  let I : ∀ n, ((Environment × GridOffset (U n)) × QuenchedSpace) → ℝ := fun n q =>
    tiledQuenchedDivergenceCurrentIntegral (G n) (U n) (ν n) (hν n)
      (P n) q.1 start ((2 : ℝ) ^ n * m) q.2
  have hsource : ∀ η : ℝ, 0 < η → Summable (fun n => (μ n).real
      {q | η < |I n q| / ((2 : ℝ) ^ n * sCell n)}) := by
    intro η hη
    exact summable_measureReal_dyadic_source_exception_of_secondMoment
      μ I r sCell C m hsCell hInt hcur hscale hη
  have ha : ∀ n, 0 < physicalDyadicSpatialScale sbar n := by
    intro n
    rw [physicalDyadicSpatialScale_eq]
    exact Real.sqrt_pos.2 (mul_pos (by positivity) (hsbar n))
  have hratio : ∀ n, 0 < paperDyadicNormalizationRatio sCell sbar n := by
    intro n
    unfold paperDyadicNormalizationRatio
    exact div_pos (mul_pos (by positivity) (hsCell n)) (pow_pos (ha n) 2)
  have hev : ∀ᶠ n in atTop, paperDyadicNormalizationRatio sCell sbar n < 2 :=
    hqtnorm.eventually_lt_const (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  apply (summable_nat_add_iff N).mp
  have hbase : Summable (fun n => (μ (n + N)).real
      {q | ε / 2 < |I (n + N) q| / ((2 : ℝ) ^ (n + N) * sCell (n + N))}) :=
    (summable_nat_add_iff N).2 (hsource (ε / 2) (by positivity))
  apply hbase.of_nonneg_of_le (fun _ => measureReal_nonneg)
  intro n
  apply measureReal_mono _ (measure_ne_top _ _)
  intro q hq
  change ε / 2 < |I (n + N) q| / ((2 : ℝ) ^ (n + N) * sCell (n + N))
  change ε < |I (n + N) q| / physicalDyadicSpatialScale sbar (n + N) ^ 2 at hq
  have hident : |I (n + N) q| / physicalDyadicSpatialScale sbar (n + N) ^ 2 =
      paperDyadicNormalizationRatio sCell sbar (n + N) *
        (|I (n + N) q| / ((2 : ℝ) ^ (n + N) * sCell (n + N))) := by
    unfold paperDyadicNormalizationRatio
    have hT0 : (2 : ℝ) ^ (n + N) ≠ 0 := by positivity
    have hs0 : sCell (n + N) ≠ 0 := (hsCell (n + N)).ne'
    have ha0 : physicalDyadicSpatialScale sbar (n + N) ≠ 0 := (ha (n + N)).ne'
    field_simp
  have hy0 : 0 ≤ |I (n + N) q| / ((2 : ℝ) ^ (n + N) * sCell (n + N)) :=
    div_nonneg (abs_nonneg _) (mul_pos (by positivity) (hsCell (n + N))).le
  have hsmall := hN (n + N) (by omega)
  rw [hident] at hq
  have hdouble : ε < 2 * (|I (n + N) q| /
      ((2 : ℝ) ^ (n + N) * sCell (n + N))) := by
    apply hq.trans_le
    exact mul_le_mul_of_nonneg_right hsmall.le hy0
  exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by nlinarith)

end

end SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
