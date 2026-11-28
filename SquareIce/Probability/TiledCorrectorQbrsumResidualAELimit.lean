/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorQbrsumResidualProbability

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Almost-sure convergence of the normalized cell-bracket residual

The first Borel--Cantelli lemma upgrades the summable exceptional-probability
estimate of `TiledCorrectorQbrsumResidualProbability` to an almost-sure limit.
No measurability of the exceptional events is needed: the lemma is applied to
the outer measure.  The final theorem uses the literal quenched square-ice
clock/choice path and the physical dyadic normalization from the paper's
`(qbrsum)` cell-residual estimate.  It does not address the divergence-current
or centered-`d_r` contributions, or any of the three corrected-bracket limits.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorQbrsumResidualAELimit

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumResidualProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- A summable exceptional-probability estimate at every fixed positive
threshold gives almost-sure convergence to zero.  Measurability of `f` or of
its level sets is not required.  The finite-measure assumption converts the
real-valued summability hypothesis to the ENNReal sum needed by the first
Borel--Cantelli lemma. -/
theorem ae_tendsto_zero_of_summable_measureReal_exception
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (f : ℕ → Ω → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → Summable (fun n => P.real {z | ε < |f n z|})) :
    ∀ᵐ z ∂P, Tendsto (fun n => f n z) atTop (𝓝 0) := by
  have hb : ∀ k : ℕ, ∀ᵐ z ∂P, ∀ᶠ n in atTop,
      |f n z| ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    let sets : ℕ → Set Ω := fun n => {z | 1 / ((k : ℝ) + 1) < |f n z|}
    have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hsum : Summable (fun n => P.real (sets n)) := by
      simpa only [sets] using h (1 / ((k : ℝ) + 1)) hk
    let p : ℕ → ℝ≥0 := fun n => (P (sets n)).toNNReal
    have hp : Summable (fun n => (p n : ℝ)) := by
      simpa only [p, ENNReal.coe_toNNReal_eq_toReal, measureReal_def] using hsum
    have hpcoe : (fun n => (p n : ℝ≥0∞)) = (fun n => P (sets n)) := by
      funext n
      exact ENNReal.coe_toNNReal (measure_ne_top _ _)
    have hfinite : (∑' n, P (sets n)) ≠ ∞ := by
      rw [← hpcoe]
      exact ENNReal.tsum_coe_ne_top_iff_summable_coe.2 hp
    filter_upwards [ae_eventually_notMem hfinite] with z hz
    filter_upwards [hz] with n hn
    simpa only [sets, Set.mem_ofPred_eq, not_lt] using hn
  have hall : ∀ᵐ z ∂P, ∀ k : ℕ, ∀ᶠ n in atTop,
      |f n z| ≤ 1 / ((k : ℝ) + 1) := ae_all_iff.2 hb
  filter_upwards [hall] with z hz
  rw [tendsto_zero_iff_abs_tendsto_zero]
  change Tendsto (fun n => |f n z|) atTop (𝓝 0)
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hz k)
  refine ⟨N, fun n hn => ?_⟩
  have hlt : |f n z| < ε := (hN n hn).trans_lt (by simpa using hk)
  simpa only [Real.dist_eq, sub_zero, abs_abs] using hlt

/-- **Almost-sure paper-scale cell-residual limit.**  On the actual
quenched square-ice path, the signed changing-cell bracket residual,
normalized by the square of the physical dyadic spatial amplitude, tends to
zero almost surely.  The remaining occupation budgets, bad-event tail,
`qsize` and `qtnorm` inputs are exactly those of the summable-exception
theorem; none is constructed here. -/
theorem ae_tendsto_tiledQuenchedCellBracketError_div_paperScale_sq
    (G : ℕ → FiniteRangeFaceField) (U : ℕ → Rect) (ν : ℕ → ℝ)
    (hν : ∀ n, 0 < ν n) (S : ℕ → Datum2)
    (sCell : ℕ → ℝ) (sbar : ℝ → ℝ) (ω : Environment)
    (θ : ∀ n, GridOffset (U n)) (start : Lattice) (good : ℕ → Set QuenchedSpace)
    (C δ radiusC m Cbad : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hradiusC : 0 < radiusC) (hm : 0 < m) (hCbad : 0 ≤ Cbad)
    (hsCell : ∀ n, 0 < sCell n)
    (hsbar : ∀ n, 0 < sbar (Real.sqrt ((2 : ℝ) ^ n)))
    (hqtnorm : Tendsto (paperDyadicNormalizationRatio sCell sbar) atTop (𝓝 1))
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2)
    (hgood : ∀ n z, z ∈ good n →
      TiledQuenchedGoodOccupation (G n) (U n) (ν n) (hν n) (S n)
        ω (θ n) start ((2 : ℝ) ^ n * m) (sCell n) C δ z)
    (hbadBound : ∀ n, (independentQuenchedLaw ω start).real (good n)ᶜ ≤
      Cbad * (sCell n ^ 12)⁻¹) :
    ∀ᵐ z ∂independentQuenchedLaw ω start,
      Tendsto (fun n => tiledQuenchedCellBracketErrorIntegral
        (G n) (U n) (ν n) (hν n) (S n) ω (θ n) start
          ((2 : ℝ) ^ n * m) z / physicalDyadicSpatialScale sbar n ^ 2)
        atTop (𝓝 0) := by
  apply ae_tendsto_zero_of_summable_measureReal_exception
  intro ε hε
  have hsum := summable_measureReal_tiledQuenchedCellBracketError_exception_of_paperScale
    G U ν hν S sCell sbar ω θ start good C δ radiusC m Cbad hC hδ hradiusC
    hm hCbad hsCell hsbar hqtnorm hqsize hgood hbadBound hε
  simpa only [abs_div, abs_pow, sq_abs] using hsum

end

end SquareIce.FullPlaneWalk.TiledCorrectorQbrsumResidualAELimit
