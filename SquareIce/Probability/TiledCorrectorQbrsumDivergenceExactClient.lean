/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.TiledCorrectorQbrsumDivergenceExact

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Changing-square client of the exact divergence-current tail

The cell side is `n+1`, so this tests a genuinely changing family of square
cells. The physical and cell amplitudes are fixed at four in this numerical
scale client, making `qtnorm` an exact identity; polynomial-geometric
summability proves the radius series. The stationary model and finite-range
field family are not replaced by finite surrogate fields: they remain
arbitrary, subject only to the theorem's uniform bound one.

This is a scale/instantiation check of the exact terminal-current assembly,
not an intended small-mass cutoff family or a proof of the remaining
statistical scale hypotheses for square ice.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceExactClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceExact
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection.GridTranspose

/-- Constant amplitude four satisfies the literal dyadic `qtnorm` identity. -/
theorem constantFour_qtnorm :
    Tendsto (paperDyadicNormalizationRatio (fun _ => 4) (fun _ => 4))
      atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [] with n
  rw [paperDyadicNormalizationRatio_eq _ _ (fun _ => by norm_num) n]
  norm_num

/-- The linearly growing square radii retain the exact scalar scale series at
constant cell amplitude four. -/
theorem linearRadius_constantFour_summable :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * 4 ^ 6 / (2 : ℝ) ^ n) := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h0 := summable_geometric_of_norm_lt_one hr
  have hsum := ((h2.add (h1.mul_left 2)).add h0).mul_left (4 ^ 6)
  apply hsum.congr
  intro n
  simp only [Nat.cast_add, Nat.cast_one, pow_one, div_eq_mul_inv, ← inv_pow]
  ring

/-- **Native changing-square instantiation.** Every actual uniformly bounded
finite-range field family on every stationary model has summable physical-
scale annealed divergence-current exceptional probabilities at the stated
positive mass and diagnostic constant amplitudes. -/
theorem summable_divergenceCurrent_linearRadius_constantFour
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (hG : ∀ n (ω : Environment) (x : Lattice), |(G n).data.toFun ω x| ≤ 1)
    (start : Lattice) {m : ℝ} (hm : 0 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n =>
      (tiledAugmentedQuenchedLaw D (squareRect (n + 1) (by omega)) start).real
        {q | ε < |tiledQuenchedDivergenceCurrentIntegral
          (G n) (squareRect (n + 1) (by omega)) 1 one_pos
          (coordinateDatum 0 ((4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)))
          q.1 start ((2 : ℝ) ^ n * m) q.2| /
            physicalDyadicSpatialScale (fun _ => 4) n ^ 2}) := by
  apply summable_measureReal_tiledAnnealedDivergenceCurrent_exception_coordinateDatum_exact
    D G (fun n => n + 1) (fun _ => by omega) (fun _ => 1) (fun _ => one_pos)
    0 (fun _ => 4) 1 hG (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => 4) (fun _ => by norm_num) constantFour_qtnorm start hm
    linearRadius_constantFour_summable hε

end

end SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceExactClient
