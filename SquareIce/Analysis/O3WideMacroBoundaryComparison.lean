/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3WideCorrectorGluing

set_option maxHeartbeats 800000
set_option autoImplicit false
set_option warningAsError true

/-!
# Exact macro/tile boundary comparison for wide correctors

The boundary-weighted glue of the tile/global stream discrepancies is zero.
Consequently their cross term against the restriction of *every* global field
vanishes after summation with the exact tile masses. In particular, the
weighted sum of the local residual squares is the global residual square plus
the boundary defect; there is no Cauchy--Schwarz cross term to estimate.

The last part turns the usual boundary-moment input into the two errors in the
manuscript and absorbs them into `log s / (ν * s)`. The wide-window argument
is explicit: `log s ≤ 2 * sqrt s`, so `s ≥ max 3 (24 / c)` and
`c * s^(3/2) ≤ log r` imply `s^12 ≤ r`.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation
open CellGrid.Rect

noncomputable section

variable (N r : ℕ) (hN : 0 < N) (hr : 0 < r)

/-- The complete area-weighted tile/global stream discrepancy. The two terms
in every norm have the same orientation as the local residual minus the
restricted global residual. -/
def tileStreamBoundaryDefect
    (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr)) : ℝ :=
  ∑ q : Fin N × Fin N, tileMass N r hN hr *
    ‖streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
        (restrictTileEdge N r hN hr q F) -
      restrictTileEdge N r hN hr q
        (streamOperator (largeSquare N r hN hr) g F)‖ ^ 2

/-- The exact weighted glue of all tile/global stream discrepancies vanishes.
This uses `tileWeightedGlue_stream`, including all boundary plaquettes. -/
theorem tileWeightedGlue_stream_discrepancy
    (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr)) :
    tileWeightedGlue N r hN hr (fun q =>
      streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
          (restrictTileEdge N r hN hr q F) -
        restrictTileEdge N r hN hr q
          (streamOperator (largeSquare N r hN hr) g F)) = 0 := by
  rw [tileWeightedGlue_sub, tileWeightedGlue_stream, tileWeightedGlue_restrict,
    sub_self]

/-- Exact weighted residual-square transport. The mixed term is zero because
it is the pairing of the zero discrepancy glue with the global residual. -/
theorem sum_tileStream_residual_sq
    (g : Face (largeSquare N r hN hr) → ℝ)
    (F J : EdgeField (largeSquare N r hN hr)) :
    (∑ q : Fin N × Fin N, tileMass N r hN hr *
      ‖restrictTileEdge N r hN hr q J -
        streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
          (restrictTileEdge N r hN hr q F)‖ ^ 2) =
      ‖J - streamOperator (largeSquare N r hN hr) g F‖ ^ 2 +
        tileStreamBoundaryDefect N r hN hr g F := by
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let R : (Fin N × Fin N) → EdgeField Q := fun q =>
    streamOperator Q (restrictTileFace N r hN hr q g)
        (restrictTileEdge N r hN hr q F) -
      restrictTileEdge N r hN hr q (streamOperator U g F)
  let Z : (Fin N × Fin N) → EdgeField Q := fun q =>
    restrictTileEdge N r hN hr q (J - streamOperator U g F)
  have hg : tileWeightedGlue N r hN hr R = 0 := by
    exact tileWeightedGlue_stream_discrepancy N r hN hr g F
  have hcross := inner_tileWeightedGlue N r hN hr R
    (J - streamOperator U g F)
  rw [hg, inner_zero_left] at hcross
  have hcross' : (∑ q : Fin N × Fin N, tileMass N r hN hr *
      inner ℝ (Z q) (R q)) = 0 := by
    calc
      _ = ∑ q : Fin N × Fin N, tileMass N r hN hr * inner ℝ (R q) (Z q) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [real_inner_comm]
      _ = 0 := hcross.symm
  have hlocal (q : Fin N × Fin N) :
      restrictTileEdge N r hN hr q J -
          streamOperator Q (restrictTileFace N r hN hr q g)
            (restrictTileEdge N r hN hr q F) = Z q - R q := by
    funext e
    dsimp [Z, R, restrictTileEdge, U, Q]
    change J (tileEdge N r hN hr q e) -
        streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
          (restrictTileEdge N r hN hr q F) e =
      (J (tileEdge N r hN hr q e) -
        streamOperator (largeSquare N r hN hr) g F (tileEdge N r hN hr q e)) -
      (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
          (restrictTileEdge N r hN hr q F) e -
        streamOperator (largeSquare N r hN hr) g F (tileEdge N r hN hr q e))
    ring
  have hexpand :
      (∑ q : Fin N × Fin N, tileMass N r hN hr *
        ‖restrictTileEdge N r hN hr q J -
          streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
            (restrictTileEdge N r hN hr q F)‖ ^ 2) =
      ∑ q : Fin N × Fin N, tileMass N r hN hr *
        (‖Z q‖ ^ 2 - 2 * inner ℝ (Z q) (R q) + ‖R q‖ ^ 2) := by
    apply Finset.sum_congr rfl
    intro q _
    rw [hlocal q, norm_sub_sq_real]
  rw [hexpand]
  have hsum :
      (∑ q : Fin N × Fin N, tileMass N r hN hr *
        (‖Z q‖ ^ 2 - 2 * inner ℝ (Z q) (R q) + ‖R q‖ ^ 2)) =
      (∑ q : Fin N × Fin N, tileMass N r hN hr * ‖Z q‖ ^ 2) -
        2 * (∑ q : Fin N × Fin N, tileMass N r hN hr *
          inner ℝ (Z q) (R q)) +
        ∑ q : Fin N × Fin N, tileMass N r hN hr * ‖R q‖ ^ 2 := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring
  rw [hsum, hcross']
  have hZ := sum_tileNormSq N r hN hr (J - streamOperator U g F)
  change (∑ q : Fin N × Fin N, tileMass N r hN hr * ‖Z q‖ ^ 2) - 2 * 0 +
      (∑ q : Fin N × Fin N, tileMass N r hN hr * ‖R q‖ ^ 2) = _
  rw [hZ]
  dsimp [tileStreamBoundaryDefect, R]
  ring

/-- The boundary defect is nonnegative with its exact weights. -/
theorem tileStreamBoundaryDefect_nonneg
    (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr)) :
    0 ≤ tileStreamBoundaryDefect N r hN hr g F := by
  unfold tileStreamBoundaryDefect
  apply Finset.sum_nonneg
  intro q _
  exact mul_nonneg (tileMass_nonneg N r hN hr) (sq_nonneg _)

/-- Exact macro/tile stream-energy comparison at scale `s`. All tile masses,
primal restrictions, dual restrictions, and boundary errors are retained. -/
theorem sum_tile_streamEnergy_eq_global_add_boundary
    (g : Face (largeSquare N r hN hr) → ℝ)
    (F J : EdgeField (largeSquare N r hN hr)) (s : ℝ) :
    (∑ q : Fin N × Fin N, tileMass N r hN hr *
      streamEnergy s (streamOperator (smallSquare r hr)
        (restrictTileFace N r hN hr q g))
        (FiniteCell.pair (restrictTileEdge N r hN hr q F)
          (restrictTileEdge N r hN hr q J))) =
      streamEnergy s (streamOperator (largeSquare N r hN hr) g)
        (FiniteCell.pair F J) + s⁻¹ * tileStreamBoundaryDefect N r hN hr g F := by
  have hF := sum_tileNormSq N r hN hr F
  have hR := sum_tileStream_residual_sq N r hN hr g F J
  change (∑ q : Fin N × Fin N, tileMass N r hN hr *
      (s * ‖restrictTileEdge N r hN hr q F‖ ^ 2 + s⁻¹ *
        ‖restrictTileEdge N r hN hr q J -
          streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
            (restrictTileEdge N r hN hr q F)‖ ^ 2)) = _
  calc
    _ = ∑ q : Fin N × Fin N,
        (s * (tileMass N r hN hr * ‖restrictTileEdge N r hN hr q F‖ ^ 2) +
        s⁻¹ * (tileMass N r hN hr *
          ‖restrictTileEdge N r hN hr q J -
            streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
              (restrictTileEdge N r hN hr q F)‖ ^ 2)) := by
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = s * (∑ q : Fin N × Fin N, tileMass N r hN hr *
          ‖restrictTileEdge N r hN hr q F‖ ^ 2) +
        s⁻¹ * (∑ q : Fin N × Fin N, tileMass N r hN hr *
          ‖restrictTileEdge N r hN hr q J -
            streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
              (restrictTileEdge N r hN hr q F)‖ ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = _ := by
      rw [hF, hR]
      change s * ‖F‖ ^ 2 + s⁻¹ *
        (‖J - streamOperator (largeSquare N r hN hr) g F‖ ^ 2 +
          tileStreamBoundaryDefect N r hN hr g F) =
        s * ‖F‖ ^ 2 + s⁻¹ * ‖J - streamOperator (largeSquare N r hN hr) g F‖ ^ 2 +
          s⁻¹ * tileStreamBoundaryDefect N r hN hr g F
      ring

end

/-- The elementary logarithm bound used for the explicit wide-window
threshold. -/
theorem macro_log_le_two_sqrt {s : ℝ} (hs : 0 < s) :
    Real.log s ≤ 2 * Real.sqrt s := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hs)
  rw [Real.log_sqrt hs.le] at h
  linarith

/-- The actual wide-window hypothesis implies the polynomial enclosure
`12 * log s ≤ log r`. No desired error absorption is assumed. -/
theorem macro_twelve_log_le_log_of_wide
    {c r s : ℝ} (hc : 0 < c) (hs3 : 3 ≤ s)
    (hsc : 24 / c ≤ s) (hwide : c * s ^ (3 / 2 : ℝ) ≤ Real.log r) :
    12 * Real.log s ≤ Real.log r := by
  have hs : 0 < s := by linarith
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hlog := macro_log_le_two_sqrt hs
  have hcs : 24 ≤ c * s := by
    have h := (div_le_iff₀ hc).1 hsc
    nlinarith
  have hpow : s ^ (3 / 2 : ℝ) = s * Real.sqrt s := by
    calc
      s ^ (3 / 2 : ℝ) = s ^ (1 + 1 / 2 : ℝ) := by norm_num
      _ = s ^ (1 : ℝ) * s ^ (1 / 2 : ℝ) := Real.rpow_add hs _ _
      _ = s * Real.sqrt s := by rw [Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hmul : 24 * Real.sqrt s ≤ c * s * Real.sqrt s :=
    mul_le_mul_of_nonneg_right hcs hsqrt.le
  rw [show c * s * Real.sqrt s = c * (s * Real.sqrt s) by ring, ← hpow] at hmul
  linarith

/-- A power-reciprocal at least `2` is absorbed by the manuscript's normalized
logarithmic budget. -/
theorem macro_inv_pow_le_log_budget
    {s ν : ℝ} (hs3 : 3 ≤ s) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    {n : ℕ} (hn : 2 ≤ n) :
    1 / s ^ n ≤ Real.log s / (ν * s) := by
  have hs : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hν0 : 0 < ν := by linarith
  have hlog3 : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hlogmono : Real.log 3 ≤ Real.log s :=
    Real.log_le_log (by norm_num) hs3
  have hlog : 1 ≤ Real.log s := by linarith
  have hpow : s ^ 2 ≤ s ^ n := pow_le_pow_right₀ hs1 hn
  have hinv : 1 / s ^ n ≤ 1 / s ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hs) hpow
  have hνmul : ν * s ≤ s ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hνs hs.le
    nlinarith
  have hlogmul : s ^ 2 ≤ Real.log s * s ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hlog (sq_nonneg s)
    nlinarith
  apply hinv.trans
  exact (div_le_div_iff₀ (sq_pos_of_pos hs) (mul_pos hν0 hs)).2 (by
    nlinarith)

/-- Both displayed macro-boundary errors are absorbed by `2 * L` times the
actual logarithmic budget. -/
theorem macro_two_boundary_errors_le_log
    {c L r s ν : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hr : 0 < r)
    (hν : 1 ≤ ν) (hνs : ν ≤ s) (hs3 : 3 ≤ s) (hsc : 24 / c ≤ s)
    (hwide : c * s ^ (3 / 2 : ℝ) ≤ Real.log r) :
    L * (s ^ 2 / Real.sqrt r + s ^ 4 / r) ≤
      (2 * L) * (Real.log s / (ν * s)) := by
  have hs : 0 < s := by linarith
  have hlog := macro_twelve_log_le_log_of_wide hc hs3 hsc hwide
  have hlogpow : Real.log (s ^ 12) ≤ Real.log r := by
    rw [Real.log_pow]
    norm_num
    exact hlog
  have hrpow : s ^ 12 ≤ r :=
    (Real.log_le_log_iff (pow_pos hs 12) hr).1 hlogpow
  have hs6sqrt : s ^ 6 ≤ Real.sqrt r := by
    have h := Real.sqrt_le_sqrt hrpow
    have heq : s ^ 12 = (s ^ 6) ^ 2 := by ring
    rw [heq, Real.sqrt_sq (pow_nonneg hs.le 6)] at h
    exact h
  have hfirst : s ^ 2 / Real.sqrt r ≤ 1 / s ^ 4 := by
    calc
      _ ≤ s ^ 2 / s ^ 6 :=
        div_le_div_of_nonneg_left (sq_nonneg s) (pow_pos hs 6) hs6sqrt
      _ = 1 / s ^ 4 := by field_simp [hs.ne']
  have hsecond : s ^ 4 / r ≤ 1 / s ^ 8 := by
    calc
      _ ≤ s ^ 4 / s ^ 12 :=
        div_le_div_of_nonneg_left (pow_nonneg hs.le 4) (pow_pos hs 12) hrpow
      _ = 1 / s ^ 8 := by field_simp [hs.ne']
  have hfirst' : s ^ 2 / Real.sqrt r ≤ Real.log s / (ν * s) :=
    hfirst.trans (macro_inv_pow_le_log_budget hs3 hν hνs (by norm_num : 2 ≤ 4))
  have hsecond' : s ^ 4 / r ≤ Real.log s / (ν * s) :=
    hsecond.trans (macro_inv_pow_le_log_budget hs3 hν hνs (by norm_num : 2 ≤ 8))
  have hadd := add_le_add hfirst' hsecond'
  calc
    _ ≤ L * (Real.log s / (ν * s) + Real.log s / (ν * s)) :=
      mul_le_mul_of_nonneg_left hadd hL
    _ = _ := by ring

/-- Boundary-moment input gives the manuscript's two error terms. The exact
identity makes the extra `s^2 / sqrt r` allowance immediate; no cross-term or
reference-energy bound is needed. -/
theorem add_scaled_boundary_le_two_errors
    {B L r s : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (hs1 : 1 ≤ s)
    (hB : B ≤ L * s ^ 4 / r) :
    s⁻¹ * B ≤ L * (s ^ 2 / Real.sqrt r + s ^ 4 / r) := by
  have hs : 0 < s := by linarith
  have hright : 0 ≤ L * s ^ 4 / r := by positivity
  have hmul : s⁻¹ * B ≤ s⁻¹ * (L * s ^ 4 / r) :=
    mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hs.le)
  have hsin : s⁻¹ ≤ 1 := (inv_le_one₀ hs).2 hs1
  have hmain : s⁻¹ * (L * s ^ 4 / r) ≤ L * s ^ 4 / r := by
    have h := mul_le_mul_of_nonneg_right hsin hright
    simpa using h
  have hallow : 0 ≤ L * (s ^ 2 / Real.sqrt r) := by positivity
  calc
    _ ≤ s⁻¹ * (L * s ^ 4 / r) := hmul
    _ ≤ L * s ^ 4 / r := hmain
    _ ≤ _ := by
      calc
        L * s ^ 4 / r ≤ L * (s ^ 2 / Real.sqrt r) + L * s ^ 4 / r :=
          le_add_of_nonneg_left hallow
        _ = L * (s ^ 2 / Real.sqrt r + s ^ 4 / r) := by ring

/-- Actual energy absorption. The only statistical input is the weighted
boundary-defect bound `B ≤ L * s^4 / r`; the wide-window and scale arithmetic
are proved from their literal hypotheses. -/
theorem add_scaled_boundary_le_log
    {B c L r s ν : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hr : 0 < r)
    (hν : 1 ≤ ν) (hνs : ν ≤ s) (hs3 : 3 ≤ s) (hsc : 24 / c ≤ s)
    (hwide : c * s ^ (3 / 2 : ℝ) ≤ Real.log r)
    (hB : B ≤ L * s ^ 4 / r) :
    s⁻¹ * B ≤ (2 * L) * (Real.log s / (ν * s)) := by
  have hs1 : 1 ≤ s := by linarith
  exact (add_scaled_boundary_le_two_errors hL hr hs1 hB).trans
    (macro_two_boundary_errors_le_log hc hL hr hν hνs hs3 hsc hwide)

variable (N r : ℕ) (hN : 0 < N) (hr : 0 < r)

/-- Literal macro/tile energy comparison with the manuscript's two boundary
error shapes. -/
theorem sum_tile_streamEnergy_le_global_add_two_errors
    (g : Face (largeSquare N r hN hr) → ℝ)
    (F J : EdgeField (largeSquare N r hN hr)) {s L : ℝ}
    (hL : 0 ≤ L) (hs1 : 1 ≤ s)
    (hB : tileStreamBoundaryDefect N r hN hr g F ≤ L * s ^ 4 / (r : ℝ)) :
    (∑ q : Fin N × Fin N, tileMass N r hN hr *
      streamEnergy s (streamOperator (smallSquare r hr)
        (restrictTileFace N r hN hr q g))
        (FiniteCell.pair (restrictTileEdge N r hN hr q F)
          (restrictTileEdge N r hN hr q J))) ≤
      streamEnergy s (streamOperator (largeSquare N r hN hr) g)
        (FiniteCell.pair F J) +
      L * (s ^ 2 / Real.sqrt (r : ℝ) + s ^ 4 / (r : ℝ)) := by
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [sum_tile_streamEnergy_eq_global_add_boundary N r hN hr g F J s]
  exact add_le_add (le_refl _)
    (add_scaled_boundary_le_two_errors hL hrR hs1 hB)

/-- Literal macro/tile energy comparison after actual logarithmic absorption. -/
theorem sum_tile_streamEnergy_le_global_add_log
    (g : Face (largeSquare N r hN hr) → ℝ)
    (F J : EdgeField (largeSquare N r hN hr)) {c s L ν : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (hs3 : 3 ≤ s) (hsc : 24 / c ≤ s)
    (hwide : c * s ^ (3 / 2 : ℝ) ≤ Real.log (r : ℝ))
    (hB : tileStreamBoundaryDefect N r hN hr g F ≤ L * s ^ 4 / (r : ℝ)) :
    (∑ q : Fin N × Fin N, tileMass N r hN hr *
      streamEnergy s (streamOperator (smallSquare r hr)
        (restrictTileFace N r hN hr q g))
        (FiniteCell.pair (restrictTileEdge N r hN hr q F)
          (restrictTileEdge N r hN hr q J))) ≤
      streamEnergy s (streamOperator (largeSquare N r hN hr) g)
        (FiniteCell.pair F J) +
      (2 * L) * (Real.log s / (ν * s)) := by
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [sum_tile_streamEnergy_eq_global_add_boundary N r hN hr g F J s]
  exact add_le_add (le_refl _)
    (add_scaled_boundary_le_log hc hL hrR hν hνs hs3 hsc hwide hB)

end SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing
