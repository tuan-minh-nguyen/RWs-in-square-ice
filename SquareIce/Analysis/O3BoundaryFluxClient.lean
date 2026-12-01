import SquareIce.Analysis.O3TelescopingPairing

/-!
# Literal downstream checks for the boundary-flux comparison

The final example records the summed manuscript normalization. It is not a
per-tile statement about the enlarged carrier `Q+`; the global estimate uses
exact tile ownership instead of a bounded-overlap argument.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators InnerProductSpace
open SquareIce.FiniteCell
open SquareIce.FiniteCell.Grid
open SquareIce.InfiniteVolume.StationaryCellTrial
noncomputable section

example (r : ℕ) (hr : 0 < r) (F : EdgeField (smallSquare r hr))
    (hH : ∀ i : Fin r, ∀ j : Fin (r + 1), j.val ≠ 0 → j.val ≠ r →
      F (Sum.inl (i, j)) = 0)
    (hV : ∀ i : Fin (r + 1), ∀ j : Fin r, i.val ≠ 0 → i.val ≠ r →
      F (Sum.inr (i, j)) = 0) :
    ‖datumMean (smallSquare r hr) F‖ ^ 2 ≤ (r : ℝ)⁻¹ * ‖F‖ ^ 2 :=
  datumMean_boundary_sq_le r hr F hH hV

example (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (q : Fin N × Fin N) (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr))
    (i : Fin r) (j : Fin (r + 1)) (hj0 : j.val ≠ 0) (hjr : j.val ≠ r) :
    restrictTileEdge N r hN hr q
        (streamOperator (largeSquare N r hN hr) g F) (Sum.inl (i, j)) =
      streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
        (restrictTileEdge N r hN hr q F) (Sum.inl (i, j)) :=
  restrictTile_stream_horizontal_interior N r hN hr q g F i j hj0 hjr

example (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (q : Fin N × Fin N) (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr))
    (i : Fin (r + 1)) (j : Fin r) (hi0 : i.val ≠ 0) (hir : i.val ≠ r) :
    restrictTileEdge N r hN hr q
        (streamOperator (largeSquare N r hN hr) g F) (Sum.inr (i, j)) =
      streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
        (restrictTileEdge N r hN hr q F) (Sum.inr (i, j)) :=
  restrictTile_stream_vertical_interior N r hN hr q g F i j hi0 hir

example (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr))
    {H : ℝ} (hH : 0 ≤ H) (hg : ∀ z, |g z| ≤ H) :
    (∑ q : Fin N × Fin N, tileMass N r hN hr *
      ‖datumMean (smallSquare r hr)
        (restrictTileEdge N r hN hr q
            (streamOperator (largeSquare N r hN hr) g F) -
         streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
           (restrictTileEdge N r hN hr q F))‖ ^ 2) ≤
      16 * (r : ℝ)⁻¹ * H ^ 2 * ‖F‖ ^ 2 :=
  sum_tileStream_mean_discrepancy_sq_le N r hN hr g F hH hg

example (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (ν : ℝ) (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr))
    {H : ℝ} (hH : 0 ≤ H) (hg : ∀ z, |g z| ≤ H) :
    (∑ q : Fin N × Fin N, tileMass N r hN hr *
      ‖datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q
          (adjointFlux ν (streamOperator (largeSquare N r hN hr) g) F)) -
        datumMean (smallSquare r hr) (adjointFlux ν
          (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g))
          (restrictTileEdge N r hN hr q F))‖ ^ 2) ≤
      16 * (r : ℝ)⁻¹ * H ^ 2 * ‖F‖ ^ 2 :=
  sum_tileAdjointMean_discrepancy_sq_le N r hN hr ν g F hH hg

example (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (ν : ℝ) (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr))
    (v : Fin N × Fin N → EuclideanSpace ℝ (Fin 2))
    {H : ℝ} (hH : 0 ≤ H) (hg : ∀ z, |g z| ≤ H) :
    |∑ q : Fin N × Fin N, tileMass N r hN hr *
      inner ℝ (v q) (datumMean (smallSquare r hr)
        (restrictTileEdge N r hN hr q
          (adjointFlux ν (streamOperator (largeSquare N r hN hr) g) F)))| ≤
      Real.sqrt (∑ q : Fin N × Fin N, tileMass N r hN hr * ‖v q‖ ^ 2) *
        (Real.sqrt (∑ q : Fin N × Fin N, tileMass N r hN hr *
          ‖datumMean (smallSquare r hr) (adjointFlux ν
            (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g))
            (restrictTileEdge N r hN hr q F))‖ ^ 2) +
          4 * Real.sqrt ((r : ℝ)⁻¹) * H * ‖F‖) :=
  abs_tileAdjointMean_pairing_le N r hN hr ν g F v hH hg

example (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (ν s : ℝ) (hν : 0 < ν) (hs : ν ≤ s)
    (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr))
    {H : ℝ} (hH : 0 ≤ H) (hg : ∀ z, |g z| ≤ H) :
    s⁻¹ * (∑ q : Fin N × Fin N, tileMass N r hN hr *
      ‖datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q
          (adjointFlux ν (streamOperator (largeSquare N r hN hr) g) F)) -
        datumMean (smallSquare r hr) (adjointFlux ν
          (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g))
          (restrictTileEdge N r hN hr q F))‖ ^ 2) ≤
      16 * (r : ℝ)⁻¹ * ν * (1 + H / ν) ^ 2 * ‖F‖ ^ 2 := by
  have h := sum_tileAdjointMean_discrepancy_sq_le N r hN hr ν g F hH hg
  have hs0 : 0 < s := hν.trans_le hs
  have hmul : ν * (ν + H) ^ 2 ≤ s * (ν + H) ^ 2 :=
    mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  have hextra : 0 ≤ ν ^ 2 * (ν + 2 * H) :=
    mul_nonneg (sq_nonneg _) (add_nonneg hν.le (by positivity))
  have hcore : ν * H ^ 2 ≤ s * (ν + H) ^ 2 := by
    nlinarith only [hmul, hextra]
  have hright : ν * (1 + H / ν) ^ 2 = (ν + H) ^ 2 / ν := by
    field_simp [hν.ne']
  have hfactor : s⁻¹ * H ^ 2 ≤ ν * (1 + H / ν) ^ 2 := by
    rw [show s⁻¹ * H ^ 2 = H ^ 2 / s by ring, hright]
    exact (div_le_div_iff₀ hs0 hν).2 (by nlinarith only [hcore])
  calc
    _ ≤ s⁻¹ * (16 * (r : ℝ)⁻¹ * H ^ 2 * ‖F‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs0.le)
    _ = (16 * (r : ℝ)⁻¹ * ‖F‖ ^ 2) * (s⁻¹ * H ^ 2) := by ring
    _ ≤ (16 * (r : ℝ)⁻¹ * ‖F‖ ^ 2) * (ν * (1 + H / ν) ^ 2) :=
      mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = _ := by ring

end
end SquareIce.CellGrid.Rect
