/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3NestedNormalizedContraction
import SquareIce.Components.CumulativeFairResidual

/-!
# Actual changing-cell statistics for the normalized contraction

The zero-offset cell on the phase-augmented carrier is compatible with every
square tile.  Tile `q` is exactly the base cell after augmented translation by
`(q₁*r,q₂*r)`.  Since that translation also updates the checkerboard phase,
stationarity applies without an even-translation hypothesis.

For the literal cumulative finite-cutoff field this proves the equal-local-
expectation hypothesis `hstat` of the nested normalized contraction.  Finite
range also supplies the local and global integrability and second-moment
hypotheses for the same field.  No good event, coarse-operator bound, scale
condition, or contraction factor is assumed here.
-/

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual
open CellGrid FiniteCell FiniteCell.Grid
open CellGrid.Rect

noncomputable section

set_option warningAsError true
set_option autoImplicit false

/-- The actual cell at zero offset and zero anchor on the full
environment/checkerboard-phase carrier. -/
noncomputable def anchoredAugmentedCellFaceData
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (a : Ω) :
    Rect.Face U → ℝ :=
  augmentedCellFaceData G U (a, 0) 0

@[simp] theorem cellAnchor_zero_zero (U : Rect) :
    cellAnchor U (0 : GridOffset U) 0 = 0 := by
  let _ : NeZero U.m := ⟨U.hm.ne'⟩
  let _ : NeZero U.n := ⟨U.hn.ne'⟩
  apply Prod.ext <;> simp [cellAnchor, localCoordinate]

@[simp] theorem anchoredAugmentedCellFaceData_apply
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (a : Ω)
    (f : Rect.Face U) :
    anchoredAugmentedCellFaceData G U a f =
      G.toFun a ((f.1.val : ℤ), (f.2.val : ℤ)) := by
  rw [anchoredAugmentedCellFaceData, augmentedCellFaceData_apply,
    cellAnchor_zero_zero, zero_add]

/-- Every value of the anchored actual cell obeys the field's uniform bound. -/
theorem abs_anchoredAugmentedCellFaceData_le
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (a : Ω)
    (f : Rect.Face U) :
    |anchoredAugmentedCellFaceData G U a f| ≤ G.bound := by
  simpa only [anchoredAugmentedCellFaceData_apply, Real.norm_eq_abs] using
    G.norm_le a ((f.1.val : ℤ), (f.2.val : ℤ))

/-- Lattice displacement from the base tile to tile `q`. -/
noncomputable def tileTranslation {N : ℕ} (q : Fin N × Fin N) (r : ℕ) : Lattice :=
  (((q.1.val * r : ℕ) : ℤ), ((q.2.val * r : ℕ) : ℤ))

/-- Exact compatibility of the partition with augmented translations.  The
translation includes the phase increment, so no parity premise is needed. -/
theorem restrictTileFace_anchoredAugmentedCellFaceData_eq_augTranslate
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (G : AugmentedBoundedCovariantFaceField) (q : Fin N × Fin N) (a : Ω) :
    restrictTileFace N r hN hr q (anchoredAugmentedCellFaceData G
      (largeSquare N r hN hr) a) =
      anchoredAugmentedCellFaceData G (smallSquare r hr)
        (augTranslate (tileTranslation q r) a) := by
  funext f
  simp only [restrictTileFace, anchoredAugmentedCellFaceData_apply]
  rw [G.covariant]
  congr 1
  apply Prod.ext <;>
    simp [tileFace, tileIndex, tileTranslation, add_comm]

/-- Stationarity identifies every scalar tile statistic with the same
statistic on the base cell.  This is an ordinary integral identity and does
not require integrability of the statistic. -/
theorem integral_restrictTileFace_anchoredAugmentedCellFaceData
    (D : StationaryModel) (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (G : AugmentedBoundedCovariantFaceField)
    (Φ : (Rect.Face (smallSquare r hr) → ℝ) → ℝ) (q : Fin N × Fin N) :
    (∫ a, Φ (restrictTileFace N r hN hr q
        (anchoredAugmentedCellFaceData G (largeSquare N r hN hr) a)) ∂law D) =
      ∫ a, Φ (anchoredAugmentedCellFaceData G (smallSquare r hr) a) ∂law D := by
  let z := tileTranslation q r
  let F : Ω → ℝ := fun a => Φ (anchoredAugmentedCellFaceData G (smallSquare r hr) a)
  have hstat := MeasurePreserving.integral_comp'
    (f := augTranslateEquiv z) (measurePreserving_augTranslate D z) F
  calc
    (∫ a, Φ (restrictTileFace N r hN hr q
        (anchoredAugmentedCellFaceData G (largeSquare N r hN hr) a)) ∂law D) =
        ∫ a, F (augTranslate z a) ∂law D := by
      apply integral_congr_ae
      exact ae_of_all _ fun a => congrArg Φ
        (restrictTileFace_anchoredAugmentedCellFaceData_eq_augTranslate
          N r hN hr G q a)
    _ = ∫ a, F a ∂law D := hstat
    _ = ∫ a, Φ (anchoredAugmentedCellFaceData G (smallSquare r hr) a) ∂law D := rfl

/-- Every scalar statistic of a finite-range anchored cell is integrable. -/
theorem integrable_anchoredAugmentedCellFaceData_ofFiniteRange
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (Φ : (Rect.Face U → ℝ) → ℝ) :
    Integrable (fun a => Φ (anchoredAugmentedCellFaceData G U a)) (law D) := by
  exact (augmentedCellDataFixedMapOfFiniteRange G hrange U 0 0).integrable_comp Φ

/-- Every scalar statistic of a finite-range anchored cell has every finite
`Lp` moment. -/
theorem memLp_anchoredAugmentedCellFaceData_ofFiniteRange
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (p : ℝ≥0∞) (Φ : (Rect.Face U → ℝ) → ℝ) :
    MemLp (fun a => Φ (anchoredAugmentedCellFaceData G U a)) p (law D) := by
  exact (augmentedCellDataFixedMapOfFiniteRange G hrange U 0 0).memLp_comp p Φ

/-- Literal normalized-datum statistics for the actual cumulative changing
cell.  The first two conclusions are exactly `hElocal` and `hstat`; the last
three are the global integrability, energy-second-moment, and normalized
operator-second-moment inputs of the nested contraction. -/
theorem actualCumulative_nestedContraction_statistics
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    let G := cumulativeAugmentedFaceField D hfinite Ncut
    let U := largeSquare N r hN hr
    let Q := smallSquare r hr
    let g := anchoredAugmentedCellFaceData G U
    let E := fun a => dualCellEnergy U (g a) ν hν
      (datumDiagonalScale t (pair p p))
    (∀ q : Fin N × Fin N, Integrable (fun a =>
      dualCellEnergy Q (restrictTileFace N r hN hr q (g a)) ν hν
        (datumDiagonalScale t (pair p p))) (law D)) ∧
    (∀ q : Fin N × Fin N,
      (∫ a, dualCellEnergy Q (restrictTileFace N r hN hr q (g a)) ν hν
        (datumDiagonalScale t (pair p p)) ∂law D) =
      ∫ a, dualCellEnergy Q (anchoredAugmentedCellFaceData G Q a) ν hν
        (datumDiagonalScale t (pair p p)) ∂law D) ∧
    Integrable E (law D) ∧
    MemLp E 2 (law D) ∧
    MemLp (fun a => ‖normalizedCellCoarse U (g a) ν hν t‖) 2 (law D) := by
  dsimp only
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let g := anchoredAugmentedCellFaceData G U
  let P := datumDiagonalScale t (pair p p)
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite Ncut
  have hlocalInt (q : Fin N × Fin N) : Integrable (fun a =>
      dualCellEnergy Q (restrictTileFace N r hN hr q (g a)) ν hν P) (law D) := by
    exact (augmentedCellDataFixedMapOfFiniteRange G hrange U 0 0).integrable_comp
      (fun v => dualCellEnergy Q (restrictTileFace N r hN hr q v) ν hν P)
  have hstat (q : Fin N × Fin N) :
      (∫ a, dualCellEnergy Q (restrictTileFace N r hN hr q (g a)) ν hν P ∂law D) =
        ∫ a, dualCellEnergy Q (anchoredAugmentedCellFaceData G Q a) ν hν P ∂law D := by
    exact integral_restrictTileFace_anchoredAugmentedCellFaceData
      D N r hN hr G (fun v => dualCellEnergy Q v ν hν P) q
  have hglobalInt : Integrable (fun a => dualCellEnergy U (g a) ν hν P) (law D) := by
    exact integrable_anchoredAugmentedCellFaceData_ofFiniteRange
      D G hrange U (fun v => dualCellEnergy U v ν hν P)
  have hE2 : MemLp (fun a => dualCellEnergy U (g a) ν hν P) 2 (law D) := by
    exact memLp_anchoredAugmentedCellFaceData_ofFiniteRange
      D G hrange U 2 (fun v => dualCellEnergy U v ν hν P)
  have hM2 : MemLp (fun a => ‖normalizedCellCoarse U (g a) ν hν t‖) 2 (law D) := by
    exact memLp_anchoredAugmentedCellFaceData_ofFiniteRange
      D G hrange U 2 (fun v => ‖normalizedCellCoarse U v ν hν t‖)
  exact ⟨hlocalInt, hstat, hglobalInt, hE2, hM2⟩

end

end SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
