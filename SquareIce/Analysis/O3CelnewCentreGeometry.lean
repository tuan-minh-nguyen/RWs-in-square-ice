/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3CelnewRegularizedMaximumClient

/-!
# Actual nested centre geometry for the changed-cutoff good event

The regularized shear centre of an old tile is evaluated at the lower-left
face of that tile in the ambient three-level partition.  This module constructs
that face by iterating the production `tileFace` embeddings, identifies its
lattice coordinates, and puts all such centres in the explicit anchored square
used for the finite-region maximum.  No oscillation or probability estimate is
asserted here.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct
open Finset MeasureTheory
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation
open SquareIce.CellGrid SquareIce.CellGrid.Rect

namespace SquareIce.ComponentBandBridge.O3CelnewCentreGeometry

open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ActualFineCellContraction
open SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum
open SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum.Client
open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.Client
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The ambient face obtained by iterating the three actual tile embeddings
and taking the lower-left face of the innermost old tile. -/
def nestedTileBaseFace
    (N M a r : ℕ) (hN : 0 < N) (hM : 0 < M) (ha : 0 < a) (hr : 0 < r)
    (qj : (Fin N × Fin N) × (Fin M × Fin M)) (z : Fin a × Fin a) :
    Rect.Face (largeSquare N (M * (a * r)) hN
      (Nat.mul_pos hM (Nat.mul_pos ha hr))) :=
  tileFace N (M * (a * r)) hN (Nat.mul_pos hM (Nat.mul_pos ha hr)) qj.1
    (tileFace M (a * r) hM (Nat.mul_pos ha hr) qj.2
      (tileFace a r ha hr z (⟨0, hr⟩, ⟨0, hr⟩)))

/-- Lattice position of the actual nested base face in the zero-anchored
ambient cell. -/
def nestedTileBasePoint
    (N M a r : ℕ) (hN : 0 < N) (hM : 0 < M) (ha : 0 < a) (hr : 0 < r)
    (qj : (Fin N × Fin N) × (Fin M × Fin M)) (z : Fin a × Fin a) : Lattice :=
  let f := nestedTileBaseFace N M a r hN hM ha hr qj z
  (((f.1.val : ℕ) : ℤ), ((f.2.val : ℕ) : ℤ))

/-- The explicit coordinate formula obtained from the three `tileIndex`
embeddings. -/
lemma nestedTileBasePoint_eq
    (N M a r : ℕ) (hN : 0 < N) (hM : 0 < M) (ha : 0 < a) (hr : 0 < r)
    (qj : (Fin N × Fin N) × (Fin M × Fin M)) (z : Fin a × Fin a) :
    nestedTileBasePoint N M a r hN hM ha hr qj z =
      (((qj.1.1.val * (M * (a * r)) + qj.2.1.val * (a * r) + z.1.val * r : ℕ) : ℤ),
       ((qj.1.2.val * (M * (a * r)) + qj.2.2.val * (a * r) + z.2.val * r : ℕ) : ℤ)) := by
  apply Prod.ext <;>
    simp [nestedTileBasePoint, nestedTileBaseFace, tileFace, tileIndex] <;> ring

/-- The square of lattice faces with coordinates `0, …, L-1`. -/
def anchoredLatticeSquare (L : ℕ) : Finset Lattice :=
  (Finset.Icc (0 : ℤ) ((L : ℤ) - 1)) ×ˢ (Finset.Icc (0 : ℤ) ((L : ℤ) - 1))

lemma mem_anchoredLatticeSquare {L : ℕ} {x : Lattice} :
    x ∈ anchoredLatticeSquare L ↔
      (0 : ℤ) ≤ x.1 ∧ x.1 < (L : ℤ) ∧ (0 : ℤ) ≤ x.2 ∧ x.2 < (L : ℤ) := by
  simp only [anchoredLatticeSquare, Finset.mem_product, Finset.mem_Icc]
  omega

lemma anchoredLatticeSquare_nonempty {L : ℕ} (hL : 0 < L) :
    (anchoredLatticeSquare L).Nonempty := by
  refine ⟨(0, 0), mem_anchoredLatticeSquare.2 ?_⟩
  refine ⟨le_rfl, ?_, le_rfl, ?_⟩
  · change (0 : ℤ) < (L : ℤ)
    exact_mod_cast hL
  · change (0 : ℤ) < (L : ℤ)
    exact_mod_cast hL

@[simp] lemma card_anchoredLatticeSquare {L : ℕ} :
    (anchoredLatticeSquare L).card = L ^ 2 := by
  have hi : ((L : ℤ) - 1 + 1 - 0).toNat = L := by
    rw [show (L : ℤ) - 1 + 1 - 0 = (L : ℤ) by ring, Int.toNat_natCast]
  simp only [anchoredLatticeSquare, Finset.card_product, Int.card_Icc, hi, pow_two]

/-- Every actual base face in the nested partition lies in the ambient
anchored square of side `N * (M * (a*r))`. -/
lemma nestedTileBasePoint_mem
    (N M a r : ℕ) (hN : 0 < N) (hM : 0 < M) (ha : 0 < a) (hr : 0 < r)
    (qj : (Fin N × Fin N) × (Fin M × Fin M)) (z : Fin a × Fin a) :
    nestedTileBasePoint N M a r hN hM ha hr qj z ∈
      anchoredLatticeSquare (N * (M * (a * r))) := by
  let f := nestedTileBaseFace N M a r hN hM ha hr qj z
  have hx := f.1.isLt
  have hy := f.2.isLt
  rw [mem_anchoredLatticeSquare]
  change (0 : ℤ) ≤ (f.1.val : ℤ) ∧ (f.1.val : ℤ) < (N * (M * (a * r)) : ℕ) ∧
    (0 : ℤ) ≤ (f.2.val : ℤ) ∧ (f.2.val : ℤ) < (N * (M * (a * r)) : ℕ)
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · exact_mod_cast hx
  · exact_mod_cast hy

/-- The exact finite-region cardinality used by the regularized maximum at
this centre geometry. -/
lemma card_nestedCentreRegion (N M a r : ℕ) :
    (anchoredLatticeSquare (N * (M * (a * r)))).card =
      (N * (M * (a * r))) ^ 2 :=
  card_anchoredLatticeSquare

end
end SquareIce.ComponentBandBridge.O3CelnewCentreGeometry
