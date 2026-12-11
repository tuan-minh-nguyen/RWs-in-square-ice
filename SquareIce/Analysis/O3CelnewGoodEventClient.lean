import SquareIce.Analysis.O3CelnewGoodEvent

import SquareIce.Analysis.O3ActualFineCellContraction
import SquareIce.Analysis.O3ChangingCellOuterMoment
import SquareIce.Analysis.O3ChangingCellRecursion

/-!
# Actual cumulative-field client of the changed-cutoff good event

The old and new streams are the literal cumulative finite-cutoff fields on
all nested fine cells. Regularized shear centres are supplied per old tile;
they are not confused with the raw increment used by the earlier deterministic
client. The normalized `4 I` good-event bound is converted into exactly the
`C₀ = 4` `hAfine` hypothesis of `O3ActualFineCellContraction`.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct
open Finset MeasureTheory
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation
open SquareIce.CellGrid SquareIce.CellGrid.Rect

namespace SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.Client

open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData
open SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.CellIsotropy
open SquareIce.FiniteCell.ConstantStreamResponse
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge.O3ActualFineCellContraction
open SquareIce.ComponentBandBridge.O3ChangingCellRecursion
open SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The canonical four coordinates are the ordinary datum coordinates, with
no rescaling or loss of norm. -/
lemma datum2Coordinates_self_dot (X : Datum2) :
    star (datum2Coordinates X) ⬝ᵥ datum2Coordinates X = ‖X‖ ^ 2 := by
  have hpair : X = FiniteCell.pair (WithLp.fst X) (WithLp.snd X) := by
    apply FiniteCell.pair_ext <;> simp
  rw [hpair, norm_pair_sq, datum2Coordinates_eq_datumCoord]
  simp [datumCoord, datumOf, planeOf, dotProduct, Fin.sum_univ_four,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  ring

/-- Inverse diagonal scaling is a genuine inverse on the datum space. -/
lemma datumDiagonalScale_scale_inv {t : ℝ} (ht : t ≠ 0) (X : Datum2) :
    datumDiagonalScale t (datumDiagonalScale t⁻¹ X) = X := by
  apply FiniteCell.pair_ext <;>
    simp [datumDiagonalScale, smul_smul, ht]

/-- The inverse-scaled datum norm is exactly the raw normalized weight in
`hAfine`; both factors `s` and `s⁻¹` are retained. -/
lemma datumDiagonalScale_inv_norm_sq {s t : ℝ}
    (hts : t ^ 2 = s⁻¹) (X : Datum2) :
    ‖datumDiagonalScale t⁻¹ X‖ ^ 2 = normalizedDatumWeight s X := by
  have h_tt : |t| ^ 2 = s⁻¹ := by simpa only [sq_abs] using hts
  have h_ti : |t⁻¹| ^ 2 = s := by
    calc
      |t⁻¹| ^ 2 = (t⁻¹) ^ 2 := sq_abs _
      _ = (t ^ 2)⁻¹ := inv_pow t 2
      _ = s := by rw [hts, inv_inv]
  rw [show datumDiagonalScale t⁻¹ X =
    FiniteCell.pair (t⁻¹ • WithLp.fst X) ((t⁻¹)⁻¹ • WithLp.snd X) from rfl]
  simp only [inv_inv]
  rw [norm_pair_sq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, h_tt, h_ti]
  rfl

/-- Convert the normalized matrix `4 I` bound into the literal raw coarse-cell
estimate used by the nested contraction. -/
theorem cellCoarse_le_four_normalizedDatumWeight_of_matrix
    (U : Rect) (g : Face U → ℝ) {ν s : ℝ} (hν : 0 < ν)
    {t : ℝ} (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹)
    (hA : ((4 : Mat) - normalizedCellMatrix4 U g ν hν t).PosSemidef)
    (X : Datum2) :
    inner ℝ X (CelisoDuality.cellCoarse U g ν hν X) ≤
      4 * normalizedDatumWeight s X := by
  let Y := datumDiagonalScale t⁻¹ X
  have h := quadratic_le_of_posSemidef_sub hA (datum2Coordinates Y)
  rw [normalizedCellMatrix4_quadratic, normalizedCellCoarse_quadratic] at h
  have hXY : datumDiagonalScale t Y = X := datumDiagonalScale_scale_inv ht X
  rw [hXY] at h
  have hnorm : ‖Y‖ ^ 2 = normalizedDatumWeight s X :=
    datumDiagonalScale_inv_norm_sq hts X
  have hright : star (datum2Coordinates Y) ⬝ᵥ ((4 : Mat) *ᵥ datum2Coordinates Y) =
      4 * ‖Y‖ ^ 2 := by
    calc
      _ = 4 * (star (datum2Coordinates Y) ⬝ᵥ datum2Coordinates Y) := by simp
      _ = 4 * ‖Y‖ ^ 2 := by rw [datum2Coordinates_self_dot]
  rw [hright, hnorm] at h
  exact h

/-- Old and new actual cumulative fields on one fine cell, partitioned into old
`tiles` of side `r`. The regularized centres are arbitrary supplied scalar
observables; the two fields themselves are not altered. -/
noncomputable def actualNestedChangedCellTileData
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r)
    (centre : (Fin N × Fin N) → (Fin M × Fin M) → (Fin a × Fin a) → Ω → ℝ)
    (ω : Ω) (q : Fin N × Fin N) (j : Fin M × Fin M) :
    ChangedCellTileData a r ha hr where
  oldField :=
    restrictTileFace M (a * r) hM (Nat.mul_pos ha hr) j
      (restrictTileFace N (M * (a * r)) hN (Nat.mul_pos hM (Nat.mul_pos ha hr)) q
        (actualCumulativeFineCell D hfinite oldCut N M (a * r) hN hM
          (Nat.mul_pos ha hr) ω))
  newField :=
    restrictTileFace M (a * r) hM (Nat.mul_pos ha hr) j
      (restrictTileFace N (M * (a * r)) hN (Nat.mul_pos hM (Nat.mul_pos ha hr)) q
        (actualCumulativeFineCell D hfinite newCut N M (a * r) hN hM
          (Nat.mul_pos ha hr) ω))
  shearCentre := fun z => centre q j z ω

/-- The full nested family of changed-cell data. -/
noncomputable def actualNestedChangedCellFamily
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r)
    (centre : (Fin N × Fin N) → (Fin M × Fin M) → (Fin a × Fin a) → Ω → ℝ) :
    ((Fin N × Fin N) × (Fin M × Fin M)) → Ω → ChangedCellTileData a r ha hr :=
  fun qj ω => actualNestedChangedCellTileData D hfinite oldCut newCut N M a r
    hN hM ha hr centre ω qj.1 qj.2

/-- Manuscript good event on the actual nested cumulative fields. -/
def actualNestedCelnewGoodEvent
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r)
    (centre : (Fin N × Fin N) → (Fin M × Fin M) → (Fin a × Fin a) → Ω → ℝ)
    (regularizedHeight : Ω → ℝ)
    {s : ℝ} (ν : ℝ) (hν : 0 < ν) (t : ℝ) (d Hcap : ℝ) : Set Ω := by
  letI : NeZero N := ⟨hN.ne'⟩
  letI : NeZero M := ⟨hM.ne'⟩
  exact celnewGoodEvent (s := s)
    (actualNestedChangedCellFamily D hfinite oldCut newCut N M a r hN hM ha hr centre)
    regularizedHeight ν hν t (celnewMeanMatrix d) Hcap

/-- Literal simultaneous `celnewgd` upper bound on all nested fine cells, then
its exact `hAfine` form required by `actualCumulative_fineCell_celdecay`. -/
theorem actualNested_hAfine_of_mem_good
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r)
    (centre : (Fin N × Fin N) → (Fin M × Fin M) → (Fin a × Fin a) → Ω → ℝ)
    (regularizedHeight : Ω → ℝ)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) {t : ℝ}
    (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹) {d Hcap : ℝ}
    (hd0 : 0 ≤ d) (hd : d ≤ 1 / 4)
    (hscale : Hcap / s + Hcap ^ 2 / s ^ 2 ≤ 1 / 1000)
    (hHdom : ∀ ω qj, (actualNestedChangedCellFamily D hfinite oldCut newCut
      N M a r hN hM ha hr centre qj ω).cutoffHeight ≤ regularizedHeight ω)
    {ω : Ω}
    (hω : ω ∈ actualNestedCelnewGoodEvent D hfinite oldCut newCut N M a r
      hN hM ha hr centre regularizedHeight (s := s) ν hν t d Hcap)
    (q : Fin N × Fin N) (j : Fin M × Fin M) (X : Datum2) :
    inner ℝ X (coarseOperator ν hν
      (streamOperator (smallSquare (a * r) (Nat.mul_pos ha hr))
        (restrictTileFace M (a * r) hM (Nat.mul_pos ha hr) j
          (restrictTileFace N (M * (a * r)) hN
            (Nat.mul_pos hM (Nat.mul_pos ha hr)) q
            (actualCumulativeFineCell D hfinite newCut N M (a * r) hN hM
              (Nat.mul_pos ha hr) ω))))
      (datumConstant (smallSquare (a * r) (Nat.mul_pos ha hr)))
      (potZero (smallSquare (a * r) (Nat.mul_pos ha hr)))
      (solZero (smallSquare (a * r) (Nat.mul_pos ha hr))) X) ≤
      4 * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2) := by
  let _ : NeZero N := ⟨hN.ne'⟩
  let _ : NeZero M := ⟨hM.ne'⟩
  change ω ∈ celnewGoodEvent (s := s)
    (actualNestedChangedCellFamily D hfinite oldCut newCut N M a r hN hM ha hr centre)
    regularizedHeight ν hν t (celnewMeanMatrix d) Hcap at hω
  have hmatrix := normalizedCellMatrix4_le_four_of_mem_good
    (actualNestedChangedCellFamily D hfinite oldCut newCut N M a r hN hM ha hr centre)
    regularizedHeight hν hs ht hts hd0 hd hscale hHdom hω (q, j)
  change ((4 : Mat) - normalizedCellMatrix4 (largeSquare a r ha hr)
    (restrictTileFace M (a * r) hM (Nat.mul_pos ha hr) j
      (restrictTileFace N (M * (a * r)) hN (Nat.mul_pos hM (Nat.mul_pos ha hr)) q
        (actualCumulativeFineCell D hfinite newCut N M (a * r) hN hM
          (Nat.mul_pos ha hr) ω))) ν hν t).PosSemidef at hmatrix
  have hraw := cellCoarse_le_four_normalizedDatumWeight_of_matrix
    (smallSquare (a * r) (Nat.mul_pos ha hr))
    (restrictTileFace M (a * r) hM (Nat.mul_pos ha hr) j
      (restrictTileFace N (M * (a * r)) hN (Nat.mul_pos hM (Nat.mul_pos ha hr)) q
        (actualCumulativeFineCell D hfinite newCut N M (a * r) hN hM
          (Nat.mul_pos ha hr) ω))) hν ht hts hmatrix X
  simpa only [normalizedDatumWeight] using hraw

end
end SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.Client

namespace SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.Client

open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData
open SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.CellIsotropy
open SquareIce.FiniteCell.ConstantStreamResponse
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge.O3ActualFineCellContraction
open SquareIce.ComponentBandBridge.O3ChangingCellRecursion
open SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment

noncomputable section

/-- The number of nested fine cells is exactly `(N*M)^2`. -/
lemma card_actualNested_indices (N M : ℕ) :
    (Fintype.card ((Fin N × Fin N) × (Fin M × Fin M)) : ℝ) = ((N * M : ℕ) : ℝ) ^ 2 := by
  simp [Fintype.card_prod, Nat.cast_mul, pow_two]
  ring

/-- Actual `law D` specialization of the quantitative simultaneous failure
bound. The three remaining inputs are the literal matrix fourth moment,
residual second moment, and regularized-height logarithmic tail. -/
theorem actualNested_good_compl_le_const_inv_pow_twelve
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r)
    (centre : (Fin N × Fin N) → (Fin M × Fin M) → (Fin a × Fin a) → Ω → ℝ)
    (regularizedHeight : Ω → ℝ)
    {ν s : ℝ} (hν : 0 < ν) (hs : 1 ≤ s) (t : ℝ) (d : ℝ)
    {Hcap c CH CA CE K : ℝ}
    (hCH : 0 ≤ CH) (hCA : 0 ≤ CA) (hCE : 0 ≤ CE) (hK : 0 ≤ K)
    (hcard : (((N * M : ℕ) : ℝ)) ^ 2 ≤ K * s ^ 46)
    (hc : 58 ≤ c * Real.log s)
    (hHtail : (law D).real {ω | Hcap < regularizedHeight ω} ≤
      CH * Real.exp (-c * (Real.log s) ^ 2))
    (hAint : ∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
      Integrable (fun ω => ‖(actualNestedChangedCellFamily D hfinite oldCut newCut
        N M a r hN hM ha hr centre qj ω).oldAverage ν hν t - celnewMeanMatrix d‖ ^ 4)
        (law D))
    (hAmom : ∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
      (∫ ω, ‖(actualNestedChangedCellFamily D hfinite oldCut newCut N M a r
        hN hM ha hr centre qj ω).oldAverage ν hν t - celnewMeanMatrix d‖ ^ 4 ∂law D) ≤
        CA * s⁻¹ ^ 400)
    (hEint : ∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
      Integrable (fun ω => (actualNestedChangedCellFamily D hfinite oldCut newCut
        N M a r hN hM ha hr centre qj ω).residualError (s := s) hν t ^ 2) (law D))
    (hEmom : ∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
      (∫ ω, (actualNestedChangedCellFamily D hfinite oldCut newCut N M a r
        hN hM ha hr centre qj ω).residualError (s := s) hν t ^ 2 ∂law D) ≤
        CE * s⁻¹ ^ 198) :
    (law D).real (actualNestedCelnewGoodEvent D hfinite oldCut newCut N M a r
      hN hM ha hr centre regularizedHeight (s := s) ν hν t d Hcap)ᶜ ≤
      (CH + K * (256 * CA + 16 * CE)) * s⁻¹ ^ 12 := by
  let _ : NeZero N := ⟨hN.ne'⟩
  let _ : NeZero M := ⟨hM.ne'⟩
  have hcard' : (Fintype.card ((Fin N × Fin N) × (Fin M × Fin M)) : ℝ) ≤ K * s ^ 46 := by
    rw [card_actualNested_indices]
    exact hcard
  change (law D).real (celnewGoodEvent (s := s)
    (actualNestedChangedCellFamily D hfinite oldCut newCut N M a r hN hM ha hr centre)
    regularizedHeight ν hν t (celnewMeanMatrix d) Hcap)ᶜ ≤ _
  exact measureReal_good_compl_le_const_inv_pow_twelve
    (actualNestedChangedCellFamily D hfinite oldCut newCut N M a r hN hM ha hr centre)
    regularizedHeight (law D) hν hs t (celnewMeanMatrix d) hCH hCA hCE hK hcard' hc hHtail
    hAint hAmom hEint hEmom

end
end SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.Client
