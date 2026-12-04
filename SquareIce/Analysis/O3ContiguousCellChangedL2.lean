/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ContiguousCellChangedMatrix

/-!
# Phase-integrated second moments for the changed contiguous cell

The old and new cumulative fields are paired on the same phase-augmented
sample.  Their joint finite range supplies integrability of every scalar
statistic of the literal `ChangedCellTileData`, including the residual and
gauge terms.  Fubini then integrates fixed-phase old-average bounds over the
actual fair checkerboard phase.  No independence or replacement field is
introduced.
-/

open scoped BigOperators InnerProductSpace ENNReal Matrix Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2

open SquareIce SquareIce.Environment Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ActualFineCellContraction
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.O3ContiguousCellChangedMatrix
open SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment
open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData.Client
open CumulativeFairResidual
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- A changed-cell structure built from the old and new fields on one common
large cell.  The shear centres are computed from the same two fields, exactly
as in the cumulative client. -/
noncomputable def changedCellTileDataOfFields
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (v : (Rect.Face (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr)) → ℝ) ×
      (Rect.Face (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr)) → ℝ)) :
    ChangedCellTileData N (1 * r) hN (Nat.mul_pos (by norm_num) hr) where
  oldField := v.1
  newField := v.2
  shearCentre := fun q =>
    restrictTileFace N (1 * r) hN (Nat.mul_pos (by norm_num) hr) q v.2
      (⟨0, Nat.mul_pos (by norm_num) hr⟩, ⟨0, Nat.mul_pos (by norm_num) hr⟩) -
    restrictTileFace N (1 * r) hN (Nat.mul_pos (by norm_num) hr) q v.1
      (⟨0, Nat.mul_pos (by norm_num) hr⟩, ⟨0, Nat.mul_pos (by norm_num) hr⟩)

/-- The actual old/new cumulative fields as one finite-range observable on the
phase-augmented probability space. -/
noncomputable def cumulativeChangedCellPairMap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r) :
    FiniteRangeMap Ω
      ((Rect.Face (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr)) → ℝ) ×
        (Rect.Face (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr)) → ℝ)) :=
  (augmentedCellDataFixedMapOfFiniteRange
    (cumulativeAugmentedFaceField D hfinite oldCut)
    (cumulativeNormalized_finiteRange D hfinite oldCut)
    (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr)) 0 0).pair
  (augmentedCellDataFixedMapOfFiniteRange
    (cumulativeAugmentedFaceField D hfinite newCut)
    (cumulativeNormalized_finiteRange D hfinite newCut)
    (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr)) 0 0)

/-- The pair map reconstructs the literal cumulative changed-cell data,
including every shear centre. -/
theorem cumulativeChangedCellTileData_eq_ofFields_pairMap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r) (a : Ω) :
    cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a =
      changedCellTileDataOfFields N r hN hr
        ((cumulativeChangedCellPairMap D hfinite oldCut newCut N r hN hr).toFun a) := by
  rfl

/-- Every scalar statistic of the actual changed-cell data is integrable on
`law D`.  The two cutoffs are not assumed independent: the finite-range pair
is evaluated on one common sample. -/
theorem integrable_cumulativeChangedCell_comp
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (Φ : ChangedCellTileData N (1 * r) hN (Nat.mul_pos (by norm_num) hr) → ℝ) :
    Integrable (fun a => Φ (cumulativeChangedCellTileData
      D hfinite oldCut newCut N r hN hr a)) (law D) := by
  let A := cumulativeChangedCellPairMap D hfinite oldCut newCut N r hN hr
  have h := A.integrable_comp (μ := law D)
    (fun v => Φ (changedCellTileDataOfFields N r hN hr v))
  simpa only [cumulativeChangedCellTileData_eq_ofFields_pairMap] using h

/-- Exact phase decomposition of any statistic of the actual changed-cell
pair. -/
theorem integral_cumulativeChangedCell_comp_eq_phase
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (Φ : ChangedCellTileData N (1 * r) hN (Nat.mul_pos (by norm_num) hr) → ℝ) :
    (∫ a, Φ (cumulativeChangedCellTileData
        D hfinite oldCut newCut N r hN hr a) ∂law D) =
      ∫ σ, ∫ ω, Φ (cumulativeChangedCellTileData
        D hfinite oldCut newCut N r hN hr (ω, σ)) ∂D.π ∂phaseLaw := by
  change (∫ a, Φ (cumulativeChangedCellTileData
      D hfinite oldCut newCut N r hN hr a) ∂D.π.prod phaseLaw) = _
  exact integral_prod_symm _
    (integrable_cumulativeChangedCell_comp D hfinite oldCut newCut N r hN hr Φ)

/-- A uniform fixed-phase bound for the literal old-average matrix error
integrates to the same bound on the actual two-phase law. -/
theorem integral_cumulativeChangedCell_oldAverage_sub_one_sq_le_of_phase
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (ν : ℝ) (hν : 0 < ν) (t K : ℝ)
    (hphase : ∀ σ : Phase,
      (∫ ω, ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr
        (ω, σ)).oldAverage ν hν t - 1‖ ^ 2 ∂D.π) ≤ K) :
    (∫ a, ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr
      a).oldAverage ν hν t - 1‖ ^ 2 ∂law D) ≤ K := by
  let Φ : ChangedCellTileData N (1 * r) hN (Nat.mul_pos (by norm_num) hr) → ℝ :=
    fun Z => ‖Z.oldAverage ν hν t - 1‖ ^ 2
  have hi := integrable_cumulativeChangedCell_comp
    D hfinite oldCut newCut N r hN hr Φ
  change (∫ a, Φ (cumulativeChangedCellTileData
    D hfinite oldCut newCut N r hN hr a) ∂law D) ≤ K
  rw [integral_cumulativeChangedCell_comp_eq_phase
    D hfinite oldCut newCut N r hN hr Φ]
  calc
    (∫ σ, ∫ ω, Φ (cumulativeChangedCellTileData
        D hfinite oldCut newCut N r hN hr (ω, σ)) ∂D.π ∂phaseLaw) ≤
        ∫ _σ : Phase, K ∂phaseLaw := by
      exact integral_mono hi.integral_prod_right (integrable_const K)
        (fun σ => hphase σ)
    _ = K := by simp

/-- Every entry of a real four-by-four matrix is bounded by its Euclidean
operator norm. -/
theorem abs_entry_le_l2_opNorm (A : ShortInterval.Mat) (i j : Fin 4) :
    |A i j| ≤ ‖A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  let B := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) A
  have hentry : inner ℝ ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
      (B ((EuclideanSpace.basisFun (Fin 4) ℝ) j)) = A i j := by
    simp [B, Matrix.inner_toEuclideanCLM, Matrix.mulVec, dotProduct,
      EuclideanSpace.basisFun_apply]
  rw [← hentry]
  calc
    |inner ℝ ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
        (B ((EuclideanSpace.basisFun (Fin 4) ℝ) j))| ≤
        ‖(EuclideanSpace.basisFun (Fin 4) ℝ) i‖ *
          ‖B ((EuclideanSpace.basisFun (Fin 4) ℝ) j)‖ :=
      abs_real_inner_le_norm _ _
    _ = ‖B ((EuclideanSpace.basisFun (Fin 4) ℝ) j)‖ := by simp
    _ ≤ ‖B‖ * ‖(EuclideanSpace.basisFun (Fin 4) ℝ) j‖ := B.le_opNorm _
    _ = ‖B‖ := by simp

/-- The datum-space operator norm is at most sixteen times the norm of its
matrix in the native orthonormal datum basis.  This is the direction needed
to feed matrix second moments to the downstream operator-valued `herror`. -/
theorem norm_le_sixteen_datum2OperatorMatrix4 (T : Datum2 →L[ℝ] Datum2) :
    ‖T‖ ≤ 16 * ‖datum2OperatorMatrix4 T‖ := by
  have h := clm_norm_le_sum_abs_entry datum2Basis T
  apply h.trans
  calc
    (∑ i, ∑ j, |inner ℝ (datum2Basis i) (T (datum2Basis j))|) =
        ∑ i : Fin 2 ⊕ Fin 2, ∑ j : Fin 2 ⊕ Fin 2,
          |datum2OperatorMatrix4 T (finSumFinEquiv i) (finSumFinEquiv j)| := by
      rfl
    _ ≤ ∑ _i : Fin 2 ⊕ Fin 2, ∑ _j : Fin 2 ⊕ Fin 2,
        ‖datum2OperatorMatrix4 T‖ := by
      apply Finset.sum_le_sum
      intro i _hi
      apply Finset.sum_le_sum
      intro j _hj
      exact abs_entry_le_l2_opNorm _ _ _
    _ = 16 * ‖datum2OperatorMatrix4 T‖ := by simp; ring

/-- The normalized datum operator has the same sixteen-entry comparison after
subtracting the identity. -/
theorem normalizedCellCoarse_sub_id_norm_le_sixteen
    (U : Rect) (g : Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    ‖normalizedCellCoarse U g ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ≤
      16 * ‖normalizedCellMatrix4 U g ν hν t - 1‖ := by
  rw [normalizedCellMatrix4, datum2OperatorMatrix4_sub_id]
  exact norm_le_sixteen_datum2OperatorMatrix4 _

/-- Full changed-matrix second moment after integration over the two phases.
The old-average, gauge and residual terms remain separate on the right.  The
gauge term is literally `24 * (H/s + H²/s²) * tr(S_V)` and the residual is the
actual `e_V`; neither is replaced by a new scalar threshold. -/
theorem integral_cumulativeChangedCell_normalizedMatrix_sub_one_sq_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) {t : ℝ} (ht : t ≠ 0)
    (hts : t ^ 2 = s⁻¹) :
    (∫ a, ‖normalizedCellMatrix4
        (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr))
        (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).newField
        ν hν t - 1‖ ^ 2 ∂law D) ≤
      3 * ((∫ a, ‖(cumulativeChangedCellTileData
          D hfinite oldCut newCut N r hN hr a).oldAverage ν hν t - 1‖ ^ 2 ∂law D) +
        (∫ a, (24 * ((cumulativeChangedCellTileData
            D hfinite oldCut newCut N r hN hr a).cutoffHeight / s +
            (cumulativeChangedCellTileData
              D hfinite oldCut newCut N r hN hr a).cutoffHeight ^ 2 / s ^ 2) *
            ((cumulativeChangedCellTileData
              D hfinite oldCut newCut N r hN hr a).oldAverage ν hν t).trace) ^ 2
          ∂law D) +
        (∫ a, ((cumulativeChangedCellTileData
          D hfinite oldCut newCut N r hN hr a).residualError (s := s) hν t) ^ 2
          ∂law D)) := by
  let Z := fun a => cumulativeChangedCellTileData
    D hfinite oldCut newCut N r hN hr a
  let V := largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr)
  let X : ChangedCellTileData N (1 * r) hN (Nat.mul_pos (by norm_num) hr) → ℝ :=
    fun A => ‖A.oldAverage ν hν t - 1‖
  let G : ChangedCellTileData N (1 * r) hN (Nat.mul_pos (by norm_num) hr) → ℝ :=
    fun A => 24 * (A.cutoffHeight / s + A.cutoffHeight ^ 2 / s ^ 2) *
      (A.oldAverage ν hν t).trace
  let E : ChangedCellTileData N (1 * r) hN (Nat.mul_pos (by norm_num) hr) → ℝ :=
    fun A => A.residualError (s := s) hν t
  have hX := integrable_cumulativeChangedCell_comp
    D hfinite oldCut newCut N r hN hr (fun A => X A ^ 2)
  have hG := integrable_cumulativeChangedCell_comp
    D hfinite oldCut newCut N r hN hr (fun A => G A ^ 2)
  have hE := integrable_cumulativeChangedCell_comp
    D hfinite oldCut newCut N r hN hr (fun A => E A ^ 2)
  change Integrable (fun a => X (Z a) ^ 2) (law D) at hX
  change Integrable (fun a => G (Z a) ^ 2) (law D) at hG
  change Integrable (fun a => E (Z a) ^ 2) (law D) at hE
  have hL := integrable_cumulativeChangedCell_comp
    D hfinite oldCut newCut N r hN hr
    (fun A => ‖normalizedCellMatrix4 V A.newField ν hν t - 1‖ ^ 2)
  have hR := integrable_cumulativeChangedCell_comp
    D hfinite oldCut newCut N r hN hr
    (fun A => 3 * (X A ^ 2 + G A ^ 2 + E A ^ 2))
  change Integrable (fun a => ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖ ^ 2)
    (law D) at hL
  change Integrable (fun a => 3 * (X (Z a) ^ 2 + G (Z a) ^ 2 + E (Z a) ^ 2))
    (law D) at hR
  have halg (x g e : ℝ) : (x + g + e) ^ 2 ≤ 3 * (x ^ 2 + g ^ 2 + e ^ 2) := by
    nlinarith [sq_nonneg (x - g), sq_nonneg (g - e), sq_nonneg (x - e)]
  have hpoint (a : Ω) : ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖ ^ 2 ≤
      3 * (X (Z a) ^ 2 + G (Z a) ^ 2 + E (Z a) ^ 2) := by
    have hnorm := cumulative_changedCell_operatorNorm_sq_le_defect_sq
      D hfinite oldCut newCut N r hN hr hν hs ht hts a
    dsimp only at hnorm
    exact hnorm.trans (halg _ _ _)
  change (∫ a, ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖ ^ 2 ∂law D) ≤ _
  calc
    (∫ a, ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖ ^ 2 ∂law D) ≤
        ∫ a, 3 * (X (Z a) ^ 2 + G (Z a) ^ 2 + E (Z a) ^ 2) ∂law D := by
      exact integral_mono hL hR hpoint
    _ = 3 * ((∫ a, X (Z a) ^ 2 ∂law D) + (∫ a, G (Z a) ^ 2 ∂law D) +
        (∫ a, E (Z a) ^ 2 ∂law D)) := by
      rw [integral_const_mul,
        integral_add (f := fun a => X (Z a) ^ 2 + G (Z a) ^ 2)
          (g := fun a => E (Z a) ^ 2) (hX.add hG) hE,
        integral_add (f := fun a => X (Z a) ^ 2) (g := fun a => G (Z a) ^ 2) hX hG]

/-- The operator-valued second moment required by `herror`, with the exact
finite-dimensional factor `768 = 256 * 3`. -/
theorem integral_cumulativeChangedCell_normalizedCoarse_sub_one_sq_le_of_phase
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) {t : ℝ} (ht : t ≠ 0)
    (hts : t ^ 2 = s⁻¹) (K : ℝ)
    (hphase : ∀ σ : Phase,
      (∫ ω, ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr
        (ω, σ)).oldAverage ν hν t - 1‖ ^ 2 ∂D.π) ≤ K) :
    (∫ a, ‖normalizedCellCoarse
        (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr))
        (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).newField
        ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤
      768 * (K +
        (∫ a, (24 * ((cumulativeChangedCellTileData
            D hfinite oldCut newCut N r hN hr a).cutoffHeight / s +
            (cumulativeChangedCellTileData
              D hfinite oldCut newCut N r hN hr a).cutoffHeight ^ 2 / s ^ 2) *
            ((cumulativeChangedCellTileData
              D hfinite oldCut newCut N r hN hr a).oldAverage ν hν t).trace) ^ 2
          ∂law D) +
        (∫ a, ((cumulativeChangedCellTileData
          D hfinite oldCut newCut N r hN hr a).residualError (s := s) hν t) ^ 2
          ∂law D)) := by
  let Z := fun a => cumulativeChangedCellTileData
    D hfinite oldCut newCut N r hN hr a
  let V := largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr)
  let G : ChangedCellTileData N (1 * r) hN (Nat.mul_pos (by norm_num) hr) → ℝ :=
    fun A => 24 * (A.cutoffHeight / s + A.cutoffHeight ^ 2 / s ^ 2) *
      (A.oldAverage ν hν t).trace
  let E : ChangedCellTileData N (1 * r) hN (Nat.mul_pos (by norm_num) hr) → ℝ :=
    fun A => A.residualError (s := s) hν t
  have hL := integrable_cumulativeChangedCell_comp
    D hfinite oldCut newCut N r hN hr
    (fun A => ‖normalizedCellCoarse V A.newField ν hν t -
      ContinuousLinearMap.id ℝ Datum2‖ ^ 2)
  have hM := integrable_cumulativeChangedCell_comp
    D hfinite oldCut newCut N r hN hr
    (fun A => ‖normalizedCellMatrix4 V A.newField ν hν t - 1‖ ^ 2)
  change Integrable (fun a => ‖normalizedCellCoarse V (Z a).newField ν hν t -
    ContinuousLinearMap.id ℝ Datum2‖ ^ 2) (law D) at hL
  change Integrable (fun a => ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖ ^ 2)
    (law D) at hM
  have hpoint (a : Ω) : ‖normalizedCellCoarse V (Z a).newField ν hν t -
      ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ≤
        256 * ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖ ^ 2 := by
    have hn := normalizedCellCoarse_sub_id_norm_le_sixteen V (Z a).newField ν hν t
    have hsq := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (norm_nonneg _))).mpr hn
    calc
      _ ≤ (16 * ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖) ^ 2 := hsq
      _ = _ := by ring
  have hop : (∫ a, ‖normalizedCellCoarse V (Z a).newField ν hν t -
      ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤
      256 * ∫ a, ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖ ^ 2 ∂law D := by
    calc
      _ ≤ ∫ a, 256 * ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖ ^ 2
          ∂law D := integral_mono hL (hM.const_mul 256) hpoint
      _ = _ := by rw [integral_const_mul]
  have hm := integral_cumulativeChangedCell_normalizedMatrix_sub_one_sq_le
    D hfinite oldCut newCut N r hN hr hν hs ht hts
  have ha := integral_cumulativeChangedCell_oldAverage_sub_one_sq_le_of_phase
    D hfinite oldCut newCut N r hN hr ν hν t K hphase
  change (∫ a, ‖normalizedCellCoarse V (Z a).newField ν hν t -
    ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤
      768 * (K + (∫ a, G (Z a) ^ 2 ∂law D) + (∫ a, E (Z a) ^ 2 ∂law D))
  change (∫ a, ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖ ^ 2 ∂law D) ≤
      3 * ((∫ a, ‖(Z a).oldAverage ν hν t - 1‖ ^ 2 ∂law D) +
        (∫ a, G (Z a) ^ 2 ∂law D) + (∫ a, E (Z a) ^ 2 ∂law D)) at hm
  calc
    _ ≤ 256 * ∫ a, ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖ ^ 2
        ∂law D := hop
    _ ≤ 256 * (3 * (K + (∫ a, G (Z a) ^ 2 ∂law D) +
        (∫ a, E (Z a) ^ 2 ∂law D))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 256)
      apply hm.trans
      have hnon : 0 ≤ (∫ a, G (Z a) ^ 2 ∂law D) + (∫ a, E (Z a) ^ 2 ∂law D) :=
        add_nonneg (integral_nonneg fun _ => sq_nonneg _)
          (integral_nonneg fun _ => sq_nonneg _)
      nlinarith
    _ = _ := by ring

/-- Standalone operator/matrix second-moment comparison on the actual changed
field. -/
theorem integral_cumulativeChangedCell_normalizedCoarse_sq_le_256_matrix
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    (∫ a, ‖normalizedCellCoarse
        (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr))
        (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).newField
        ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤
      256 * ∫ a, ‖normalizedCellMatrix4
        (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr))
        (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).newField
        ν hν t - 1‖ ^ 2 ∂law D := by
  let Z := fun a => cumulativeChangedCellTileData
    D hfinite oldCut newCut N r hN hr a
  let V := largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr)
  have hL := integrable_cumulativeChangedCell_comp
    D hfinite oldCut newCut N r hN hr
    (fun A => ‖normalizedCellCoarse V A.newField ν hν t -
      ContinuousLinearMap.id ℝ Datum2‖ ^ 2)
  have hM := integrable_cumulativeChangedCell_comp
    D hfinite oldCut newCut N r hN hr
    (fun A => ‖normalizedCellMatrix4 V A.newField ν hν t - 1‖ ^ 2)
  change Integrable (fun a => ‖normalizedCellCoarse V (Z a).newField ν hν t -
    ContinuousLinearMap.id ℝ Datum2‖ ^ 2) (law D) at hL
  change Integrable (fun a => ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖ ^ 2)
    (law D) at hM
  have hpoint (a : Ω) : ‖normalizedCellCoarse V (Z a).newField ν hν t -
      ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ≤
        256 * ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖ ^ 2 := by
    have hn := normalizedCellCoarse_sub_id_norm_le_sixteen V (Z a).newField ν hν t
    have hsq := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (norm_nonneg _))).mpr hn
    calc
      _ ≤ (16 * ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖) ^ 2 := hsq
      _ = _ := by ring
  change (∫ a, ‖normalizedCellCoarse V (Z a).newField ν hν t -
    ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ _
  calc
    _ ≤ ∫ a, 256 * ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖ ^ 2
        ∂law D := integral_mono hL (hM.const_mul 256) hpoint
    _ = _ := by rw [integral_const_mul]

/-- Operator-valued changed-cell second moment consuming a bound on the
old-average error on the actual full law (rather than a fixed-phase bound). -/
theorem integral_cumulativeChangedCell_normalizedCoarse_sub_one_sq_le_of_oldAverage
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) {t : ℝ} (ht : t ≠ 0)
    (hts : t ^ 2 = s⁻¹) (K : ℝ)
    (hold : (∫ a, ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr
      a).oldAverage ν hν t - 1‖ ^ 2 ∂law D) ≤ K) :
    (∫ a, ‖normalizedCellCoarse
        (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr))
        (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).newField
        ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤
      768 * (K +
        (∫ a, (24 * ((cumulativeChangedCellTileData
            D hfinite oldCut newCut N r hN hr a).cutoffHeight / s +
            (cumulativeChangedCellTileData
              D hfinite oldCut newCut N r hN hr a).cutoffHeight ^ 2 / s ^ 2) *
            ((cumulativeChangedCellTileData
              D hfinite oldCut newCut N r hN hr a).oldAverage ν hν t).trace) ^ 2
          ∂law D) +
        (∫ a, ((cumulativeChangedCellTileData
          D hfinite oldCut newCut N r hN hr a).residualError (s := s) hν t) ^ 2
          ∂law D)) := by
  let Z := fun a => cumulativeChangedCellTileData
    D hfinite oldCut newCut N r hN hr a
  let V := largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr)
  let G : ChangedCellTileData N (1 * r) hN (Nat.mul_pos (by norm_num) hr) → ℝ :=
    fun A => 24 * (A.cutoffHeight / s + A.cutoffHeight ^ 2 / s ^ 2) *
      (A.oldAverage ν hν t).trace
  let E : ChangedCellTileData N (1 * r) hN (Nat.mul_pos (by norm_num) hr) → ℝ :=
    fun A => A.residualError (s := s) hν t
  have hop := integral_cumulativeChangedCell_normalizedCoarse_sq_le_256_matrix
    D hfinite oldCut newCut N r hN hr ν hν t
  have hm := integral_cumulativeChangedCell_normalizedMatrix_sub_one_sq_le
    D hfinite oldCut newCut N r hN hr hν hs ht hts
  change (∫ a, ‖normalizedCellCoarse V (Z a).newField ν hν t -
    ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ _
  change (∫ a, ‖normalizedCellCoarse V (Z a).newField ν hν t -
    ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤
      256 * ∫ a, ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖ ^ 2 ∂law D at hop
  change (∫ a, ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖ ^ 2 ∂law D) ≤
      3 * ((∫ a, ‖(Z a).oldAverage ν hν t - 1‖ ^ 2 ∂law D) +
        (∫ a, G (Z a) ^ 2 ∂law D) + (∫ a, E (Z a) ^ 2 ∂law D)) at hm
  change (∫ a, ‖(Z a).oldAverage ν hν t - 1‖ ^ 2 ∂law D) ≤ K at hold
  calc
    _ ≤ 256 * ∫ a, ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖ ^ 2
        ∂law D := hop
    _ ≤ 256 * (3 * (K + (∫ a, G (Z a) ^ 2 ∂law D) +
        (∫ a, E (Z a) ^ 2 ∂law D))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 256)
      apply hm.trans
      have hnon : 0 ≤ (∫ a, G (Z a) ^ 2 ∂law D) + (∫ a, E (Z a) ^ 2 ∂law D) :=
        add_nonneg (integral_nonneg fun _ => sq_nonneg _)
          (integral_nonneg fun _ => sq_nonneg _)
      nlinarith
    _ = _ := by ring

/-- Real finite-weight Cauchy--Schwarz in the form used for normalized tile
weights. -/
theorem sq_weighted_sum_le (ι : Type*) [Fintype ι] (w f : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * f i) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * f i ^ 2 := by
  let u : ι → ℝ := fun i => Real.sqrt (w i)
  let v : ι → ℝ := fun i => Real.sqrt (w i) * f i
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) u v
  have huv (i : ι) : u i * v i = w i * f i := by
    dsimp only [u, v]
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hw i)]
  have hu (i : ι) : (u i) ^ 2 = w i := Real.sq_sqrt (hw i)
  have hv (i : ι) : (v i) ^ 2 = w i * f i ^ 2 := by
    dsimp only [v]
    rw [mul_pow, Real.sq_sqrt (hw i)]
  simpa only [huv, hu, hv] using h

/-- Weighted Jensen for the literal residual `e_V`.  There is no cardinality
factor: the area weights sum to one. -/
theorem changedCell_residualError_sq_le_weighted
    {N r : ℕ} {hN : 0 < N} {hr : 0 < r}
    (Z : ChangedCellTileData N r hN hr) {ν s : ℝ} (hν : 0 < ν) (t : ℝ) :
    (Z.residualError (s := s) hν t) ^ 2 ≤
      ∑ q : Fin N × Fin N, tileMass N r hN hr *
        (24 * (Z.oscillation q / ν + Z.oscillation q ^ 2 / ν ^ 2) *
          (1 + Z.cutoffHeight ^ 2 / s ^ 2) * ‖Z.oldMatrix ν hν t q‖) ^ 2 := by
  let f : Fin N × Fin N → ℝ := fun q =>
    24 * (Z.oscillation q / ν + Z.oscillation q ^ 2 / ν ^ 2) *
      (1 + Z.cutoffHeight ^ 2 / s ^ 2) * ‖Z.oldMatrix ν hν t q‖
  have h := sq_weighted_sum_le (Fin N × Fin N) (fun _ => tileMass N r hN hr) f
    (fun _ => tileMass_nonneg N r hN hr)
  rw [sum_tileMass] at h
  simpa only [one_mul, residualError, f] using h

/-- The trace excess of the old average is controlled by four times its
matrix error, with the exact identity-matrix trace equal to four. -/
theorem changedCell_oldAverage_trace_le_four_add_four_norm
    {N r : ℕ} {hN : 0 < N} {hr : 0 < r}
    (Z : ChangedCellTileData N r hN hr) (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    (Z.oldAverage ν hν t).trace ≤ 4 + 4 * ‖Z.oldAverage ν hν t - 1‖ := by
  let A := Z.oldAverage ν hν t - 1
  have htrace : |A.trace| ≤ 4 * ‖A‖ := by
    calc
      |A.trace| = |∑ i : Fin 4, A i i| := by rfl
      _ ≤ ∑ i : Fin 4, |A i i| := by
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 4, ‖A‖ := by
        exact Finset.sum_le_sum fun i _hi => abs_entry_le_l2_opNorm A i i
      _ = 4 * ‖A‖ := by simp
  have hid : (Z.oldAverage ν hν t).trace = A.trace + 4 := by
    dsimp only [A]
    rw [Matrix.trace_sub]
    simp
  rw [hid]
  have h := le_trans (le_abs_self A.trace) htrace
  dsimp only [A] at h ⊢
  linarith

/-- Pointwise gauge-square bound retaining both cutoff-height powers and the
old-average error. -/
theorem changedCell_gauge_sq_le
    {N r : ℕ} {hN : 0 < N} {hr : 0 < r}
    (Z : ChangedCellTileData N r hN hr) {ν s : ℝ}
    (hν : 0 < ν) (hs : 0 < s) (t : ℝ) :
    (24 * (Z.cutoffHeight / s + Z.cutoffHeight ^ 2 / s ^ 2) *
      (Z.oldAverage ν hν t).trace) ^ 2 ≤
      9216 * (Z.cutoffHeight / s + Z.cutoffHeight ^ 2 / s ^ 2) ^ 2 *
        (1 + ‖Z.oldAverage ν hν t - 1‖) ^ 2 := by
  have hH := Z.cutoffHeight_nonneg
  have hcoef : 0 ≤ Z.cutoffHeight / s + Z.cutoffHeight ^ 2 / s ^ 2 := by positivity
  have htr0 : 0 ≤ (Z.oldAverage ν hν t).trace :=
    Z.oldAverage_posSemidef ν hν t |>.trace_nonneg
  have htr := changedCell_oldAverage_trace_le_four_add_four_norm Z ν hν t
  have hbound : 24 * (Z.cutoffHeight / s + Z.cutoffHeight ^ 2 / s ^ 2) *
      (Z.oldAverage ν hν t).trace ≤
      96 * (Z.cutoffHeight / s + Z.cutoffHeight ^ 2 / s ^ 2) *
        (1 + ‖Z.oldAverage ν hν t - 1‖) := by
    calc
      _ ≤ 24 * (Z.cutoffHeight / s + Z.cutoffHeight ^ 2 / s ^ 2) *
          (4 + 4 * ‖Z.oldAverage ν hν t - 1‖) :=
        mul_le_mul_of_nonneg_left htr (by positivity)
      _ = _ := by ring
  have hsquare := (sq_le_sq₀ (by positivity : 0 ≤
      24 * (Z.cutoffHeight / s + Z.cutoffHeight ^ 2 / s ^ 2) *
        (Z.oldAverage ν hν t).trace) (by positivity)).mpr hbound
  calc
    _ ≤ (96 * (Z.cutoffHeight / s + Z.cutoffHeight ^ 2 / s ^ 2) *
        (1 + ‖Z.oldAverage ν hν t - 1‖)) ^ 2 := hsquare
    _ = _ := by ring

/-- Integration of weighted Jensen for the actual residual. -/
theorem integral_cumulativeChangedCell_residualError_sq_le_weighted
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    {ν s : ℝ} (hν : 0 < ν) (t : ℝ) :
    (∫ a, ((cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).residualError
      (s := s) hν t) ^ 2 ∂law D) ≤
      ∑ q : Fin N × Fin N, tileMass N (1 * r) hN (Nat.mul_pos (by norm_num) hr) *
        ∫ a, (24 * ((cumulativeChangedCellTileData
            D hfinite oldCut newCut N r hN hr a).oscillation q / ν +
            (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oscillation q ^ 2 /
              ν ^ 2) *
          (1 + (cumulativeChangedCellTileData
            D hfinite oldCut newCut N r hN hr a).cutoffHeight ^ 2 / s ^ 2) *
          ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldMatrix
            ν hν t q‖) ^ 2 ∂law D := by
  let Z := fun a => cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a
  let w : Fin N × Fin N → ℝ := fun _ => tileMass N (1 * r) hN (Nat.mul_pos (by norm_num) hr)
  let F : (Fin N × Fin N) →
      ChangedCellTileData N (1 * r) hN (Nat.mul_pos (by norm_num) hr) → ℝ := fun q A =>
    24 * (A.oscillation q / ν + A.oscillation q ^ 2 / ν ^ 2) *
      (1 + A.cutoffHeight ^ 2 / s ^ 2) * ‖A.oldMatrix ν hν t q‖
  have hL := integrable_cumulativeChangedCell_comp
    D hfinite oldCut newCut N r hN hr
    (fun A => (A.residualError (s := s) hν t) ^ 2)
  have hR := integrable_cumulativeChangedCell_comp
    D hfinite oldCut newCut N r hN hr
    (fun A => ∑ q, w q * F q A ^ 2)
  have hint (q : Fin N × Fin N) := integrable_cumulativeChangedCell_comp
    D hfinite oldCut newCut N r hN hr (fun A => w q * F q A ^ 2)
  change Integrable (fun a => ((Z a).residualError (s := s) hν t) ^ 2) (law D) at hL
  change Integrable (fun a => ∑ q, w q * F q (Z a) ^ 2) (law D) at hR
  change ∀ q, Integrable (fun a => w q * F q (Z a) ^ 2) (law D) at hint
  have hpoint (a : Ω) : ((Z a).residualError (s := s) hν t) ^ 2 ≤
      ∑ q, w q * F q (Z a) ^ 2 :=
    changedCell_residualError_sq_le_weighted (Z a) hν t
  change (∫ a, ((Z a).residualError (s := s) hν t) ^ 2 ∂law D) ≤ _
  calc
    _ ≤ ∫ a, ∑ q, w q * F q (Z a) ^ 2 ∂law D := integral_mono hL hR hpoint
    _ = ∑ q, w q * ∫ a, F q (Z a) ^ 2 ∂law D := by
      rw [integral_finsetSum Finset.univ]
      · apply Finset.sum_congr rfl
        intro q _hq
        rw [integral_const_mul]
      · intro q _hq
        exact hint q

/-- A uniform cap on every literal tile residual passes to `e_V` with no loss
from the number of tiles. -/
theorem integral_cumulativeChangedCell_residualError_sq_le_of_tile_cap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    {ν s : ℝ} (hν : 0 < ν) (t K : ℝ)
    (htile : ∀ q : Fin N × Fin N,
      (∫ a, (24 * ((cumulativeChangedCellTileData
          D hfinite oldCut newCut N r hN hr a).oscillation q / ν +
          (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oscillation q ^ 2 /
            ν ^ 2) *
        (1 + (cumulativeChangedCellTileData
          D hfinite oldCut newCut N r hN hr a).cutoffHeight ^ 2 / s ^ 2) *
        ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldMatrix
          ν hν t q‖) ^ 2 ∂law D) ≤ K) :
    (∫ a, ((cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).residualError
      (s := s) hν t) ^ 2 ∂law D) ≤ K := by
  have h := integral_cumulativeChangedCell_residualError_sq_le_weighted
    D hfinite oldCut newCut N r hN hr (s := s) hν t
  apply h.trans
  calc
    _ ≤ ∑ _q : Fin N × Fin N,
        tileMass N (1 * r) hN (Nat.mul_pos (by norm_num) hr) * K := by
      exact Finset.sum_le_sum fun q _hq =>
        mul_le_mul_of_nonneg_left (htile q) (tileMass_nonneg _ _ _ _)
    _ = K := by rw [← Finset.sum_mul, sum_tileMass, one_mul]

/-- Integration of the literal gauge-square bound. -/
theorem integral_cumulativeChangedCell_gauge_sq_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (t : ℝ) :
    (∫ a, (24 * ((cumulativeChangedCellTileData
        D hfinite oldCut newCut N r hN hr a).cutoffHeight / s +
        (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).cutoffHeight ^ 2 /
          s ^ 2) *
        ((cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldAverage
          ν hν t).trace) ^ 2 ∂law D) ≤
      9216 * ∫ a, ((cumulativeChangedCellTileData
          D hfinite oldCut newCut N r hN hr a).cutoffHeight / s +
          (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).cutoffHeight ^ 2 /
            s ^ 2) ^ 2 *
        (1 + ‖(cumulativeChangedCellTileData
          D hfinite oldCut newCut N r hN hr a).oldAverage ν hν t - 1‖) ^ 2 ∂law D := by
  let Z := fun a => cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a
  let G : ChangedCellTileData N (1 * r) hN (Nat.mul_pos (by norm_num) hr) → ℝ :=
    fun A => 24 * (A.cutoffHeight / s + A.cutoffHeight ^ 2 / s ^ 2) *
      (A.oldAverage ν hν t).trace
  let B : ChangedCellTileData N (1 * r) hN (Nat.mul_pos (by norm_num) hr) → ℝ :=
    fun A => 9216 * (A.cutoffHeight / s + A.cutoffHeight ^ 2 / s ^ 2) ^ 2 *
      (1 + ‖A.oldAverage ν hν t - 1‖) ^ 2
  have hL := integrable_cumulativeChangedCell_comp
    D hfinite oldCut newCut N r hN hr (fun A => G A ^ 2)
  have hR := integrable_cumulativeChangedCell_comp
    D hfinite oldCut newCut N r hN hr B
  change Integrable (fun a => G (Z a) ^ 2) (law D) at hL
  change Integrable (fun a => B (Z a)) (law D) at hR
  have hpoint (a : Ω) : G (Z a) ^ 2 ≤ B (Z a) := changedCell_gauge_sq_le (Z a) hν hs t
  calc
    _ ≤ ∫ a, B (Z a) ∂law D := integral_mono hL hR hpoint
    _ = _ := by simp only [B, Z, mul_assoc, integral_const_mul]

/-- Stationarity identifies the normalized new-cutoff second moment on every
outer aligned tile with the standalone changed-cell moment. -/
theorem integral_outerTile_changedCell_normalizedCoarse_sq_eq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut M N r : ℕ) (hM : 0 < M) (hN : 0 < N) (hr : 0 < r)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (j : Fin M × Fin M) :
    (∫ a, ‖normalizedCellCoarse
        (smallSquare (N * r) (Nat.mul_pos hN hr))
        (restrictTileFace M (N * r) hM (Nat.mul_pos hN hr) j
          (actualCumulativeFineCell D hfinite newCut M N r hM hN hr a))
        ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) =
      ∫ a, ‖normalizedCellCoarse
        (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr))
        (cumulativeChangedCellTileData
          D hfinite oldCut newCut N r hN hr a).newField
        ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D := by
  let G := cumulativeAugmentedFaceField D hfinite newCut
  let Φ : (Rect.Face (smallSquare (N * r) (Nat.mul_pos hN hr)) → ℝ) → ℝ := fun g =>
    ‖normalizedCellCoarse (smallSquare (N * r) (Nat.mul_pos hN hr)) g ν hν t -
      ContinuousLinearMap.id ℝ Datum2‖ ^ 2
  have h := integral_restrictTileFace_anchoredAugmentedCellFaceData
    D M (N * r) hM (Nat.mul_pos hN hr) G Φ j
  simp only [Φ, G, actualCumulativeFineCell, cumulativeChangedCellTileData,
    largeSquare, smallSquare] at h ⊢
  have hV : partitionSquare (N * (1 * r)) (Nat.mul_pos hN (Nat.mul_pos (by norm_num) hr)) =
      partitionSquare (N * r) (Nat.mul_pos hN hr) := by
    simp [partitionSquare]
  rw [hV]
  exact h

/-- Any standalone changed-cell second-moment bound applies to every aligned
outer tile, with no tile-index factor. -/
theorem integral_outerTile_changedCell_normalizedCoarse_sq_le_of_base
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut M N r : ℕ) (hM : 0 < M) (hN : 0 < N) (hr : 0 < r)
    (ν : ℝ) (hν : 0 < ν) (t R : ℝ)
    (hbase : (∫ a, ‖normalizedCellCoarse
        (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr))
        (cumulativeChangedCellTileData
          D hfinite oldCut newCut N r hN hr a).newField
        ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ R)
    (j : Fin M × Fin M) :
    (∫ a, ‖normalizedCellCoarse
        (smallSquare (N * r) (Nat.mul_pos hN hr))
        (restrictTileFace M (N * r) hM (Nat.mul_pos hN hr) j
          (actualCumulativeFineCell D hfinite newCut M N r hM hN hr a))
        ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ R := by
  rw [integral_outerTile_changedCell_normalizedCoarse_sq_eq
    D hfinite oldCut newCut M N r hM hN hr ν hν t j]
  exact hbase

/-- The exact summed `herror` client.  The total area weight is one, so
transport from the standalone changed-cell estimate causes no cardinality
loss. -/
theorem integral_sum_outerTile_changedCell_normalizedCoarse_sq_le_of_base
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut M N r : ℕ) (hM : 0 < M) (hN : 0 < N) (hr : 0 < r)
    (ν : ℝ) (hν : 0 < ν) (t R : ℝ)
    (hbase : (∫ a, ‖normalizedCellCoarse
        (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr))
        (cumulativeChangedCellTileData
          D hfinite oldCut newCut N r hN hr a).newField
        ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ R) :
    (∫ a, ∑ j : Fin M × Fin M, tileMass M (N * r) hM (Nat.mul_pos hN hr) *
      ‖normalizedCellCoarse (smallSquare (N * r) (Nat.mul_pos hN hr))
        (restrictTileFace M (N * r) hM (Nat.mul_pos hN hr) j
          (actualCumulativeFineCell D hfinite newCut M N r hM hN hr a))
        ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ R := by
  let G := cumulativeAugmentedFaceField D hfinite newCut
  let U := largeSquare M (N * r) hM (Nat.mul_pos hN hr)
  let Q := smallSquare (N * r) (Nat.mul_pos hN hr)
  have hInt (j : Fin M × Fin M) : Integrable (fun a =>
      ‖normalizedCellCoarse Q
        (restrictTileFace M (N * r) hM (Nat.mul_pos hN hr) j
          (actualCumulativeFineCell D hfinite newCut M N r hM hN hr a))
        ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2) (law D) := by
    exact integrable_anchoredAugmentedCellFaceData_ofFiniteRange D G
      (cumulativeNormalized_finiteRange D hfinite newCut) U
      (fun v => ‖normalizedCellCoarse Q
        (restrictTileFace M (N * r) hM (Nat.mul_pos hN hr) j v) ν hν t -
          ContinuousLinearMap.id ℝ Datum2‖ ^ 2)
  have htile (j : Fin M × Fin M) :=
    integral_outerTile_changedCell_normalizedCoarse_sq_le_of_base
      D hfinite oldCut newCut M N r hM hN hr ν hν t R hbase j
  change (∫ a, ∑ j : Fin M × Fin M,
    tileMass M (N * r) hM (Nat.mul_pos hN hr) * ‖normalizedCellCoarse Q
      (restrictTileFace M (N * r) hM (Nat.mul_pos hN hr) j
        (actualCumulativeFineCell D hfinite newCut M N r hM hN hr a))
      ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ R
  calc
    _ = ∑ j : Fin M × Fin M, tileMass M (N * r) hM (Nat.mul_pos hN hr) *
        (∫ a, ‖normalizedCellCoarse Q
          (restrictTileFace M (N * r) hM (Nat.mul_pos hN hr) j
            (actualCumulativeFineCell D hfinite newCut M N r hM hN hr a))
          ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) := by
      rw [integral_finsetSum Finset.univ]
      · apply Finset.sum_congr rfl
        intro j _hj
        rw [integral_const_mul]
      · intro j _hj
        exact (hInt j).const_mul _
    _ ≤ ∑ _j : Fin M × Fin M, tileMass M (N * r) hM (Nat.mul_pos hN hr) * R := by
      exact Finset.sum_le_sum fun j _hj =>
        mul_le_mul_of_nonneg_left (htile j) (tileMass_nonneg _ _ _ _)
    _ = R := by rw [← Finset.sum_mul, sum_tileMass, one_mul]

end
end SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2
