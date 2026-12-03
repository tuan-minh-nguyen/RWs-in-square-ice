/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ContiguousCellNativeCovariance
import SquareIce.Analysis.CellChangedCutoffComparisonClient
import SquareIce.Analysis.O3TriadicCeldecClient

/-!
# Changed-cutoff matrix identification on contiguous cells

The cumulative old-cell average in `CellChangedCutoffComparison` is identified
with the normalized contiguous continuous-linear-map average, on the nose and
at each fixed checkerboard phase.  This is the `S_V` term in `celnewup`; no
new-cutoff error estimate is asserted by these identities alone.
-/

open scoped BigOperators InnerProductSpace ENNReal Matrix Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.O3ContiguousCellChangedMatrix

open SquareIce SquareIce.Environment Components InfiniteVolume TorusLimit
open SquareIce.TorusLimit.M7
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.O3ContiguousCellCanonicalMean
open SquareIce.ComponentBandBridge.O3ContiguousCellMatrixMoment
open SquareIce.ComponentBandBridge.O3ContiguousCellNativeCovariance
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open CumulativeSameField CumulativeFixedPhaseCeliso
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData.Client
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open SquareIce.RaySpinka.NativeCellCovariance SquareIce.RaySpinka.WholeRegionCovariance
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 8000000

/-- The area weight of one tile in an `N × N` square partition is exactly
`N⁻²`. -/
theorem tileMass_eq_inv_sq (N r : ℕ) (hN : 0 < N) (hr : 0 < r) :
    tileMass N r hN hr = ((N : ℝ) ^ 2)⁻¹ := by
  have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hrreal : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp only [tileMass, area, partitionSquare]
  push_cast
  field_simp [hNreal, hrreal]

/-- Restriction to a cumulative contiguous tile is definitionally the same
face field as the fixed-phase, zero-offset observable anchored by the
contiguous-grid construction. -/
theorem cumulativeChangedCellTileData_oldTile_eq_contiguousCell
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (σ : Phase) (ω : Environment) (q : Fin N × Fin N) :
    (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr (ω, σ)).oldTile q =
      augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite oldCut)
        (smallSquare (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr))
        ((ω, σ), 0)
        (cumulativeCellContiguousGrid
          (smallSquare (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr))
          (N := N) 0 q) := by
  let U := smallSquare (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)
  let G := cumulativeAugmentedFaceField D hfinite oldCut
  let z := tileTranslation q (1 * r)
  let grid := cumulativeCellContiguousGrid U (N := N) 0 q
  have hgrid : grid = z := by
    dsimp only [grid, z, U, cumulativeCellContiguousGrid, tileTranslation,
      smallSquare, partitionSquare]
    apply Prod.ext <;> norm_num [Int.cast_mul] <;> ring
  have hoff : offsetCast U z = 0 := by
    apply Prod.ext
    · change (((q.1.val * (1 * r) : ℕ) : ℤ) : ZMod (1 * r)) = 0
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
      exact ⟨q.1.val, by simp [mul_comm]⟩
    · change (((q.2.val * (1 * r) : ℕ) : ℤ) : ZMod (1 * r)) = 0
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
      exact ⟨q.2.val, by simp [mul_comm]⟩
  have hanch : cellAnchor U 0 grid = z := by
    rw [hgrid]
    have h := cellAnchor_translate U (0 : GridOffset U) z z
    rw [hoff, sub_zero, sub_self, cellAnchor_zero_zero, zero_add] at h
    exact h.symm
  change restrictTileFace N (1 * r) hN (Nat.mul_pos (by norm_num : 0 < 1) hr) q
    (anchoredAugmentedCellFaceData G
      (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num : 0 < 1) hr)) (ω, σ)) = _
  rw [restrictTileFace_anchoredAugmentedCellFaceData_eq_augTranslate
    N (1 * r) hN (Nat.mul_pos (by norm_num : 0 < 1) hr) G q (ω, σ)]
  funext f
  simp only [anchoredAugmentedCellFaceData_apply, augmentedCellFaceData_apply]
  rw [G.covariant]
  apply congrArg (G.toFun (ω, σ))
  calc
    ((f.1.val : ℤ), (f.2.val : ℤ)) + z = z + ((f.1.val : ℤ), (f.2.val : ℤ)) :=
      add_comm _ _
    _ = cellAnchor U 0 grid + ((f.1.val : ℤ), (f.2.val : ℤ)) := by rw [hanch]

/-- The literal old average `S_V` is the matrix of the normalized contiguous
operator average at every fixed phase. -/
theorem cumulativeChangedCell_oldAverage_eq_contiguousAverage
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (σ : Phase) (ω : Environment) :
    (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr (ω, σ)).oldAverage
        ν hν t =
      datum2OperatorMatrix4 (normalizedCellCoarse_contiguousGridAverage
        D hfinite oldCut σ (smallSquare (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr))
        0 (N := N) 0 ν hν t ω) := by
  ext i j
  simp only [ChangedCellTileData.oldAverage, convexCombination,
    ChangedCellTileData.oldMatrix, normalizedCellMatrix4,
    normalizedCellCoarse_contiguousGridAverage, datum2OperatorMatrix4,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_apply,
    smul_apply, real_inner_smul_right, inner_sum]
  simp_rw [tileMass_eq_inv_sq, cumulativeChangedCellTileData_oldTile_eq_contiguousCell
    D hfinite oldCut newCut N r hN hr σ ω]
  rw [Finset.mul_sum]

/-- The four-dimensional matrix norm of an operator represented in the native
orthonormal datum basis is bounded by sixteen times its operator norm.  The
loose constant is harmless for the manuscript's existential `C`; all sixteen
entries are retained. -/
theorem datum2OperatorMatrix4_norm_le_sixteen (T : Datum2 →L[ℝ] Datum2) :
    ‖datum2OperatorMatrix4 T‖ ≤ 16 * ‖T‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  have h := clm_norm_le_sum_abs_entry
    (EuclideanSpace.basisFun (Fin 4) ℝ)
    (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (datum2OperatorMatrix4 T))
  apply h.trans
  calc
    (∑ i, ∑ j, |inner ℝ ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
        ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (datum2OperatorMatrix4 T))
          ((EuclideanSpace.basisFun (Fin 4) ℝ) j))|) ≤
        ∑ _i : Fin 4, ∑ _j : Fin 4, ‖T‖ := by
      apply Finset.sum_le_sum
      intro i _hi
      apply Finset.sum_le_sum
      intro j _hj
      have hentry : inner ℝ ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
          ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (datum2OperatorMatrix4 T))
            ((EuclideanSpace.basisFun (Fin 4) ℝ) j)) =
        inner ℝ (datum2Basis (finSumFinEquiv.symm i))
          (T (datum2Basis (finSumFinEquiv.symm j))) := by
        simp [Matrix.inner_toEuclideanCLM, Matrix.mulVec, dotProduct,
          datum2OperatorMatrix4, EuclideanSpace.basisFun_apply]
      rw [hentry]
      have hop := T.le_opNorm (datum2Basis (finSumFinEquiv.symm j))
      have hb : ‖datum2Basis (finSumFinEquiv.symm i)‖ = 1 :=
        datum2Basis.norm_eq_one _
      have hbj : ‖datum2Basis (finSumFinEquiv.symm j)‖ = 1 :=
        datum2Basis.norm_eq_one _
      calc
        |inner ℝ (datum2Basis (finSumFinEquiv.symm i))
            (T (datum2Basis (finSumFinEquiv.symm j)))| ≤
            ‖datum2Basis (finSumFinEquiv.symm i)‖ *
              ‖T (datum2Basis (finSumFinEquiv.symm j))‖ :=
          abs_real_inner_le_norm _ _
        _ = ‖T (datum2Basis (finSumFinEquiv.symm j))‖ := by rw [hb, one_mul]
        _ ≤ ‖T‖ * ‖datum2Basis (finSumFinEquiv.symm j)‖ := hop
        _ = ‖T‖ := by rw [hbj, mul_one]
    _ = 16 * ‖T‖ := by simp; ring

/-- Subtracting the identity commutes with the native matrix representation. -/
theorem datum2OperatorMatrix4_sub_id (T : Datum2 →L[ℝ] Datum2) :
    datum2OperatorMatrix4 T - 1 =
      datum2OperatorMatrix4 (T - ContinuousLinearMap.id ℝ Datum2) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [datum2OperatorMatrix4, sub_apply,
      ContinuousLinearMap.id_apply, inner_sub_right]
  · have hij : (finSumFinEquiv (m := 2) (n := 2)).symm i ≠
        (finSumFinEquiv (m := 2) (n := 2)).symm j := by
      intro he
      exact h ((finSumFinEquiv (m := 2) (n := 2)).symm.injective he)
    simp [datum2OperatorMatrix4, h, hij, sub_apply,
      ContinuousLinearMap.id_apply, inner_sub_right]

/-- The contiguous normalized operator square is integrable on each fixed
phase fibre.  Finite range of the literal large cell supplies the whole
operator statistic, including its finite matrix average. -/
theorem integrable_cumulativeChanged_contiguousAverage_sub_id_sq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (σ : Phase) (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    Integrable (fun ω => ‖normalizedCellCoarse_contiguousGridAverage
      D hfinite oldCut σ (smallSquare (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr))
      0 (N := N) 0 ν hν t ω - ContinuousLinearMap.id ℝ Datum2‖ ^ 2) D.π := by
  let U := smallSquare (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)
  let V := largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num : 0 < 1) hr)
  let G := cumulativeAugmentedFaceField D hfinite oldCut
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite oldCut
  let A := phaseCellDataFixedMapOfFiniteRange G hrange σ V 0 0
  let Φ : (Rect.Face V → ℝ) → ℝ := fun v =>
    ‖(((N : ℝ) ^ 2)⁻¹) • ∑ q : Fin N × Fin N,
      normalizedCellCoarse U (restrictTileFace N (1 * r) hN
        (Nat.mul_pos (by norm_num : 0 < 1) hr) q v) ν hν t -
      ContinuousLinearMap.id ℝ Datum2‖ ^ 2
  have heq (ω : Environment) :
      ‖normalizedCellCoarse_contiguousGridAverage D hfinite oldCut σ U 0 (N := N) 0
        ν hν t ω - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 =
      Φ (anchoredAugmentedCellFaceData G V (ω, σ)) := by
    apply congrArg (fun X : Datum2 →L[ℝ] Datum2 => ‖X‖ ^ 2)
    apply ContinuousLinearMap.ext
    intro X
    simp only [sub_apply, ContinuousLinearMap.id_apply,
      normalizedCellCoarse_contiguousGridAverage, smul_apply, sum_apply]
    have hsum :
        (∑ q : Fin N × Fin N, (normalizedCellCoarse U
          (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite oldCut) U
            ((ω, σ), 0) (cumulativeCellContiguousGrid U 0 q)) ν hν t) X) =
        ∑ q : Fin N × Fin N, (normalizedCellCoarse U
          (restrictTileFace N (1 * r) hN (Nat.mul_pos (by norm_num : 0 < 1) hr) q
            (anchoredAugmentedCellFaceData G V (ω, σ))) ν hν t) X := by
      apply Finset.sum_congr rfl
      intro q _hq
      rw [← cumulativeChangedCellTileData_oldTile_eq_contiguousCell
        D hfinite oldCut oldCut N r hN hr σ ω q]
      rfl
    rw [hsum]
  rw [show (fun ω => ‖normalizedCellCoarse_contiguousGridAverage
      D hfinite oldCut σ U 0 (N := N) 0 ν hν t ω -
        ContinuousLinearMap.id ℝ Datum2‖ ^ 2) =
    (fun ω => Φ (A.toFun ω)) from by
      funext ω
      exact heq ω]
  exact A.integrable_comp Φ

/-- Literal fixed-phase `S_V` second moment on the actual changed-cell tile
partition.  All matrix/canonical-mean/local-moment inputs are discharged.  The
native whole-support disagreement rate and exterior geometry remain explicit;
the changed-cutoff gauge and residual moments are deliberately not claimed. -/
theorem coherent_native_cumulativeChangedCell_oldAverage_sub_one_sq
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (L : ℝ) (hL : 0 ≤ L) (oldCut newCut : ℕ) {r : ℕ} (hr : 0 < r) (hrOdd : Odd r)
    {N : ℕ} (hN : Odd N) (d : ℕ)
    {T Crate α : ℝ} (hCrate : 0 ≤ Crate) (hα : 0 ≤ α)
    (hT : 1 ≤ T) (hTN : T ≤ (N : ℝ))
    (hd : Real.sqrt ((N : ℝ) * T) ≤ (d : ℝ))
    (hd' : (d : ℝ) ≤ Real.sqrt ((N : ℝ) * T) + 1)
    (ν : ℝ) (hν : 1 ≤ ν) (t : ℝ)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) oldCut)
      (Nat.mul_pos (by norm_num : 0 < 1) hr) ν (by linarith)))⁻¹)
    (hscale : (oldCut + 1 : ℝ) ≤ L * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) oldCut)
      (Nat.mul_pos (by norm_num : 0 < 1) hr) ν (by linarith))) ^ 2)
    (σ : Phase) (μ : ProbabilityMeasure ProperColoring)
    (hμ : Measure.map environmentOfColoring (μ : Measure ProperColoring) = D.π)
    (Sc : Set Lattice) (rc : Lattice → ℝ)
    (c : NativeColoringExteriorCoupling μ Sc rc)
    (hsep : ∀ q q' : Fin N × Fin N, ∀ z : Lattice,
      |(cellAnchor (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)) 0
          (cumulativeCellContiguousGrid (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr))
            (N := N) 0 q') - z).1| ≤ 1 →
      |(cellAnchor (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)) 0
          (cumulativeCellContiguousGrid (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr))
            (N := N) 0 q') - z).2| ≤ 1 →
      ∀ v ∈ arrowObservationBox z
        (max (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)).m (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)).n + 1 + 2 ^ oldCut + 1),
        v ∈ Set.univ \ arrowUnsupportedBy Sc)
    (hrate : ∀ q : Fin N × Fin N, ∀ z : Lattice,
      |(cellAnchor (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)) 0
          (cumulativeCellContiguousGrid (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr))
            (N := N) 0 q) - z).1| ≤ 1 →
      |(cellAnchor (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)) 0
          (cumulativeCellContiguousGrid (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr))
            (N := N) 0 q) - z).2| ≤ 1 →
      (c.law : Measure (ProperColoring × ProperColoring)).real
        (finiteColoringDisagreement
          ((arrowObservationBox z
            (max (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)).m (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)).n + 1 + 2 ^ oldCut + 1)).biUnion
            arrowColorSupport)) ≤ Crate * (T / (d : ℝ)) ^ α) :
    let hν0 : 0 < ν := by linarith
    let fairM := fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) oldCut)
        (Nat.mul_pos (by norm_num : 0 < 1) hr) ν hν0
    let s := meanCellInverseFlux fairM
    ∃ Cb Cm Cf : ℝ, 0 < Cb ∧ 0 < Cm ∧ 0 < Cf ∧
      (∫ ω, ‖(cumulativeChangedCellTileData D (actualOddFiniteField D E hradius)
          oldCut newCut N r hN.pos hr (ω, σ)).oldAverage ν hν0 t - 1‖ ^ 2 ∂D.π) ≤
        65536 * (26 * (((18 + 128 * Cb * L ^ 2) * s ^ 2) +
            2 * Crate ^ (1 - 2 / (4 : ℝ)) *
              (Real.sqrt (648 + 32768 * Cf * L ^ 4) * s ^ 2)) *
            (T / (N : ℝ)) ^ (min 1 ((α * (1 - 2 / (4 : ℝ))) / 2)) +
          (meanCellDefect fairM / 2 +
            (Real.sqrt (Real.sqrt (648 + 32768 * Cm * L ^ 4)) * s) /
              (N : ℝ) ^ 2) ^ 2) := by
  dsimp only
  let hν0 : 0 < ν := by linarith
  let h1r : 0 < 1 * r := Nat.mul_pos (by norm_num : 0 < 1) hr
  let U0 := smallSquare (1 * r) h1r
  let U := squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)
  have hUsq : U0 = U := by rfl
  have h1rOdd : Odd (1 * r) := by simpa using hrOdd
  obtain ⟨Cb, Cm, Cf, hCb, hCm, hCf, hout⟩ :=
    coherent_native_normalizedCellCoarse_contiguousGridAverage_sub_id_sq_of_nativeColoring_whole
      D E hradius hcross S hreflect htrans hrev L hL oldCut h1r h1rOdd σ 0 0 hN d
      hCrate hα hT hTN hd hd' ν hν t hts hscale μ hμ Sc rc c hsep hrate
  refine ⟨Cb, Cm, Cf, hCb, hCm, hCf, ?_⟩
  have hpoint (ω : Environment) :
      ‖(cumulativeChangedCellTileData D (actualOddFiniteField D E hradius)
        oldCut newCut N r hN.pos hr (ω, σ)).oldAverage ν hν0 t - 1‖ ^ 2 ≤
      256 * ‖normalizedCellCoarse_contiguousGridAverage
        D (actualOddFiniteField D E hradius) oldCut σ U 0 (N := N) 0 ν hν0 t ω -
          ContinuousLinearMap.id ℝ Datum2‖ ^ 2 := by
    rw [← hUsq]
    rw [cumulativeChangedCell_oldAverage_eq_contiguousAverage
      D (actualOddFiniteField D E hradius) oldCut newCut N r hN.pos hr ν hν0 t σ ω]
    rw [datum2OperatorMatrix4_sub_id]
    have hn := datum2OperatorMatrix4_norm_le_sixteen
      (normalizedCellCoarse_contiguousGridAverage
        D (actualOddFiniteField D E hradius) oldCut σ U0 0 (N := N) 0 ν hν0 t ω -
          ContinuousLinearMap.id ℝ Datum2)
    have hs := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (norm_nonneg _))).mpr hn
    calc
      _ ≤ (16 * ‖normalizedCellCoarse_contiguousGridAverage
          D (actualOddFiniteField D E hradius) oldCut σ U0 0 (N := N) 0 ν hν0 t ω -
            ContinuousLinearMap.id ℝ Datum2‖) ^ 2 := hs
      _ = _ := by ring
  have hInt0 := integrable_cumulativeChanged_contiguousAverage_sub_id_sq
    D (actualOddFiniteField D E hradius) oldCut N r hN.pos hr σ ν hν0 t
  have hInt : Integrable (fun ω => ‖normalizedCellCoarse_contiguousGridAverage
      D (actualOddFiniteField D E hradius) oldCut σ U 0 (N := N) 0 ν hν0 t ω -
        ContinuousLinearMap.id ℝ Datum2‖ ^ 2) D.π := by
    rw [← hUsq]
    exact hInt0
  calc
    _ ≤ ∫ ω, 256 * ‖normalizedCellCoarse_contiguousGridAverage
        D (actualOddFiniteField D E hradius) oldCut σ U 0 (N := N) 0 ν hν0 t ω -
          ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂D.π :=
      integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
        (hInt.const_mul 256) (ae_of_all _ hpoint)
    _ = 256 * ∫ ω, ‖normalizedCellCoarse_contiguousGridAverage
        D (actualOddFiniteField D E hradius) oldCut σ U 0 (N := N) 0 ν hν0 t ω -
          ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂D.π := by rw [integral_const_mul]
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left hout (by norm_num : (0 : ℝ) ≤ 256)
      simpa only [U] using hm.trans_eq (by ring)

end
end SquareIce.ComponentBandBridge.O3ContiguousCellChangedMatrix
