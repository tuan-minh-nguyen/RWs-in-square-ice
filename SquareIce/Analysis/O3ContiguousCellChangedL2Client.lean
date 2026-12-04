/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ContiguousCellChangedL2

/-! Native two-phase client of the changed-cell second-moment assembly. -/

open scoped BigOperators InnerProductSpace ENNReal Matrix Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2Client

open SquareIce SquareIce.Environment Components InfiniteVolume TorusLimit
open SquareIce.TorusLimit.M7
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ContiguousCellCanonicalMean
open SquareIce.ComponentBandBridge.O3ContiguousCellMatrixMoment
open SquareIce.ComponentBandBridge.O3ContiguousCellNativeCovariance
open SquareIce.ComponentBandBridge.O3ContiguousCellChangedMatrix
open SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open CumulativeSameField CumulativeFixedPhaseCeliso
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.RaySpinka.NativeCellCovariance SquareIce.RaySpinka.WholeRegionCovariance
open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData.Client
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- Exact right-hand side of the accepted native fixed-phase contiguous
old-average estimate, with its real mean defect and scale made explicit. -/
noncomputable def nativeContiguousOldAverageBound
    (Cb Cm Cf L s Crate T N α δ : ℝ) : ℝ :=
  65536 * (26 * (((18 + 128 * Cb * L ^ 2) * s ^ 2) +
      2 * Crate ^ (1 - 2 / (4 : ℝ)) *
        (Real.sqrt (648 + 32768 * Cf * L ^ 4) * s ^ 2)) *
      (T / N) ^ (min 1 ((α * (1 - 2 / (4 : ℝ))) / 2)) +
    (δ / 2 + (Real.sqrt (Real.sqrt (648 + 32768 * Cm * L ^ 4)) * s) / N ^ 2) ^ 2)

/-- The exact native estimate is monotone in its three positive moment
constants.  This is used only to combine the two checkerboard phases. -/
theorem nativeContiguousOldAverageBound_mono
    {Cb Cm Cf Cb' Cm' Cf' L s Crate T N α δ : ℝ}
    (hCb : Cb ≤ Cb') (hCm : Cm ≤ Cm') (hCf : Cf ≤ Cf')
    (hs : 0 ≤ s) (hCrate : 0 ≤ Crate)
    (hT : 0 ≤ T) (hN : 0 < N) (hδ : 0 ≤ δ) :
    nativeContiguousOldAverageBound Cb Cm Cf L s Crate T N α δ ≤
      nativeContiguousOldAverageBound Cb' Cm' Cf' L s Crate T N α δ := by
  have hbmul := mul_le_mul_of_nonneg_right hCb (sq_nonneg L)
  have hcmul := mul_le_mul_of_nonneg_right hCm (sq_nonneg (L ^ 2))
  have hfmul := mul_le_mul_of_nonneg_right hCf (sq_nonneg (L ^ 2))
  have hb : (18 + 128 * Cb * L ^ 2) * s ^ 2 ≤
      (18 + 128 * Cb' * L ^ 2) * s ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
    nlinarith
  have hfbase : 648 + 32768 * Cf * L ^ 4 ≤ 648 + 32768 * Cf' * L ^ 4 := by
    nlinarith
  have hf := Real.sqrt_le_sqrt hfbase
  have hfcov : 2 * Crate ^ (1 - 2 / (4 : ℝ)) *
      (Real.sqrt (648 + 32768 * Cf * L ^ 4) * s ^ 2) ≤
      2 * Crate ^ (1 - 2 / (4 : ℝ)) *
        (Real.sqrt (648 + 32768 * Cf' * L ^ 4) * s ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2 * Crate ^ (1 - 2 / (4 : ℝ)))
    exact mul_le_mul_of_nonneg_right hf (sq_nonneg s)
  have hmix : 26 * (((18 + 128 * Cb * L ^ 2) * s ^ 2) +
      2 * Crate ^ (1 - 2 / (4 : ℝ)) *
        (Real.sqrt (648 + 32768 * Cf * L ^ 4) * s ^ 2)) *
      (T / N) ^ (min 1 ((α * (1 - 2 / (4 : ℝ))) / 2)) ≤
      26 * (((18 + 128 * Cb' * L ^ 2) * s ^ 2) +
        2 * Crate ^ (1 - 2 / (4 : ℝ)) *
          (Real.sqrt (648 + 32768 * Cf' * L ^ 4) * s ^ 2)) *
        (T / N) ^ (min 1 ((α * (1 - 2 / (4 : ℝ))) / 2)) := by
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (div_nonneg hT hN.le) _)
    exact mul_le_mul_of_nonneg_left (add_le_add hb hfcov) (by norm_num : (0 : ℝ) ≤ 26)
  have hmbase : 648 + 32768 * Cm * L ^ 4 ≤ 648 + 32768 * Cm' * L ^ 4 := by
    nlinarith
  have hmroot : Real.sqrt (Real.sqrt (648 + 32768 * Cm * L ^ 4)) ≤
      Real.sqrt (Real.sqrt (648 + 32768 * Cm' * L ^ 4)) :=
    Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hmbase)
  have hmnum := mul_le_mul_of_nonneg_right hmroot hs
  have hm : (Real.sqrt (Real.sqrt (648 + 32768 * Cm * L ^ 4)) * s) / N ^ 2 ≤
      (Real.sqrt (Real.sqrt (648 + 32768 * Cm' * L ^ 4)) * s) / N ^ 2 := by
    have hi := mul_le_mul_of_nonneg_right hmnum (inv_nonneg.mpr (sq_nonneg N))
    simpa only [div_eq_mul_inv] using hi
  have hleft : 0 ≤ δ / 2 +
      (Real.sqrt (Real.sqrt (648 + 32768 * Cm * L ^ 4)) * s) / N ^ 2 := by positivity
  have hmean : (δ / 2 +
      (Real.sqrt (Real.sqrt (648 + 32768 * Cm * L ^ 4)) * s) / N ^ 2) ^ 2 ≤
      (δ / 2 + (Real.sqrt (Real.sqrt (648 + 32768 * Cm' * L ^ 4)) * s) / N ^ 2) ^ 2 :=
    (sq_le_sq₀ hleft (by positivity)).mpr (add_le_add_right hm _)
  unfold nativeContiguousOldAverageBound
  exact mul_le_mul_of_nonneg_left (add_le_add hmix hmean)
    (by norm_num : (0 : ℝ) ≤ 65536)

/-- Native fixed-phase old-average estimates integrated over the actual fair
phase.  `hsep` and `hrate` remain the literal whole-support colouring-coupling
inputs; no fixed-phase bound is relabelled as a full-law result. -/
theorem coherent_native_cumulativeChangedCell_oldAverage_sub_one_sq_phaseIntegrated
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
    (μ : ProbabilityMeasure ProperColoring)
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
        (max (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)).m
          (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)).n + 1 + 2 ^ oldCut + 1),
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
            (max (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)).m
              (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)).n + 1 + 2 ^ oldCut + 1)).biUnion
            arrowColorSupport)) ≤ Crate * (T / (d : ℝ)) ^ α) :
    let hν0 : 0 < ν := by linarith
    let fairM := fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) oldCut)
        (Nat.mul_pos (by norm_num : 0 < 1) hr) ν hν0
    let s := meanCellInverseFlux fairM
    ∃ Cb Cm Cf : ℝ, 0 < Cb ∧ 0 < Cm ∧ 0 < Cf ∧
      (∫ a, ‖(cumulativeChangedCellTileData D (actualOddFiniteField D E hradius)
          oldCut newCut N r hN.pos hr a).oldAverage ν hν0 t - 1‖ ^ 2 ∂law D) ≤
        nativeContiguousOldAverageBound Cb Cm Cf L s Crate T (N : ℝ) α
          (meanCellDefect fairM) := by
  dsimp only
  let hν0 : 0 < ν := by linarith
  let fairM := fairPhaseMeanCellMatrix D
    (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) oldCut)
      (Nat.mul_pos (by norm_num : 0 < 1) hr) ν hν0
  let s := meanCellInverseFlux fairM
  have h1rOdd : Odd (1 * r) := by simpa using hrOdd
  have hmoment (σ : Phase) :=
    coherent_native_cumulativeChangedCell_oldAverage_sub_one_sq
      D E hradius hcross S hreflect htrans hrev L hL oldCut newCut hr hrOdd hN d
      hCrate hα hT hTN hd hd' ν hν t hts hscale σ μ hμ Sc rc c hsep hrate
  choose Cb Cm Cf hCb hCm hCf hout using hmoment
  let Cb' := max (Cb 0) (Cb 1)
  let Cm' := max (Cm 0) (Cm 1)
  let Cf' := max (Cf 0) (Cf 1)
  obtain ⟨hd0, _hq, hνs, _hM⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D (actualOddFiniteField D E hradius) hreflect htrans hrev oldCut
    (Nat.mul_pos (by norm_num : 0 < 1) hr) ν hν0
  have hs : 0 ≤ s := le_trans (by linarith : (0 : ℝ) ≤ ν) hνs
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN.pos
  have hT0 : 0 ≤ T := by linarith
  have hmono (σ : Phase) :
      nativeContiguousOldAverageBound (Cb σ) (Cm σ) (Cf σ) L s Crate T (N : ℝ) α
          (meanCellDefect fairM) ≤
        nativeContiguousOldAverageBound Cb' Cm' Cf' L s Crate T (N : ℝ) α
          (meanCellDefect fairM) := by
    apply nativeContiguousOldAverageBound_mono _ _ _ hs hCrate hT0 hNpos hd0
    · fin_cases σ
      · exact le_max_left _ _
      · exact le_max_right _ _
    · fin_cases σ
      · exact le_max_left _ _
      · exact le_max_right _ _
    · fin_cases σ
      · exact le_max_left _ _
      · exact le_max_right _ _
  refine ⟨Cb', Cm', Cf',
    (hCb 0).trans_le (le_max_left _ _), (hCm 0).trans_le (le_max_left _ _),
    (hCf 0).trans_le (le_max_left _ _), ?_⟩
  apply integral_cumulativeChangedCell_oldAverage_sub_one_sq_le_of_phase
    D (actualOddFiniteField D E hradius) oldCut newCut N r hN.pos hr ν hν0 t
      (nativeContiguousOldAverageBound Cb' Cm' Cf' L s Crate T (N : ℝ) α
        (meanCellDefect fairM))
  intro σ
  calc
    (∫ ω, ‖(cumulativeChangedCellTileData D (actualOddFiniteField D E hradius)
        oldCut newCut N r hN.pos hr (ω, σ)).oldAverage ν hν0 t - 1‖ ^ 2 ∂D.π) ≤
        nativeContiguousOldAverageBound (Cb σ) (Cm σ) (Cf σ) L s Crate T (N : ℝ) α
          (meanCellDefect fairM) := by
      simpa only [nativeContiguousOldAverageBound, fairM, s] using hout σ
    _ ≤ _ := hmono σ

/-- Actual native changed-cell `herror` assembly on the full fair-phase law.
The old-average term is supplied by the two-phase native client.  The gauge
and residual second moments remain literal integrals; this is not yet the
manuscript's final numerical `C * [d + (log s)^2 / s]` absorption. -/
theorem coherent_native_cumulativeChangedCell_normalizedCoarse_herror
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
    (μ : ProbabilityMeasure ProperColoring)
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
        (max (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)).m
          (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)).n + 1 + 2 ^ oldCut + 1),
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
            (max (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)).m
              (squareRect (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr)).n + 1 + 2 ^ oldCut + 1)).biUnion
            arrowColorSupport)) ≤ Crate * (T / (d : ℝ)) ^ α) :
    let hν0 : 0 < ν := by linarith
    let fairM := fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) oldCut)
        (Nat.mul_pos (by norm_num : 0 < 1) hr) ν hν0
    let s := meanCellInverseFlux fairM
    ∃ Cb Cm Cf : ℝ, 0 < Cb ∧ 0 < Cm ∧ 0 < Cf ∧
      (∫ a, ‖normalizedCellCoarse
          (largeSquare N (1 * r) hN.pos (Nat.mul_pos (by norm_num) hr))
          (cumulativeChangedCellTileData D (actualOddFiniteField D E hradius)
            oldCut newCut N r hN.pos hr a).newField ν hν0 t -
          ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤
        768 * (nativeContiguousOldAverageBound Cb Cm Cf L s Crate T (N : ℝ) α
            (meanCellDefect fairM) +
          (∫ a, (24 * ((cumulativeChangedCellTileData D (actualOddFiniteField D E hradius)
              oldCut newCut N r hN.pos hr a).cutoffHeight / s +
              (cumulativeChangedCellTileData D (actualOddFiniteField D E hradius)
                oldCut newCut N r hN.pos hr a).cutoffHeight ^ 2 / s ^ 2) *
              ((cumulativeChangedCellTileData D (actualOddFiniteField D E hradius)
                oldCut newCut N r hN.pos hr a).oldAverage ν hν0 t).trace) ^ 2
            ∂law D) +
          (∫ a, ((cumulativeChangedCellTileData D (actualOddFiniteField D E hradius)
            oldCut newCut N r hN.pos hr a).residualError (s := s) hν0 t) ^ 2
            ∂law D)) := by
  dsimp only
  let hν0 : 0 < ν := by linarith
  let fairM := fairPhaseMeanCellMatrix D
    (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) oldCut)
      (Nat.mul_pos (by norm_num : 0 < 1) hr) ν hν0
  let s := meanCellInverseFlux fairM
  obtain ⟨Cb, Cm, Cf, hCb, hCm, hCf, hA⟩ :=
    coherent_native_cumulativeChangedCell_oldAverage_sub_one_sq_phaseIntegrated
      D E hradius hcross S hreflect htrans hrev L hL oldCut newCut hr hrOdd hN d
      hCrate hα hT hTN hd hd' ν hν t hts hscale μ hμ Sc rc c hsep hrate
  obtain ⟨_hd₀, _hq, hνs, _hM⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D (actualOddFiniteField D E hradius) hreflect htrans hrev oldCut
    (Nat.mul_pos (by norm_num : 0 < 1) hr) ν hν0
  have hs : 0 < s := by linarith
  have ht : t ≠ 0 := by
    intro ht0
    subst t
    have hz : (0 : ℝ) = s⁻¹ := by simpa using hts
    exact (inv_ne_zero (ne_of_gt hs)) hz.symm
  refine ⟨Cb, Cm, Cf, hCb, hCm, hCf, ?_⟩
  exact integral_cumulativeChangedCell_normalizedCoarse_sub_one_sq_le_of_oldAverage
    D (actualOddFiniteField D E hradius) oldCut newCut N r hN.pos hr hν0 hs ht
      (s := s) hts _ hA

end
end SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2Client
