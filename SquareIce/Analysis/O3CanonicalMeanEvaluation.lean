import SquareIce.Analysis.O3ContiguousCellCanonicalMean
import SquareIce.InfiniteVolume.NativeNormalizedCoarseFourth
import SquareIce.Components.ComponentNormalizedProtectiveTail
import SquareIce.Probability.RaySpinkaNativeCellCovariance

open scoped BigOperators InnerProductSpace ENNReal Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.O3CanonicalMeanEvaluation

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.O3ActualCellMixingAverage
open SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean
open SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation
open SquareIce.ComponentBandBridge.O3ChangingCellMeanMatrix
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixing
open SquareIce.ComponentBandBridge.O3ContiguousCellCanonicalMean
open CumulativeFairResidual CumulativeSameField CumulativeFixedPhaseCeliso
open RawCumulativeMeanCellCorrection
open SquareIce.CelisoReflection SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open SquareIce.CelisoDuality.AESaturatedSameField
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- At the manuscript normalization the canonical defect is exactly `d / 2`. -/
theorem normalizedMeanCellErrorBound_fixedBandCelisoDiagonal
    {s d t : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (_ht : t ≠ 0)
    (hts : t ^ 2 = s⁻¹) :
    normalizedMeanCellErrorBound (fixedBandCelisoDiagonal s d) t = d / 2 := by
  have hs0 : s ≠ 0 := hs.ne'
  have hti : (t⁻¹) ^ 2 = s := by
    calc
      (t⁻¹) ^ 2 = (t ^ 2)⁻¹ := inv_pow t 2
      _ = (s⁻¹)⁻¹ := by rw [hts]
      _ = s := inv_inv s
  have hpp : t ^ 2 * (s * (1 + d / 2)) - 1 = d / 2 := by
    rw [hts]
    field_simp [hs0]
    ring
  have hqq : (t⁻¹) ^ 2 * s⁻¹ - 1 = 0 := by
    rw [hti, mul_inv_cancel₀ hs0, sub_self]
  simp only [normalizedMeanCellErrorBound, meanCellPP00, meanCellQQ00,
    fixedBandCelisoDiagonal, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, ite_true, mul_one, hpp, hqq, abs_zero,
    abs_of_nonneg (show 0 ≤ d / 2 by positivity)]
  exact max_eq_left (by positivity)

/-- Variant taking the matrix-normalization premiss used by the grid theorem. -/
theorem normalizedMeanCellErrorBound_eq_defect_half_of_celiso
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    {s d t : ℝ} (hM : M = fixedBandCelisoDiagonal s d)
    (hs : 0 < s) (hd : 0 ≤ d) (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹) :
    normalizedMeanCellErrorBound M t = d / 2 := by
  subst M
  exact normalizedMeanCellErrorBound_fixedBandCelisoDiagonal hs hd ht hts

/-- Exact evaluation for the actual fair cumulative mean-cell matrix. -/
theorem cumulativeNormalized_fair_normalizedMeanCellErrorBound
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell) (ν : ℝ) (hν : 0 < ν)
    (t : ℝ)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν))⁻¹) :
    normalizedMeanCellErrorBound (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) t =
      meanCellDefect (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) / 2 := by
  let M := fairPhaseMeanCellMatrix D
    (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν
  let s := meanCellInverseFlux M
  let d := meanCellDefect M
  obtain ⟨hd, hq, hνs, hM⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D hfinite hreflect htrans hrev Ncut hNcell ν hν
  have hs : 0 < s := hν.trans_le hνs
  have ht : t ≠ 0 := by
    intro ht
    subst t
    norm_num at hts
    have : 0 < s⁻¹ := inv_pos.mpr hs
    change (0 : ℝ) = s at hts
    linarith
  exact normalizedMeanCellErrorBound_eq_defect_half_of_celiso M hM hs hd ht hts

/-- Literal odd contiguous-grid client after canonical evaluation. -/
theorem abs_cumulativeNormalizedMean_contiguousGrid_sub_one_le_defect_add_imbalance
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell) (hcellOdd : Odd Ncell)
    (σ : Phase) (θ : GridOffset (squareRect Ncell hNcell)) (x₀ : Lattice)
    {N : ℕ} (hN : Odd N) (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    {Q : Datum2} (hQ : ‖Q‖ = 1)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν))⁻¹) :
    let U := squareRect Ncell hNcell
    let F := normalizedUnitCellQuadratic U ν hν t Q
    let M : Phase → ℝ := fun τ => cumulativeCellObservableMean D hfinite Ncut τ U θ F x₀
    let fairM := fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν
    |(((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
        cumulativeCellObservableMean D hfinite Ncut σ U θ F
          (cumulativeCellContiguousGrid U (N := N) x₀ q) - 1| ≤
      meanCellDefect fairM / 2 + |M 0 - M 1| / (2 * (N : ℝ) ^ 2) := by
  let U := squareRect Ncell hNcell
  let F := normalizedUnitCellQuadratic U ν hν t Q
  let fairM := fairPhaseMeanCellMatrix D
    (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν
  let s := meanCellInverseFlux fairM
  let d := meanCellDefect fairM
  obtain ⟨hd, hq, hνs, hM⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D hfinite hreflect htrans hrev Ncut hNcell ν hν
  have hs : 0 < s := hν.trans_le hνs
  have ht : t ≠ 0 := by
    intro ht
    subst t
    norm_num at hts
    have : 0 < s⁻¹ := inv_pos.mpr hs
    change (0 : ℝ) = s at hts
    linarith
  have heval : normalizedMeanCellErrorBound fairM t = d / 2 :=
    normalizedMeanCellErrorBound_eq_defect_half_of_celiso fairM hM hs hd ht hts
  have hmain := abs_cumulativeNormalizedMean_contiguousGrid_sub_one_le
    D hfinite Ncut hNcell hcellOdd σ θ x₀ hN ν hν t hQ hM
  change |(((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
      cumulativeCellObservableMean D hfinite Ncut σ U θ F
        (cumulativeCellContiguousGrid U (N := N) x₀ q) - 1| ≤
    normalizedMeanCellErrorBound fairM t + _ at hmain
  simpa only [heval, fairM, d] using hmain

/-- The absolute first moment is bounded by the fourth root of the fourth
moment on a probability space. -/
theorem abs_integral_le_sqrt_sqrt_integral_four_of_memLp
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f 4 μ) :
    |∫ a, f a ∂μ| ≤ Real.sqrt (Real.sqrt (∫ a, f a ^ 4 ∂μ)) := by
  have hf2 : Integrable (fun a => f a ^ 2) μ :=
    (hf.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  have hcs := InfiniteVolume.StationaryCellTrial.abs_integral_le_sqrt_integral_mul_sqrt_integral
    (μ := μ) (e := f) (A := fun a => f a ^ 2) (B := fun _ => (1 : ℝ))
    hf2 (integrable_const 1)
    (ae_of_all _ fun a => sq_nonneg (f a))
    (ae_of_all _ fun _ => zero_le_one)
    (ae_of_all _ fun a => by simp [Real.sqrt_sq_eq_abs])
  have hfirst : |∫ a, f a ∂μ| ≤ Real.sqrt (∫ a, f a ^ 2 ∂μ) := by
    simpa using hcs
  have hsecond : (∫ a, f a ^ 2 ∂μ) ≤ Real.sqrt (∫ a, f a ^ 4 ∂μ) := by
    have h := ComponentNormalized.ProtectiveTail.integral_sq_le_sqrt_integral_four_mul_sqrt_measureReal_compl
      hf (G := (∅ : Set Ω)) MeasurableSet.empty (by simp)
    simpa using h
  exact hfirst.trans (Real.sqrt_le_sqrt hsecond)

/-- First-moment cap for a fixed phase of the actual normalized cumulative
quadratic, inherited from its coherent fourth-moment estimate. -/
theorem coherent_native_normalizedCellQuadratic_mean_fourthRoot_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L) (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x₀ : Lattice) (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (t : ℝ) (hts : t ^ 2 = s⁻¹) (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : Datum2, ‖Q‖ = 1 →
      |cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
        Ncut σ U θ (normalizedUnitCellQuadratic U ν (by linarith) t Q) x₀| ≤
        Real.sqrt (Real.sqrt ((648 + 32768 * C * L ^ 4) * s ^ 4)) := by
  obtain ⟨C, hC, hfourth⟩ :=
    NativeNormalizedCoarseFourth.coherent_native_normalizedCellQuadratic_fourth_uniform_unit_bound
      D E hradius hcross S L hL Ncut σ U θ x₀ ν s hν hνs t hts hscale
  refine ⟨C, hC, ?_⟩
  intro Q hQ
  have hmem := SquareIce.RaySpinka.NativeCellCovariance.memLp_normalizedUnitCellObservable
    D (actualOddFiniteField D E hradius) Ncut σ U θ ν (by linarith) t Q x₀ 4
  have hmean := abs_integral_le_sqrt_sqrt_integral_four_of_memLp D.π hmem
  change |∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
    Ncut σ U θ (normalizedUnitCellQuadratic U ν (by linarith) t Q) x₀ ω ∂D.π| ≤ _
  exact hmean.trans (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hfourth Q hQ)))

/-- Fourth-root scale simplification at a nonnegative scale. -/
theorem sqrt_sqrt_mul_pow_four {A s : ℝ} (hA : 0 ≤ A) (hs : 0 ≤ s) :
    Real.sqrt (Real.sqrt (A * s ^ 4)) = Real.sqrt (Real.sqrt A) * s := by
  have hsroot : Real.sqrt (s * s) = s := by
    rw [← pow_two, Real.sqrt_sq hs]
  rw [Real.sqrt_mul hA, show s ^ 4 = (s ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg s), show s ^ 2 = s * s by ring,
    Real.sqrt_mul (Real.sqrt_nonneg A), hsroot]

/-- The exact two-phase imbalance is bounded using the actual fourth moments,
not by identifying the two phase means. -/
theorem coherent_native_normalizedCellQuadratic_phaseImbalance_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L) (Ncut : ℕ) (U : Rect) (θ : GridOffset U)
    (x₀ : Lattice) (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (t : ℝ) (hts : t ^ 2 = s⁻¹) (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : Datum2, ‖Q‖ = 1 →
      |cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
          Ncut 0 U θ (normalizedUnitCellQuadratic U ν (by linarith) t Q) x₀ -
        cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
          Ncut 1 U θ (normalizedUnitCellQuadratic U ν (by linarith) t Q) x₀| ≤
        2 * Real.sqrt (Real.sqrt (648 + 32768 * C * L ^ 4)) * s := by
  obtain ⟨C₀, hC₀, hzero⟩ := coherent_native_normalizedCellQuadratic_mean_fourthRoot_bound
    D E hradius hcross S L hL Ncut 0 U θ x₀ ν s hν hνs t hts hscale
  obtain ⟨C₁, hC₁, hone⟩ := coherent_native_normalizedCellQuadratic_mean_fourthRoot_bound
    D E hradius hcross S L hL Ncut 1 U θ x₀ ν s hν hνs t hts hscale
  let C := max C₀ C₁
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  have hs : 0 < s := by linarith
  have hA : 0 ≤ 648 + 32768 * C * L ^ 4 := by positivity
  have hmono₀ : 648 + 32768 * C₀ * L ^ 4 ≤ 648 + 32768 * C * L ^ 4 := by
    dsimp only [C]
    nlinarith [mul_nonneg (show 0 ≤ 32768 * L ^ 4 by positivity)
      (show 0 ≤ max C₀ C₁ - C₀ by exact sub_nonneg.mpr (le_max_left _ _))]
  have hmono₁ : 648 + 32768 * C₁ * L ^ 4 ≤ 648 + 32768 * C * L ^ 4 := by
    dsimp only [C]
    nlinarith [mul_nonneg (show 0 ≤ 32768 * L ^ 4 by positivity)
      (show 0 ≤ max C₀ C₁ - C₁ by exact sub_nonneg.mpr (le_max_right _ _))]
  refine ⟨C, hC, ?_⟩
  intro Q hQ
  have hzero' := (hzero Q hQ).trans (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right hmono₀ (by positivity : 0 ≤ s ^ 4))))
  have hone' := (hone Q hQ).trans (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right hmono₁ (by positivity : 0 ≤ s ^ 4))))
  rw [sqrt_sqrt_mul_pow_four hA hs.le] at hzero' hone'
  calc
    _ ≤ |cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
          Ncut 0 U θ (normalizedUnitCellQuadratic U ν (by linarith) t Q) x₀| +
        |cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
          Ncut 1 U θ (normalizedUnitCellQuadratic U ν (by linarith) t Q) x₀| := abs_sub _ _
    _ ≤ Real.sqrt (Real.sqrt (648 + 32768 * C * L ^ 4)) * s +
        Real.sqrt (Real.sqrt (648 + 32768 * C * L ^ 4)) * s :=
      add_le_add hzero' hone'
    _ = 2 * Real.sqrt (Real.sqrt (648 + 32768 * C * L ^ 4)) * s := by ring

/-- Actual contiguous-grid mean error with both the canonical defect and the
checkerboard imbalance evaluated.  The remaining constants are exactly those
of the coherent fourth-moment client. -/
theorem coherent_abs_cumulativeNormalizedMean_contiguousGrid_sub_one_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (L : ℝ) (hL : 0 ≤ L) (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (hcellOdd : Odd Ncell) (σ : Phase) (θ : GridOffset (squareRect Ncell hNcell))
    (x₀ : Lattice) {N : ℕ} (hN : Odd N) (ν : ℝ) (hν : 1 ≤ ν)
    (t : ℝ)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
        hNcell ν (by linarith)))⁻¹)
    (hscale : (Ncut + 1 : ℝ) ≤ L * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
        hNcell ν (by linarith))) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : Datum2, ‖Q‖ = 1 →
      let U := squareRect Ncell hNcell
      let F := normalizedUnitCellQuadratic U ν (by linarith) t Q
      let fairM := fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
          hNcell ν (by linarith)
      |(((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
          cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
            Ncut σ U θ F (cumulativeCellContiguousGrid U (N := N) x₀ q) - 1| ≤
        meanCellDefect fairM / 2 +
          (Real.sqrt (Real.sqrt (648 + 32768 * C * L ^ 4)) *
            meanCellInverseFlux fairM) / (N : ℝ) ^ 2 := by
  let hν0 : 0 < ν := by linarith
  let hfinite := actualOddFiniteField D E hradius
  let U := squareRect Ncell hNcell
  let fairM := fairPhaseMeanCellMatrix D
    (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν0
  let s := meanCellInverseFlux fairM
  let d := meanCellDefect fairM
  obtain ⟨hd, hq, hνs, hM⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D hfinite hreflect htrans hrev Ncut hNcell ν hν0
  obtain ⟨C, hC, himbalance⟩ := coherent_native_normalizedCellQuadratic_phaseImbalance_bound
    D E hradius hcross S L hL Ncut U θ x₀ ν s hν hνs t hts hscale
  refine ⟨C, hC, ?_⟩
  intro Q hQ
  let F := normalizedUnitCellQuadratic U ν hν0 t Q
  let M : Phase → ℝ := fun τ => cumulativeCellObservableMean D hfinite Ncut τ U θ F x₀
  have hgrid := abs_cumulativeNormalizedMean_contiguousGrid_sub_one_le_defect_add_imbalance
    D hfinite hreflect htrans hrev Ncut hNcell hcellOdd σ θ x₀ hN ν hν0 t hQ hts
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN.pos
  have hden : 0 < 2 * (N : ℝ) ^ 2 := by positivity
  have hdiv : |M 0 - M 1| / (2 * (N : ℝ) ^ 2) ≤
      (2 * Real.sqrt (Real.sqrt (648 + 32768 * C * L ^ 4)) * s) /
        (2 * (N : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right (himbalance Q hQ) hden.le
  change |(((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
      cumulativeCellObservableMean D hfinite Ncut σ U θ F
        (cumulativeCellContiguousGrid U (N := N) x₀ q) - 1| ≤ _
  calc
    _ ≤ d / 2 + |M 0 - M 1| / (2 * (N : ℝ) ^ 2) := hgrid
    _ ≤ d / 2 + (2 * Real.sqrt (Real.sqrt (648 + 32768 * C * L ^ 4)) * s) /
        (2 * (N : ℝ) ^ 2) := add_le_add_right hdiv _
    _ = d / 2 + (Real.sqrt (Real.sqrt (648 + 32768 * C * L ^ 4)) * s) /
        (N : ℝ) ^ 2 := by
      field_simp [hNreal.ne']

end
end SquareIce.ComponentBandBridge.O3CanonicalMeanEvaluation
