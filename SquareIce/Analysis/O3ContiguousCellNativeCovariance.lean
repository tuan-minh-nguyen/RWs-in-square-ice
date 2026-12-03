/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ContiguousCellMatrixMoment

/-!
# Native whole-region covariance on contiguous normalized cells

This module instantiates the contiguous matrix statistics with the actual
whole-support native-colouring covariance theorem.  There is no per-arrow or
per-coordinate union bound.  The two fourth moments are transported back to
the base cell with the checkerboard phase shift, and their fourth-root norms
give the exact scale `s²` in the covariance coefficient.

The quantitative whole-support disagreement rate and its exterior-support
geometry are the only remaining coupling inputs.  They are not replaced by an
abstract covariance-decay axiom.
-/

open scoped BigOperators InnerProductSpace ENNReal Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.O3ContiguousCellNativeCovariance

open SquareIce SquareIce.Environment Components InfiniteVolume TorusLimit
open SquareIce.TorusLimit.M7
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.O3ContiguousCellCanonicalMean
open SquareIce.ComponentBandBridge.O3ContiguousCellMatrixMoment
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixing
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect
open SquareIce.CellAveraging
open InfiniteVolume.NativeNormalizedCoarseFourth
open SquareIce.RaySpinka.WholeRegionCovariance
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.RaySpinka.NativeCellCovariance
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Translation of any scalar function of a contiguous-cell observable to the
base anchor.  The odd cell steps exchange checkerboard phase exactly. -/
theorem integral_cumulativeCellObservable_comp_contiguousGrid
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (hUm : Odd U.m) (hUn : Odd U.n) {N : ℕ} (x₀ : Lattice)
    (F : (Rect.Face U → ℝ) → ℝ) (q : Fin N × Fin N) (Φ : ℝ → ℝ) :
    (∫ ω, Φ (cumulativeCellObservable D hfinite Ncut σ U θ F
      (cumulativeCellContiguousGrid U (N := N) x₀ q) ω) ∂D.π) =
      ∫ ω, Φ (cumulativeCellObservable D hfinite Ncut
        ((q.1.val : Phase) + (q.2.val : Phase) + σ) U θ F x₀ ω) ∂D.π := by
  let z : Lattice := ((U.m : ℤ) * (q.1.val : ℤ), (U.n : ℤ) * (q.2.val : ℤ))
  let τ : Phase := (q.1.val : Phase) + (q.2.val : Phase) + σ
  have hzoff : offsetCast U z = 0 := by
    apply Prod.ext <;> simp [z, offsetCast]
  have hbase : cumulativeCellContiguousGrid U (N := N) x₀ q - z = x₀ := by
    dsimp only [cumulativeCellContiguousGrid, z]
    abel
  have hphase : phaseIncrement z + σ = τ := by
    dsimp only [τ, z, PhaseAugmented.phaseIncrement]
    push_cast
    rw [Odd.natCast_zmod_two hUm, Odd.natCast_zmod_two hUn]
    ring
  have hcomp := integral_cumulativeCellObservable_comp_translate_of_parity
    D hfinite Ncut σ U θ F z (cumulativeCellContiguousGrid U (N := N) x₀ q) Φ
  rw [hzoff, sub_zero, hbase, hphase] at hcomp
  exact hcomp

/-- The native fourth-moment bound, uniformly at every contiguous cell.  The
same corrected-coherent constant covers both checkerboard phases. -/
theorem coherent_native_normalizedCellQuadratic_contiguous_fourth_uniform_unit_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L) (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (hcellOdd : Odd Ncell) (σ : Phase) (θ : GridOffset (squareRect Ncell hNcell))
    {N : ℕ} (x₀ : Lattice) (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (t : ℝ) (hts : t ^ 2 = s⁻¹) (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : Datum2, ‖Q‖ = 1 → ∀ q : Fin N × Fin N,
      (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ (squareRect Ncell hNcell) θ
        (normalizedUnitCellQuadratic (squareRect Ncell hNcell) ν (by linarith) t Q)
        (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q) ω ^ 4
        ∂D.π) ≤ (648 + 32768 * C * L ^ 4) * s ^ 4 := by
  let hν0 : 0 < ν := by linarith
  let hfinite := actualOddFiniteField D E hradius
  let U := squareRect Ncell hNcell
  have hUm : Odd U.m := by change Odd Ncell; exact hcellOdd
  have hUn : Odd U.n := by change Odd Ncell; exact hcellOdd
  obtain ⟨C₀, hC₀, hzero⟩ :=
    coherent_native_normalizedCellQuadratic_fourth_uniform_unit_bound
      D E hradius hcross S L hL Ncut 0 U θ x₀ ν s hν hνs t hts hscale
  obtain ⟨C₁, hC₁, hone⟩ :=
    coherent_native_normalizedCellQuadratic_fourth_uniform_unit_bound
      D E hradius hcross S L hL Ncut 1 U θ x₀ ν s hν hνs t hts hscale
  let C := max C₀ C₁
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  have hcoef₀ : (648 + 32768 * C₀ * L ^ 4) * s ^ 4 ≤
      (648 + 32768 * C * L ^ 4) * s ^ 4 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ s ^ 4)
    have hle : C₀ ≤ C := le_max_left _ _
    have hΔ : 0 ≤ 32768 * (C - C₀) * L ^ 4 :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) (by positivity)
    nlinarith
  have hcoef₁ : (648 + 32768 * C₁ * L ^ 4) * s ^ 4 ≤
      (648 + 32768 * C * L ^ 4) * s ^ 4 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ s ^ 4)
    have hle : C₁ ≤ C := le_max_right _ _
    have hΔ : 0 ≤ 32768 * (C - C₁) * L ^ 4 :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) (by positivity)
    nlinarith
  refine ⟨C, hC, ?_⟩
  intro Q hQ q
  let F := normalizedUnitCellQuadratic U ν hν0 t Q
  have hcomp := integral_cumulativeCellObservable_comp_contiguousGrid
    D hfinite Ncut σ U θ hUm hUn x₀ F q (fun v => v ^ 4)
  change (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F
    (cumulativeCellContiguousGrid U (N := N) x₀ q) ω ^ 4 ∂D.π) ≤ _
  rw [hcomp]
  let τ : Phase := (q.1.val : Phase) + (q.2.val : Phase) + σ
  change (∫ ω, cumulativeCellObservable D hfinite Ncut τ U θ F x₀ ω ^ 4 ∂D.π) ≤ _
  have hphase : ∀ τ : Phase, τ = 0 ∨ τ = 1 := by decide
  rcases hphase τ with hτ | hτ
  · rw [hτ]
    exact (hzero Q hQ).trans hcoef₀
  · rw [hτ]
    exact (hone Q hQ).trans hcoef₁

/-- The real fourth root written as an iterated square root. -/
theorem rpow_one_div_four_eq_sqrt_sqrt {K : ℝ} (hK : 0 ≤ K) :
    K ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt K) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hK]
  congr 1
  norm_num

/-- Product of two native `L⁴` norms controlled by the square root of a common
raw fourth-moment cap. -/
theorem lpNorm_four_mul_le_sqrt_of_integral_four_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F G : Ω → ℝ) (hF : MemLp F 4 μ) (hG : MemLp G 4 μ) {K : ℝ}
    (hFraw : (∫ a, F a ^ 4 ∂μ) ≤ K) (hGraw : (∫ a, G a ^ 4 ∂μ) ≤ K) :
    lpNorm F 4 μ * lpNorm G 4 μ ≤ Real.sqrt K := by
  have hK : 0 ≤ K := (integral_nonneg fun a => by positivity : 0 ≤ ∫ a, F a ^ 4 ∂μ).trans hFraw
  have hFn := lpNorm_le_of_integral_norm_four_le F hF hFraw
  have hGn := lpNorm_le_of_integral_norm_four_le G hG hGraw
  calc
    lpNorm F 4 μ * lpNorm G 4 μ ≤ K ^ (1 / 4 : ℝ) * K ^ (1 / 4 : ℝ) := by
      exact mul_le_mul hFn hGn lpNorm_nonneg (Real.rpow_nonneg hK _)
    _ = Real.sqrt (Real.sqrt K) * Real.sqrt (Real.sqrt K) := by
      rw [← rpow_one_div_four_eq_sqrt_sqrt hK]
    _ = Real.sqrt K := Real.mul_self_sqrt (Real.sqrt_nonneg K)

/-- Actual separated normalized-cell covariance from one whole supporting
colour disagreement event.  The conclusion is directly in the form consumed
by the contiguous matrix estimate, with exponent four (`q=4`) and the full
`s²` normalization. -/
theorem coherent_contiguous_signedCovariance_le_of_nativeColoring_whole
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L) (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (hcellOdd : Odd Ncell) (σ : Phase) (θ : GridOffset (squareRect Ncell hNcell))
    {N : ℕ} (x₀ : Lattice) (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (t : ℝ) (hts : t ^ 2 = s⁻¹) (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2)
    (μ : ProbabilityMeasure ProperColoring)
    (hμ : Measure.map environmentOfColoring (μ : Measure ProperColoring) = D.π)
    (Sc : Set Lattice) (rc : Lattice → ℝ)
    (c : NativeColoringExteriorCoupling μ Sc rc)
    {C ρ α : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hsep : ∀ q q' : Fin N × Fin N, ∀ z : Lattice,
      |(cellAnchor (squareRect Ncell hNcell) θ
          (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q') - z).1| ≤ 1 →
      |(cellAnchor (squareRect Ncell hNcell) θ
          (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q') - z).2| ≤ 1 →
      ∀ v ∈ arrowObservationBox z (max (squareRect Ncell hNcell).m (squareRect Ncell hNcell).n +
        1 + 2 ^ Ncut + 1), v ∈ Set.univ \ arrowUnsupportedBy Sc)
    (hrate : ∀ q : Fin N × Fin N, ∀ z : Lattice,
      |(cellAnchor (squareRect Ncell hNcell) θ
          (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q) - z).1| ≤ 1 →
      |(cellAnchor (squareRect Ncell hNcell) θ
          (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q) - z).2| ≤ 1 →
      (c.law : Measure (ProperColoring × ProperColoring)).real
        (finiteColoringDisagreement
          ((arrowObservationBox z (max (squareRect Ncell hNcell).m (squareRect Ncell hNcell).n +
            1 + 2 ^ Ncut + 1)).biUnion arrowColorSupport)) ≤ C * ρ ^ α) :
    ∃ Cf : ℝ, 0 < Cf ∧ ∀ Q : Datum2, ‖Q‖ = 1 → ∀ q q' : Fin N × Fin N,
      (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ (squareRect Ncell hNcell) θ
          (normalizedUnitCellQuadratic (squareRect Ncell hNcell) ν (by linarith) t Q)
          (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q) ω -
          cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
            Ncut σ (squareRect Ncell hNcell) θ
            (normalizedUnitCellQuadratic (squareRect Ncell hNcell) ν (by linarith) t Q)
            (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q)) *
        (cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ (squareRect Ncell hNcell) θ
          (normalizedUnitCellQuadratic (squareRect Ncell hNcell) ν (by linarith) t Q)
          (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q') ω -
          cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
            Ncut σ (squareRect Ncell hNcell) θ
            (normalizedUnitCellQuadratic (squareRect Ncell hNcell) ν (by linarith) t Q)
            (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q')) ∂D.π) ≤
        (2 * C ^ (1 - 2 / (4 : ℝ)) *
          (Real.sqrt (648 + 32768 * Cf * L ^ 4) * s ^ 2)) *
          ρ ^ (α * (1 - 2 / (4 : ℝ))) := by
  let hν0 : 0 < ν := by linarith
  let hfinite := actualOddFiniteField D E hradius
  let U := squareRect Ncell hNcell
  let grid := cumulativeCellContiguousGrid U (N := N) x₀
  obtain ⟨Cf, hCf, hfourth⟩ :=
    coherent_native_normalizedCellQuadratic_contiguous_fourth_uniform_unit_bound
      D E hradius hcross S L hL Ncut hNcell hcellOdd σ θ (N := N) x₀
      ν s hν hνs t hts hscale
  refine ⟨Cf, hCf, ?_⟩
  intro Q hQ q q'
  let Fval := normalizedUnitCellQuadratic U ν hν0 t Q
  have hs : 0 < s := by linarith
  have hA : 0 ≤ 648 + 32768 * Cf * L ^ 4 := by positivity
  have hnorm : lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q))
        (4 : ℝ≥0∞) D.π *
      lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q'))
        (4 : ℝ≥0∞) D.π ≤
      Real.sqrt ((648 + 32768 * Cf * L ^ 4) * s ^ 4) := by
    apply lpNorm_four_mul_le_sqrt_of_integral_four_le D.π
      (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q))
      (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q'))
    · exact SquareIce.RaySpinka.NativeCellCovariance.memLp_normalizedUnitCellObservable
        D hfinite Ncut σ U θ ν hν0 t Q (grid q) 4
    · exact SquareIce.RaySpinka.NativeCellCovariance.memLp_normalizedUnitCellObservable
        D hfinite Ncut σ U θ ν hν0 t Q (grid q') 4
    · exact hfourth Q hQ q
    · exact hfourth Q hQ q'
  have hmain := normalizedCumulativeCell_signedCovariance_le_of_nativeColoring_whole
    D μ hμ hfinite Ncut σ U θ ν hν0 t Q (grid q) (grid q') Sc rc c
    (hsep q q') (q := (4 : ℝ)) (C := C) (r₀ := ρ) (t₀ := (1 : ℝ)) (α := α)
    (by norm_num) hC (by simpa using hρ) (by simpa using hrate q)
  have hcoef : 2 * C ^ (1 - 2 / (4 : ℝ)) *
        lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q))
          (ENNReal.ofReal (4 : ℝ)) D.π *
        lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q'))
          (ENNReal.ofReal (4 : ℝ)) D.π ≤
      2 * C ^ (1 - 2 / (4 : ℝ)) * Real.sqrt ((648 + 32768 * Cf * L ^ 4) * s ^ 4) := by
    have hB : 0 ≤ 2 * C ^ (1 - 2 / (4 : ℝ)) := by positivity
    have hxy := mul_le_mul_of_nonneg_left
      (show lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q))
          (ENNReal.ofReal (4 : ℝ)) D.π *
        lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q'))
          (ENNReal.ofReal (4 : ℝ)) D.π ≤
          Real.sqrt ((648 + 32768 * Cf * L ^ 4) * s ^ 4) by
        simpa only [ENNReal.ofReal_ofNat] using hnorm) hB
    nlinarith
  have hscaleSqrt : Real.sqrt ((648 + 32768 * Cf * L ^ 4) * s ^ 4) =
      Real.sqrt (648 + 32768 * Cf * L ^ 4) * s ^ 2 := by
    rw [Real.sqrt_mul hA, show s ^ 4 = (s ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg s)]
  calc
    _ ≤ 2 * C ^ (1 - 2 / (4 : ℝ)) *
        lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q))
          (ENNReal.ofReal (4 : ℝ)) D.π *
        lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν0 t Q (grid q'))
          (ENNReal.ofReal (4 : ℝ)) D.π * ρ ^ (α * (1 - 2 / (4 : ℝ))) := by
      simpa only [div_one] using hmain
    _ ≤ (2 * C ^ (1 - 2 / (4 : ℝ)) *
        Real.sqrt ((648 + 32768 * Cf * L ^ 4) * s ^ 4)) *
          ρ ^ (α * (1 - 2 / (4 : ℝ))) := by
      exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hρ _)
    _ = _ := by rw [hscaleSqrt]

/-- Full native contiguous coarse-matrix second moment after whole-region
covariance insertion.  The residual `hrate` is literally the one quantitative
whole-support coupling estimate still needed by the manuscript route; `hsep`
is its exterior-support applicability condition. -/
theorem coherent_native_normalizedCellCoarse_contiguousGridAverage_sub_id_sq_of_nativeColoring_whole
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
    (x₀ : Lattice) {N : ℕ} (hN : Odd N) (d : ℕ)
    {T Crate α : ℝ} (hCrate : 0 ≤ Crate) (hα : 0 ≤ α)
    (hT : 1 ≤ T) (hTN : T ≤ (N : ℝ))
    (hd : Real.sqrt ((N : ℝ) * T) ≤ (d : ℝ))
    (hd' : (d : ℝ) ≤ Real.sqrt ((N : ℝ) * T) + 1)
    (ν : ℝ) (hν : 1 ≤ ν) (t : ℝ)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
      hNcell ν (by linarith)))⁻¹)
    (hscale : (Ncut + 1 : ℝ) ≤ L * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
      hNcell ν (by linarith))) ^ 2)
    (μ : ProbabilityMeasure ProperColoring)
    (hμ : Measure.map environmentOfColoring (μ : Measure ProperColoring) = D.π)
    (Sc : Set Lattice) (rc : Lattice → ℝ)
    (c : NativeColoringExteriorCoupling μ Sc rc)
    (hsep : ∀ q q' : Fin N × Fin N, ∀ z : Lattice,
      |(cellAnchor (squareRect Ncell hNcell) θ
          (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q') - z).1| ≤ 1 →
      |(cellAnchor (squareRect Ncell hNcell) θ
          (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q') - z).2| ≤ 1 →
      ∀ v ∈ arrowObservationBox z (max (squareRect Ncell hNcell).m (squareRect Ncell hNcell).n +
        1 + 2 ^ Ncut + 1), v ∈ Set.univ \ arrowUnsupportedBy Sc)
    (hrate : ∀ q : Fin N × Fin N, ∀ z : Lattice,
      |(cellAnchor (squareRect Ncell hNcell) θ
          (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q) - z).1| ≤ 1 →
      |(cellAnchor (squareRect Ncell hNcell) θ
          (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q) - z).2| ≤ 1 →
      (c.law : Measure (ProperColoring × ProperColoring)).real
        (finiteColoringDisagreement
          ((arrowObservationBox z (max (squareRect Ncell hNcell).m (squareRect Ncell hNcell).n +
            1 + 2 ^ Ncut + 1)).biUnion arrowColorSupport)) ≤
            Crate * (T / (d : ℝ)) ^ α) :
    let hν0 : 0 < ν := by linarith
    let fairM := fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
        hNcell ν hν0
    let s := meanCellInverseFlux fairM
    ∃ Cb Cm Cf : ℝ, 0 < Cb ∧ 0 < Cm ∧ 0 < Cf ∧
      (∫ ω, ‖normalizedCellCoarse_contiguousGridAverage
        D (actualOddFiniteField D E hradius) Ncut σ (squareRect Ncell hNcell)
          θ (N := N) x₀ ν hν0 t ω - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂D.π) ≤
        256 * (26 * (((18 + 128 * Cb * L ^ 2) * s ^ 2) +
            2 * Crate ^ (1 - 2 / (4 : ℝ)) *
              (Real.sqrt (648 + 32768 * Cf * L ^ 4) * s ^ 2)) *
            (T / (N : ℝ)) ^ (min 1 ((α * (1 - 2 / (4 : ℝ))) / 2)) +
          (meanCellDefect fairM / 2 +
            (Real.sqrt (Real.sqrt (648 + 32768 * Cm * L ^ 4)) * s) /
              (N : ℝ) ^ 2) ^ 2) := by
  dsimp only
  let hν0 : 0 < ν := by linarith
  let fairM := fairPhaseMeanCellMatrix D
    (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
      hNcell ν hν0
  let s := meanCellInverseFlux fairM
  let p := α * (1 - 2 / (4 : ℝ))
  let ρ := T / (d : ℝ)
  obtain ⟨_hd₀, _hq, hνs, _hM⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D (actualOddFiniteField D E hradius) hreflect htrans hrev Ncut hNcell ν hν0
  have hNpos : 0 < N := hN.pos
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hNpos
  have hρ : 0 ≤ ρ := by
    have hdpos : 0 < (d : ℝ) := by
      have hprod : 1 ≤ (N : ℝ) * T := one_le_mul_of_one_le_of_one_le hN₁ hT
      have hs : 1 ≤ Real.sqrt ((N : ℝ) * T) := by
        have h := Real.sqrt_le_sqrt hprod
        simpa using h
      linarith
    exact div_nonneg (by linarith) hdpos.le
  obtain ⟨Cf, hCf, hcov⟩ := coherent_contiguous_signedCovariance_le_of_nativeColoring_whole
    D E hradius hcross S L hL Ncut hNcell hcellOdd σ θ (N := N) x₀ ν s hν hνs t hts hscale
    μ hμ Sc rc c hCrate hρ hsep (fun q => by simpa only [ρ] using hrate q)
  let Kcov := 2 * Crate ^ (1 - 2 / (4 : ℝ)) *
    (Real.sqrt (648 + 32768 * Cf * L ^ 4) * s ^ 2)
  have hKcov : 0 ≤ Kcov := by
    dsimp only [Kcov]
    have hs : 0 ≤ s := le_trans (by linarith : (0 : ℝ) ≤ ν) hνs
    positivity
  obtain ⟨Cb, Cm, hCb, hCm, hout⟩ :=
    coherent_native_normalizedCellCoarse_contiguousGridAverage_sub_id_sq_of_far
      D E hradius hcross S hreflect htrans hrev L hL Ncut hNcell hcellOdd σ θ x₀
      hN d (K := Kcov) (p := p) hKcov hT hTN (by
        dsimp only [p]
        exact mul_nonneg hα (by norm_num))
      hd hd' ν hν t hts hscale
  refine ⟨Cb, Cm, Cf, hCb, hCm, hCf, ?_⟩
  apply hout
  intro Q hQ q q' _hfar
  have hc := hcov Q hQ q q'
  change _ ≤ Kcov * (T / (d : ℝ)) ^ p
  simpa only [Kcov, p, ρ] using hc

end
end SquareIce.ComponentBandBridge.O3ContiguousCellNativeCovariance
