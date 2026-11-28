/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeFairResidual

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Two-phase arithmetic of the cumulative fair-cell normalization

The manuscript's `(celiso)` matrix is averaged over the checkerboard phase
before its inverse-flux scale and duality defect are formed.  Consequently the
fair scale is the harmonic, rather than arithmetic, mean of the two fixed-phase
scales.  The defect contains the exact two-phase covariance of the potential
and flux coefficients.  Both fixed-phase defects can vanish while the fair
defect is strictly positive.

These are fixed-cell normalization identities.  They do not identify the fair
scale with the paper's later physical transverse scale, prove a changing-cell
estimate, or interchange the differently aligned fixed-phase responses.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.CumulativeFairResidual.FairPhaseScaleArithmetic

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open ComponentNormalized RawCumulativePhysicalComparison RawCumulativeMeanCellCorrection
open RawCumulativeMeanCellDihedral CumulativeSameField CumulativeFixedPhaseCeliso
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AEMeanCell
open SquareIce.CelisoDuality.AESaturatedSameField
open SquareIce.TorusLimit InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

/-- Phase integration of the actual fair matrix is its literal two-sector
entrywise average.  No common fixed-phase inverse-flux scale is used. -/
theorem fairPhaseMeanCellMatrix_eq_two_phase_average
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    fairPhaseMeanCellMatrix D G hN ν hν = fun i j =>
      (fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G 0) hN ν hν i j +
        fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G 1) hN ν hν i j) / 2 := by
  ext i j
  simp only [fairPhaseMeanCellMatrix]
  rw [phaseLaw, PMF.integral_eq_sum]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp [PMF.uniformOfFintype_apply, Finset.sum_insert, Finset.mem_singleton]
  ring

/-- The fair defect is the average fixed-phase defect plus twice the discrete
covariance surplus of the two diagonal response coefficients. -/
theorem meanCellDefect_fairPhaseMeanCellMatrix_eq_average_add_covariance
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    let M := fairPhaseMeanCellMatrix D G hN ν hν
    let M₀ := fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G 0) hN ν hν
    let M₁ := fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G 1) hN ν hν
    meanCellDefect M = (meanCellDefect M₀ + meanCellDefect M₁) / 2 +
      (meanCellPP00 M₀ - meanCellPP00 M₁) *
        (meanCellQQ00 M₁ - meanCellQQ00 M₀) / 2 := by
  dsimp only
  have havg := fairPhaseMeanCellMatrix_eq_two_phase_average D G hN ν hν
  have hpp := congrFun (congrFun havg (Sum.inl 0)) (Sum.inl 0)
  have hqq := congrFun (congrFun havg (Sum.inr 0)) (Sum.inr 0)
  change meanCellPP00 (fairPhaseMeanCellMatrix D G hN ν hν) = _ at hpp
  change meanCellQQ00 (fairPhaseMeanCellMatrix D G hN ν hν) = _ at hqq
  simp only [meanCellDefect, meanCellPressure]
  rw [hpp, hqq]
  change 2 * (_ * _ - 1) = _
  simp only [meanCellPP00, meanCellQQ00]
  ring

/-- After the matrix average, the fair inverse-flux scale is the harmonic mean
of the two fixed-phase inverse-flux scales. -/
theorem meanCellInverseFlux_fairPhaseMeanCellMatrix_eq_harmonic
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (s d : Phase → ℝ)
    (hpoint : ∀ σ, fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G σ) hN ν hν =
      fixedBandCelisoDiagonal (s σ) (d σ))
    (hs₀ : s 0 ≠ 0) (hs₁ : s 1 ≠ 0) :
    meanCellInverseFlux (fairPhaseMeanCellMatrix D G hN ν hν) =
      2 * s 0 * s 1 / (s 0 + s 1) := by
  have havg := fairPhaseMeanCellMatrix_eq_two_phase_average D G hN ν hν
  have hqq := congrFun (congrFun havg (Sum.inr 0)) (Sum.inr 0)
  change meanCellQQ00 (fairPhaseMeanCellMatrix D G hN ν hν) = _ at hqq
  have hq (σ : Phase) :
      meanCellQQ00 (fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G σ) hN ν hν) =
        (s σ)⁻¹ := by
    rw [hpoint σ]
    simp [meanCellQQ00, fixedBandCelisoDiagonal]
  rw [meanCellInverseFlux, hqq]
  change (((meanCellQQ00 (fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G 0)
      hN ν hν) + meanCellQQ00 (fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G 1)
      hN ν hν)) / 2))⁻¹ = _
  rw [hq 0, hq 1]
  field_simp
  ring

/-- The arithmetic-minus-harmonic scale discrepancy is an exact square gap. -/
theorem arithmeticMean_sub_meanCellInverseFlux_fairPhaseMeanCellMatrix
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (s d : Phase → ℝ)
    (hpoint : ∀ σ, fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G σ) hN ν hν =
      fixedBandCelisoDiagonal (s σ) (d σ))
    (hs₀ : 0 < s 0) (hs₁ : 0 < s 1) :
    (s 0 + s 1) / 2 - meanCellInverseFlux (fairPhaseMeanCellMatrix D G hN ν hν) =
      (s 0 - s 1) ^ 2 / (2 * (s 0 + s 1)) := by
  rw [meanCellInverseFlux_fairPhaseMeanCellMatrix_eq_harmonic
    D G hN ν hν s d hpoint hs₀.ne' hs₁.ne']
  have hsum : s 0 + s 1 ≠ 0 := by positivity
  field_simp
  ring

/-- A concrete two-band countermodel to naively averaging `(s,d)`.  Both input
matrices have zero defect.  Their entrywise average has scale `4/3` and defect
`1/4`, not the arithmetic averages `3/2` and `0`. -/
theorem fixedBand_two_phase_average_not_arithmetic_s_d :
    let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fun i j =>
      (fixedBandCelisoDiagonal 1 0 i j + fixedBandCelisoDiagonal 2 0 i j) / 2
    meanCellInverseFlux M = 4 / 3 ∧ meanCellDefect M = 1 / 4 ∧
      M = fixedBandCelisoDiagonal (4 / 3) (1 / 4) ∧
      M ≠ fixedBandCelisoDiagonal ((1 + 2) / 2) ((0 + 0) / 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [meanCellInverseFlux, meanCellQQ00, fixedBandCelisoDiagonal]
  · norm_num [meanCellDefect, meanCellPressure, meanCellPP00, meanCellQQ00,
      fixedBandCelisoDiagonal]
  · ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;>
        norm_num [fixedBandCelisoDiagonal]
    · norm_num [fixedBandCelisoDiagonal]
    · norm_num [fixedBandCelisoDiagonal]
    · fin_cases i <;> fin_cases j <;>
        norm_num [fixedBandCelisoDiagonal]
  · intro h
    have hq := congrFun (congrFun h (Sum.inr 0)) (Sum.inr 0)
    norm_num [fixedBandCelisoDiagonal] at hq

/-- On the actual normalized cumulative field, the fair-datum response is the
mean of the two own-phase aligned responses minus the exact arithmetic/harmonic
scale gap.  The three integrals use their three literal data; no response at a
fixed-phase datum is substituted for the fair-datum response. -/
theorem cumulativeNormalized_fairAlignedResponse_eq_average_sub_scaleGap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell) (ν : ℝ) (hν : 0 < ν)
    (p : EuclideanSpace ℝ (Fin 2)) (hpnorm : ‖p‖ ^ 2 = 1) :
    let G := cumulativeAugmentedFaceField D hfinite Ncut
    let s : Phase → ℝ := fun σ => meanCellInverseFlux
      (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν)
    let sf := meanCellInverseFlux (fairPhaseMeanCellMatrix D G hNcell ν hν)
    let Rf := ∫ a, inner ℝ (FiniteCell.pair p (sf • p))
      (CelisoDuality.cellCoarse (squareRect Ncell hNcell)
        (augmentedCellFaceData G (squareRect Ncell hNcell) a 0) ν hν
        (FiniteCell.pair p (sf • p)))
      ∂(law D).prod (offsetLaw (squareRect Ncell hNcell))
    let R : Phase → ℝ := fun σ => ∫ a : Environment × GridOffset (squareRect Ncell hNcell),
      inner ℝ (FiniteCell.pair p (s σ • p))
        (CelisoDuality.cellCoarse (squareRect Ncell hNcell)
          (fixedPhaseCellFaceData G σ (squareRect Ncell hNcell) a 0) ν hν
          (FiniteCell.pair p (s σ • p)))
        ∂D.π.prod (offsetLaw (squareRect Ncell hNcell))
    Rf = (R 0 + R 1) / 2 - (s 0 - s 1) ^ 2 / (2 * (s 0 + s 1)) := by
  dsimp only
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  let s : Phase → ℝ := fun σ => meanCellInverseFlux
    (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν)
  let d : Phase → ℝ := fun σ => meanCellDefect
    (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν)
  let sf := meanCellInverseFlux (fairPhaseMeanCellMatrix D G hNcell ν hν)
  let df := meanCellDefect (fairPhaseMeanCellMatrix D G hNcell ν hν)
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite := by
    intro σ x
    exact cumulativeNormalized_finiteRange D hfinite Ncut σ x
  have hpoint (σ : Phase) :
      fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G σ) hNcell ν hν =
        fixedBandCelisoDiagonal (s σ) (d σ) := by
    exact (cumulativeNormalizedMeanCellMatrix_celiso_fixedPhase
      D hfinite hreflect htrans hrev Ncut σ hNcell ν hν).2.2.2
  have hs (σ : Phase) : 0 < s σ := by
    exact hν.trans_le (cumulativeNormalizedMeanCellMatrix_celiso_fixedPhase
      D hfinite hreflect htrans hrev Ncut σ hNcell ν hν).2.2.1
  obtain ⟨hdf, hqq, hνsf, hM⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D hfinite hreflect htrans hrev Ncut hNcell ν hν
  have hsf : 0 < sf := hν.trans_le hνsf
  have hRfair := integral_augmentedCellCoarse_pair_of_fairMatrix
    D G hrange hNcell ν hν hsf hM p hpnorm
  have hR (σ : Phase) :
      (∫ a : Environment × GridOffset (squareRect Ncell hNcell),
        inner ℝ (FiniteCell.pair p (s σ • p))
          (CelisoDuality.cellCoarse (squareRect Ncell hNcell)
            (fixedPhaseCellFaceData G σ (squareRect Ncell hNcell) a 0) ν hν
            (FiniteCell.pair p (s σ • p)))
        ∂D.π.prod (offsetLaw (squareRect Ncell hNcell))) =
        2 * s σ + s σ * d σ / 2 := by
    apply joint_fixedPhaseCellCoarse_pair_of_celiso G σ hNcell ν hν
    · intro θ i j
      exact integrable_cumulativeNormalized_observableCoarse_entry
        D hfinite Ncut σ (squareRect Ncell hNcell) θ 0 ν hν i j
    · exact hs σ
    · exact hpoint σ
    · exact hpnorm
  rw [hRfair, hR 0, hR 1]
  have hscale : sf = 2 * s 0 * s 1 / (s 0 + s 1) :=
    meanCellInverseFlux_fairPhaseMeanCellMatrix_eq_harmonic
      D G hNcell ν hν s d hpoint (hs 0).ne' (hs 1).ne'
  have hp (σ : Phase) :
      meanCellPP00 (fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G σ)
        hNcell ν hν) = s σ * (1 + d σ / 2) := by
    rw [hpoint σ]
    simp [meanCellPP00, fixedBandCelisoDiagonal]
  have havg := fairPhaseMeanCellMatrix_eq_two_phase_average D G hNcell ν hν
  have hpp := congrFun (congrFun havg (Sum.inl 0)) (Sum.inl 0)
  change meanCellPP00 (fairPhaseMeanCellMatrix D G hNcell ν hν) =
    (meanCellPP00 (fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G 0)
      hNcell ν hν) + meanCellPP00 (fixedPhaseMeanCellMatrix D.π
      (fixedPhaseObservable G 1) hNcell ν hν)) / 2 at hpp
  rw [hp 0, hp 1] at hpp
  have ha := meanCellPP00_eq_inverseFlux_mul_one_add_defect_half
    (fairPhaseMeanCellMatrix D G hNcell ν hν) hqq.ne'
  rw [hpp] at ha
  have hcor : sf * df / 2 =
      (s 0 * (1 + d 0 / 2) + s 1 * (1 + d 1 / 2)) / 2 - sf := by
    calc
      sf * df / 2 = sf * (1 + df / 2) - sf := by ring
      _ = _ := by
        dsimp only [sf, df]
        rw [← ha]
  have hsum : s 0 + s 1 ≠ 0 := (add_pos (hs 0) (hs 1)).ne'
  calc
    2 * sf + sf * df / 2 =
        (s 0 * (1 + d 0 / 2) + s 1 * (1 + d 1 / 2)) / 2 + sf := by
      rw [hcor]
      ring
    _ = ((2 * s 0 + s 0 * d 0 / 2) + (2 * s 1 + s 1 * d 1 / 2)) / 2 -
        (s 0 - s 1) ^ 2 / (2 * (s 0 + s 1)) := by
      rw [hscale]
      field_simp
      ring

end SquareIce.ComponentBandBridge.CumulativeFairResidual.FairPhaseScaleArithmetic
