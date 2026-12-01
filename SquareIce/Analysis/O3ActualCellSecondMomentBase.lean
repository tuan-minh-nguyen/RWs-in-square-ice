/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ActualCellSecondMomentTranslation
import SquareIce.InfiniteVolume.NativeO3LocalMoments

/-!
# Control of the base actual-cell centered second moment

At the actual mean, centering the literal cumulative cell observable gives its
variance.  For the native coarse quadratic, the accepted fourth-face-moment
estimate therefore controls the centered second moment as well as the raw one.
The resulting constant is explicit: `18 + 128*C*L^2`, where `C` bounds the
fourth moments of the original normalized height.

The periodic-grid near/far estimate inherits this bound without any change to
its signed far-covariance premise.  No equality of cell energies and no far
bound or scale-uniform response rate is asserted.
-/

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid
open O3ActualCellCentering O3ActualCellMixingAverage O3ActualCellSecondMomentNear
open O3ActualCellSecondMomentTranslation
open SquareIce.CellAveraging
open InfiniteVolume.NativeO3LocalMoments
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- Centering an actual cell observable at its own first moment gives the exact
variance formula.  The mean hypothesis is explicit; no stationarity in law or
equal-energy premise is used. -/
theorem integral_cumulativeCellObservable_centered_sq_eq_variance
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x₀ : Lattice) (m₀ : ℝ)
    (hm₀ : (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω ∂D.π) = m₀) :
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - m₀) ^ 2 ∂D.π) =
      (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω ^ 2 ∂D.π) -
        m₀ ^ 2 := by
  simpa only [pow_two] using
    integral_cumulativeCellObservable_centered_mul
      D hfinite Ncut σ U θ F x₀ x₀ m₀ m₀ hm₀ hm₀

/-- The centered second moment at the actual mean is at most the raw second
moment.  This is the variance inequality used to reuse coarse-response raw
moment bounds without discarding the mean identification. -/
theorem integral_cumulativeCellObservable_centered_sq_le_raw
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x₀ : Lattice) (m₀ : ℝ)
    (hm₀ : (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω ∂D.π) = m₀) :
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - m₀) ^ 2 ∂D.π) ≤
      ∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω ^ 2 ∂D.π := by
  rw [integral_cumulativeCellObservable_centered_sq_eq_variance
    D hfinite Ncut σ U θ F x₀ m₀ hm₀]
  nlinarith [sq_nonneg m₀]

/-- The native coarse response has a raw second-moment bound with an explicit
coefficient in the fourth-height-moment constant `C`.  The scale and datum
hypotheses are exactly those of `integral_normalizedCoarse_sq_le`. -/
theorem exists_nativeActualCoarse_rawSecondMoment_explicit_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CompatibleO1.E3PhysicalComponentSignInput D)
    (L : ℝ) (hL : 0 ≤ L)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x₀ : Lattice)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s) :
    ∃ C : ℝ, 0 < C ∧
      (∫ ω, (inner ℝ P (CelisoDuality.cellCoarse U
        (augmentedCellFaceData (cumulativeAugmentedFaceField D
          (actualOddFiniteField D E hradius) Ncut) U ((ω, σ), θ) x₀)
        ν (by linarith) P)) ^ 2 ∂D.π) ≤ (18 + 128 * C * L ^ 2) * s ^ 2 := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_cumulativeOriginalNormalizedValue_even_bound
      D E hradius hcross S 2 (by norm_num)
  refine ⟨C, hC, ?_⟩
  have hs0 : 0 < s := by linarith
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite Ncut
  let A := phaseCellDataFixedMapOfFiniteRange G hrange σ U θ x₀
  have hface (z : Rect.Face U) : (∫ ω, A.toFun ω z ^ 4 ∂D.π) ≤ C * (Ncut + 1 : ℝ) ^ 2 := by
    change (∫ ω, ((cumulativeNormalizedPhaseField D hfinite Ncut).toFun σ ω
      (cellAnchor U θ x₀ + ((z.1.val : ℤ), (z.2.val : ℤ)))) ^ (2 * 2) ∂D.π) ≤ _
    rw [integral_cumulativePhase_even_eq_original]
    exact hbound Ncut _
  have hraw := integral_normalizedCoarse_sq_le
    D.π U A ν s hν hνs P hp hq hface
  have hN2 : (Ncut + 1 : ℝ) ^ 2 ≤ (L * s ^ 2) ^ 2 :=
    (sq_le_sq₀ (by positivity) (mul_nonneg hL (sq_nonneg s))).mpr hscale
  calc
    _ ≤ 18 * s ^ 2 + 128 * (s⁻¹) ^ 2 * (C * (Ncut + 1 : ℝ) ^ 2) := hraw
    _ ≤ 18 * s ^ 2 + 128 * (s⁻¹) ^ 2 * (C * (L * s ^ 2) ^ 2) := by
      exact add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hN2 hC.le) (by positivity))
    _ = (18 + 128 * C * L ^ 2) * s ^ 2 := by
      field_simp [hs0.ne']

/-- At its actual mean, the native coarse response's centered second moment has
the same explicit finite bound.  The only centering input is `hm₀`. -/
theorem exists_nativeActualCoarse_centeredSecondMoment_explicit_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CompatibleO1.E3PhysicalComponentSignInput D)
    (L : ℝ) (hL : 0 ≤ L)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x₀ : Lattice)
    (m₀ : ℝ) (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s)
    (hm₀ : (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
      Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
        (by linarith) P)) x₀ ω ∂D.π) = m₀) :
    ∃ C : ℝ, 0 < C ∧
      (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
          (by linarith) P)) x₀ ω - m₀) ^ 2 ∂D.π) ≤
        (18 + 128 * C * L ^ 2) * s ^ 2 := by
  obtain ⟨C, hC, hraw⟩ := exists_nativeActualCoarse_rawSecondMoment_explicit_bound
    D E hradius hcross S L hL Ncut σ U θ x₀ ν s hν hνs P hscale hp hq
  refine ⟨C, hC, ?_⟩
  exact (integral_cumulativeCellObservable_centered_sq_le_raw
    D (actualOddFiniteField D E hradius) Ncut σ U θ _ x₀ m₀ hm₀).trans
      (by simpa only [cumulativeCellObservable] using hraw)

/-- On the explicit periodic grid, the base variance bound multiplies only the
near factor `(2*d+1)^2`.  The original signed far-covariance input and `B` are
preserved literally. -/
theorem exists_nativeActualCoarse_centered_periodicGridAverage_explicit_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CompatibleO1.E3PhysicalComponentSignInput D)
    (L : ℝ) (hL : 0 ≤ L)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (x₀ : Lattice) (m₀ : ℝ) (d : ℕ)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s)
    (hm₀ : (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
      Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
        (by linarith) P)) x₀ ω ∂D.π) = m₀)
    {B : ℝ} (hB : 0 ≤ B)
    (hfar : ∀ q q', q' ∉ nearbyCells q d →
      (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
            (by linarith) P)) (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - m₀) *
        (cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
            (by linarith) P)) (cumulativeCellPeriodicGrid U (N := N) x₀ q') ω - m₀)
        ∂D.π) ≤ B) :
    ∃ C : ℝ, 0 < C ∧
      (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D (actualOddFiniteField D E hradius)
            Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
              (by linarith) P)) (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - m₀)) ^ 2
        ∂D.π) ≤ ((18 + 128 * C * L ^ 2) * s ^ 2) * (2 * (d : ℝ) + 1) ^ 2 + B := by
  obtain ⟨C, hC, hbase⟩ := exists_nativeActualCoarse_centeredSecondMoment_explicit_bound
    D E hradius hcross S L hL Ncut σ U θ x₀ m₀ ν s hν hνs P hscale hp hq hm₀
  refine ⟨C, hC, ?_⟩
  have hmain := integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_far_covariance
    D (actualOddFiniteField D E hradius) Ncut σ U θ hN x₀
    (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν (by linarith) P))
    m₀ d hB hfar
  exact hmain.trans (add_le_add
    (mul_le_mul_of_nonneg_right hbase (sq_nonneg _)) (le_refl B))

end
end SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase
