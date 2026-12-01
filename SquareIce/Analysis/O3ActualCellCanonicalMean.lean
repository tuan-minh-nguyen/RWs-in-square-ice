/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ActualCellSecondMomentBase
import SquareIce.Components.ActualFullPlaneComponentStatistics

/-!
# Canonical means and raw covariances on actual periodic cell grids

The cell-period translation has both even parity and zero grid-offset change.
Consequently every observable on the explicit periodic grid has the same first
moment as the observable at its base anchor.  Centering at this common actual
mean gives the literal covariance formula `E[Xq*Xr] - μ^2`; no zero-mean or
independence assumption is made.

The signed far-covariance form of the accepted near/far estimate is restated
with exactly this raw expression.  The final client is the native
`actualOddFiniteField`/`cellCoarse` response and retains all model, scale,
signed-far, and nonnegativity hypotheses.  Its near term uses the explicit
`(18 + 128*C*L^2)*s^2` base variance bound.
-/

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid
open O3ActualCellCentering O3ActualCellSecondMomentNear
open O3ActualCellSecondMomentTranslation O3ActualCellSecondMomentBase
open SquareIce.CellAveraging
open InfiniteVolume.NativeO3LocalMoments
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- The canonical first moment of a fixed-phase, fixed-offset actual cell
observable.  This is the ordinary integral under the stationary model; it is
not assumed to vanish. -/
noncomputable def cumulativeCellObservableMean
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x : Lattice) : ℝ :=
  ∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x ω ∂D.π

/-- Period translation preserves the ordinary first moment.  Both even parity
and the zero-offset-change condition are used; neither is silently omitted. -/
theorem integral_cumulativeCellObservable_eq_of_period_translate
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (z : Lattice) (hz : EvenFace z)
    (hzoff : offsetCast U z = 0) (x : Lattice) :
    (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x ω ∂D.π) =
      ∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F (x - z) ω ∂D.π := by
  simpa only [hzoff, sub_zero] using
    integral_cumulativeCellObservable_translate_of_even
      D hfinite Ncut σ U θ F z hz x

/-- Every member of the explicit cell-period grid has the base cell's actual
mean.  The displacement is `c q - x₀`, not an arbitrary lattice translate. -/
theorem cumulativeCellObservableMean_periodicGrid
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (x₀ : Lattice) (F : (Rect.Face U → ℝ) → ℝ)
    (q : Fin N × Fin N) :
    cumulativeCellObservableMean D hfinite Ncut σ U θ F
        (cumulativeCellPeriodicGrid U (N := N) x₀ q) =
      cumulativeCellObservableMean D hfinite Ncut σ U θ F x₀ := by
  let z : Lattice := (2 * (U.m : ℤ) * (q.1.val : ℤ),
    2 * (U.n : ℤ) * (q.2.val : ℤ))
  have hz : EvenFace z := by
    change Even (2 * (U.m : ℤ) * (q.1.val : ℤ) +
      2 * (U.n : ℤ) * (q.2.val : ℤ))
    simpa only [mul_assoc] using
      (even_two_mul ((U.m : ℤ) * (q.1.val : ℤ))).add
        (even_two_mul ((U.n : ℤ) * (q.2.val : ℤ)))
  have hzoff : offsetCast U z = 0 := by
    apply Prod.ext <;> simp [z, offsetCast, mul_assoc]
  have hq : cumulativeCellPeriodicGrid U (N := N) x₀ q - z = x₀ := by
    dsimp only [cumulativeCellPeriodicGrid, z]
    abel
  unfold cumulativeCellObservableMean
  rw [integral_cumulativeCellObservable_eq_of_period_translate
    D hfinite Ncut σ U θ F z hz hzoff
      (cumulativeCellPeriodicGrid U (N := N) x₀ q), hq]

/-- At the common canonical mean, the signed centered pair integral is exactly
the raw cross-moment minus `μ^2`.  Both first-moment identities are supplied
by the periodic-grid theorem above. -/
theorem integral_cumulativeCellObservable_centered_mul_periodicGrid
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (x₀ : Lattice) (F : (Rect.Face U → ℝ) → ℝ)
    (q q' : Fin N × Fin N) :
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F
        (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω -
        cumulativeCellObservableMean D hfinite Ncut σ U θ F x₀) *
      (cumulativeCellObservable D hfinite Ncut σ U θ F
        (cumulativeCellPeriodicGrid U (N := N) x₀ q') ω -
        cumulativeCellObservableMean D hfinite Ncut σ U θ F x₀) ∂D.π) =
      (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F
        (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω *
        cumulativeCellObservable D hfinite Ncut σ U θ F
          (cumulativeCellPeriodicGrid U (N := N) x₀ q') ω ∂D.π) -
        (cumulativeCellObservableMean D hfinite Ncut σ U θ F x₀) ^ 2 := by
  have hμq : (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F
      (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω ∂D.π) =
      cumulativeCellObservableMean D hfinite Ncut σ U θ F x₀ := by
    exact cumulativeCellObservableMean_periodicGrid
      D hfinite Ncut σ U θ x₀ F q
  have hμq' : (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F
      (cumulativeCellPeriodicGrid U (N := N) x₀ q') ω ∂D.π) =
      cumulativeCellObservableMean D hfinite Ncut σ U θ F x₀ := by
    exact cumulativeCellObservableMean_periodicGrid
      D hfinite Ncut σ U θ x₀ F q'
  simpa only [pow_two] using
    integral_cumulativeCellObservable_centered_mul
      D hfinite Ncut σ U θ F
      (cumulativeCellPeriodicGrid U (N := N) x₀ q)
      (cumulativeCellPeriodicGrid U (N := N) x₀ q')
      (cumulativeCellObservableMean D hfinite Ncut σ U θ F x₀)
      (cumulativeCellObservableMean D hfinite Ncut σ U θ F x₀) hμq hμq'

/-- Periodic-grid near/far estimate with the far input written through raw
cross-moments.  The premise is signed (`≤ B`, not an absolute-value bound), so
negative covariances are retained rather than discarded. -/
theorem integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_raw_far_covariance
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (x₀ : Lattice) (F : (Rect.Face U → ℝ) → ℝ)
    (d : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hfar : ∀ q q', q' ∉ nearbyCells q d →
      (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F
        (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω *
        cumulativeCellObservable D hfinite Ncut σ U θ F
          (cumulativeCellPeriodicGrid U (N := N) x₀ q') ω ∂D.π) -
        (cumulativeCellObservableMean D hfinite Ncut σ U θ F x₀) ^ 2 ≤ B) :
    (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ F
            (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω -
            cumulativeCellObservableMean D hfinite Ncut σ U θ F x₀)) ^ 2 ∂D.π) ≤
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω -
        cumulativeCellObservableMean D hfinite Ncut σ U θ F x₀) ^ 2 ∂D.π) *
        (2 * (d : ℝ) + 1) ^ 2 + B := by
  apply integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_far_covariance
    D hfinite Ncut σ U θ hN x₀ F
      (cumulativeCellObservableMean D hfinite Ncut σ U θ F x₀) d hB
  intro q q' hfar'
  rw [integral_cumulativeCellObservable_centered_mul_periodicGrid
    D hfinite Ncut σ U θ x₀ F q q']
  exact hfar q q' hfar'

/-- Literal native `actualOddFiniteField`/`cellCoarse` client.  Its center is
definitionally the actual base-cell mean, its far hypothesis uses raw
cross-moments minus that mean squared, and all statistical and scale inputs
remain explicit. -/
theorem native_actualCoarse_centeredAtMean_periodicGridAverage_of_raw_far_covariance
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CompatibleO1.E3PhysicalComponentSignInput D)
    (L : ℝ) (hL : 0 ≤ L)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (x₀ : Lattice) (d : ℕ)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s)
    {B : ℝ} (hB : 0 ≤ B)
    (hfar : ∀ q q', q' ∉ nearbyCells q d →
      (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
          (by linarith) P)) (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω *
        cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
            (by linarith) P)) (cumulativeCellPeriodicGrid U (N := N) x₀ q') ω
        ∂D.π) -
        (cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
          Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
            (by linarith) P)) x₀) ^ 2 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
      (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D (actualOddFiniteField D E hradius)
            Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
              (by linarith) P)) (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω -
            cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
              Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
                (by linarith) P)) x₀)) ^ 2 ∂D.π) ≤
        ((18 + 128 * C * L ^ 2) * s ^ 2) * (2 * (d : ℝ) + 1) ^ 2 + B := by
  obtain ⟨C, hC, hbase⟩ := exists_nativeActualCoarse_centeredSecondMoment_explicit_bound
    D E hradius hcross S L hL Ncut σ U θ x₀
    (cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
      Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
        (by linarith) P)) x₀)
    ν s hν hνs P hscale hp hq rfl
  refine ⟨C, hC, ?_⟩
  have hmain :=
    integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_raw_far_covariance
      D (actualOddFiniteField D E hradius) Ncut σ U θ hN x₀
      (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν (by linarith) P))
      d hB hfar
  exact hmain.trans (add_le_add
    (mul_le_mul_of_nonneg_right hbase (sq_nonneg _)) (le_refl B))

end
end SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean
