/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ActualCellSecondMomentBase

/-!
# An unconditional Cauchy--Schwarz far input for actual periodic cells

Even when two cells are far apart, their signed centered pair integral is at
most the common centered second moment transported from the base cell. This
uses only periodic translation and the pointwise Young inequality. It is not
a covariance-decay estimate: substituting it into the accepted near/far bound
leaves an additional additive base-moment term `S₀`.

The final native theorem therefore removes the separate `hfar`/`hB` premises
at the exact cost of replacing `B` by the explicit coarse second-moment bound.
All model, scale, datum, centering and periodic-grid hypotheses are retained.
-/

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellSecondMomentFarCS

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid
open O3ActualCellCentering O3ActualCellMixingAverage O3ActualCellSecondMomentNear
open O3ActualCellSecondMomentTranslation O3ActualCellSecondMomentBase
open SquareIce.CellAveraging
open InfiniteVolume.NativeO3LocalMoments
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- If two centered second moments are at most `A`, then their signed product
integral is at most `A`. The proof is the pointwise inequality
`2XY ≤ X² + Y²`; no independence or nonnegativity of the product is used. -/
theorem integral_cumulativeCellObservable_centered_mul_le_of_centered_sq_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x y : Lattice) (mx my A : ℝ)
    (hx : (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - mx) ^ 2
      ∂D.π) ≤ A)
    (hy : (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F y ω - my) ^ 2
      ∂D.π) ≤ A) :
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - mx) *
      (cumulativeCellObservable D hfinite Ncut σ U θ F y ω - my) ∂D.π) ≤ A := by
  let X : Environment → ℝ := fun ω =>
    cumulativeCellObservable D hfinite Ncut σ U θ F x ω - mx
  let Y : Environment → ℝ := fun ω =>
    cumulativeCellObservable D hfinite Ncut σ U θ F y ω - my
  change (∫ ω, X ω * Y ω ∂D.π) ≤ A
  change (∫ ω, X ω ^ 2 ∂D.π) ≤ A at hx
  change (∫ ω, Y ω ^ 2 ∂D.π) ≤ A at hy
  have hxy : Integrable (fun ω => X ω * Y ω) D.π := by
    exact integrable_cumulativeCellObservable_centered_mul
      D hfinite Ncut σ U θ F x y mx my
  have hx2 : Integrable (fun ω => X ω ^ 2) D.π := by
    simpa only [pow_two] using
      (integrable_cumulativeCellObservable_centered_mul
        D hfinite Ncut σ U θ F x x mx mx)
  have hy2 : Integrable (fun ω => Y ω ^ 2) D.π := by
    simpa only [pow_two] using
      (integrable_cumulativeCellObservable_centered_mul
        D hfinite Ncut σ U θ F y y my my)
  have hpoint (ω : Environment) : X ω * Y ω ≤ (X ω ^ 2 + Y ω ^ 2) / 2 := by
    nlinarith [sq_nonneg (X ω - Y ω)]
  calc
    (∫ ω, X ω * Y ω ∂D.π) ≤ ∫ ω, (X ω ^ 2 + Y ω ^ 2) / 2 ∂D.π :=
      integral_mono hxy ((hx2.add hy2).div_const 2) hpoint
    _ = ((∫ ω, X ω ^ 2 ∂D.π) + ∫ ω, Y ω ^ 2 ∂D.π) / 2 := by
      rw [integral_div, integral_add hx2 hy2]
    _ ≤ A := by linarith

/-- Every cell on the explicit period grid has exactly the base centered
second moment, with the same deterministic center. -/
theorem integral_cumulativeCellObservable_centered_sq_periodicGrid
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (x₀ : Lattice) (F : (Rect.Face U → ℝ) → ℝ) (m₀ : ℝ)
    (q : Fin N × Fin N) :
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F
        (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - m₀) ^ 2 ∂D.π) =
      ∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - m₀) ^ 2
        ∂D.π := by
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
    apply Prod.ext <;> simp
  rw [integral_cumulativeCellObservable_centered_sq_eq_of_period_translate
    D hfinite Ncut σ U θ F z hz hzoff
    (cumulativeCellPeriodicGrid U (N := N) x₀ q) m₀, hq]

/-- Far or near, every signed centered pair on the explicit period grid is at
most the base centered second moment. This is a Cauchy--Schwarz/Young bound,
not a mixing or covariance-decay assertion. -/
theorem integral_cumulativeCellObservable_centered_mul_periodicGrid_le_base
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (x₀ : Lattice) (F : (Rect.Face U → ℝ) → ℝ) (m₀ : ℝ)
    (q q' : Fin N × Fin N) :
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F
        (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - m₀) *
      (cumulativeCellObservable D hfinite Ncut σ U θ F
        (cumulativeCellPeriodicGrid U (N := N) x₀ q') ω - m₀) ∂D.π) ≤
      ∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - m₀) ^ 2
        ∂D.π := by
  apply integral_cumulativeCellObservable_centered_mul_le_of_centered_sq_le
  · rw [integral_cumulativeCellObservable_centered_sq_periodicGrid]
  · rw [integral_cumulativeCellObservable_centered_sq_periodicGrid]

/-- The accepted periodic-grid estimate with its far premise discharged by the
base-moment Young bound. If `S₀` bounds the base centered second moment, the
far contribution is exactly one additional additive `S₀`; no decay is claimed. -/
theorem integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_base
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (x₀ : Lattice) (F : (Rect.Face U → ℝ) → ℝ)
    (m₀ : ℝ) (d : ℕ) (S₀ : ℝ)
    (hbase : (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - m₀) ^ 2
      ∂D.π) ≤ S₀) :
    (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ F
            (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - m₀)) ^ 2 ∂D.π) ≤
      S₀ * (2 * (d : ℝ) + 1) ^ 2 + S₀ := by
  let V : ℝ := ∫ ω,
    (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - m₀) ^ 2 ∂D.π
  have hV : 0 ≤ V := integral_nonneg fun ω => sq_nonneg _
  have hmain :=
    integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_far_covariance
      D hfinite Ncut σ U θ hN x₀ F m₀ d hV
      (B := V) (fun q q' _ => by
        exact integral_cumulativeCellObservable_centered_mul_periodicGrid_le_base
          D hfinite Ncut σ U θ x₀ F m₀ q q')
  change (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - m₀) ^ 2
    ∂D.π) ≤ S₀ at hbase
  change V ≤ S₀ at hbase
  exact hmain.trans (add_le_add
    (mul_le_mul_of_nonneg_right hbase (sq_nonneg _)) hbase)

/-- Literal `actualOddFiniteField`/`cellCoarse` estimate without a separate far
covariance premise. The right side retains the explicit native base bound
and adds it once for the unconditional far contribution. -/
theorem exists_nativeActualCoarse_centered_periodicGridAverage_explicit_bound_no_far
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
        (by linarith) P)) x₀ ω ∂D.π) = m₀) :
    ∃ C : ℝ, 0 < C ∧
      (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D (actualOddFiniteField D E hradius)
            Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
              (by linarith) P)) (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - m₀)) ^ 2
        ∂D.π) ≤ ((18 + 128 * C * L ^ 2) * s ^ 2) * (2 * (d : ℝ) + 1) ^ 2 +
          (18 + 128 * C * L ^ 2) * s ^ 2 := by
  obtain ⟨C, hC, hbase⟩ := exists_nativeActualCoarse_centeredSecondMoment_explicit_bound
    D E hradius hcross S L hL Ncut σ U θ x₀ m₀ ν s hν hνs P hscale hp hq hm₀
  refine ⟨C, hC, ?_⟩
  exact integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_base
    D (actualOddFiniteField D E hradius) Ncut σ U θ hN x₀
    (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν (by linarith) P))
    m₀ d ((18 + 128 * C * L ^ 2) * s ^ 2) hbase

end
end SquareIce.ComponentBandBridge.O3ActualCellSecondMomentFarCS
