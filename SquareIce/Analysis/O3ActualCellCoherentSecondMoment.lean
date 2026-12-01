/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ActualCellSecondMomentFarCSClient
import SquareIce.Analysis.O3ActualCellSecondMomentLeastSquares
import SquareIce.Components.CoherentBandAndShear

/-!
# Actual-cell second moments with the corrected coherent sign input

The arbitrary-radius interval observable is selected-field coherent, so the
corrected `CoherentE3Input` suffices for its Khintchine even-moment estimate.
This module transports that estimate to the literal fixed-phase, fixed-offset
actual coarse response, then to its canonical-mean periodic-grid average with
the same unconditional Young far contribution as the legacy client.

No legacy sign record, extra cancellation hypothesis, far-covariance estimate,
or bounded-current premise is introduced.
-/

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open ComponentBandBridge.ActualNormalizedSourceEnergy
open CellGrid FiniteCell FiniteCell.Grid
open O3ActualCellCentering O3ActualCellSecondMomentBase
open O3ActualCellSecondMomentTranslation O3ActualCellSecondMomentFarCS
open O3ActualCellSecondMomentLeastSquares
open SquareIce.CellAveraging
open InfiniteVolume.NativeO3LocalMoments
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open CompatibleO1.CoherentConsumer O1O3CoherentBatch

noncomputable section

/-- Every cumulative actual normalized height has the logarithmic even-moment
bound under the corrected coherent sign law. The constant can depend on `p`,
but not on the cutoff or lattice point. -/
theorem coherent_exists_cumulativeOriginalNormalizedValue_even_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x : Lattice),
      (∫ ω, cumulativeOriginalNormalizedValue D
        (actualOddFiniteField D E hradius) N x ω ^ (2 * p) ∂D.π) ≤
        C * (N + 1 : ℝ) ^ p := by
  obtain ⟨A, B, hA, hB, hbound⟩ :=
    exists_cumulativeOriginalNormalizedValue_factorial_bound_coherent
      D E hradius hcross S
  refine ⟨A * B ^ p * ((2 * p).factorial : ℝ), by positivity, ?_⟩
  intro N x
  calc
    _ ≤ A * (B * (N + 1 : ℝ)) ^ p * ((2 * p).factorial : ℝ) :=
      hbound p hp N x
    _ = (A * B ^ p * ((2 * p).factorial : ℝ)) * (N + 1 : ℝ) ^ p := by
      rw [mul_pow]
      ring

/-- Raw second moment of the literal native coarse response, with only the
corrected coherent sign premise. -/
theorem coherent_exists_nativeActualCoarse_rawSecondMoment_explicit_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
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
    coherent_exists_cumulativeOriginalNormalizedValue_even_bound
      D E hradius hcross S 2 (by norm_num)
  refine ⟨C, hC, ?_⟩
  have hs0 : 0 < s := by linarith
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite Ncut
  let A := phaseCellDataFixedMapOfFiniteRange G hrange σ U θ x₀
  have hface (z : Rect.Face U) : (∫ ω, A.toFun ω z ^ 4 ∂D.π) ≤
      C * (Ncut + 1 : ℝ) ^ 2 := by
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

/-- Centered second moment at a supplied actual mean, retaining exactly the
same scale, datum, and coherent-sign inputs as the raw estimate. -/
theorem coherent_exists_nativeActualCoarse_centeredSecondMoment_explicit_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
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
  obtain ⟨C, hC, hraw⟩ := coherent_exists_nativeActualCoarse_rawSecondMoment_explicit_bound
    D E hradius hcross S L hL Ncut σ U θ x₀ ν s hν hνs P hscale hp hq
  refine ⟨C, hC, ?_⟩
  exact (integral_cumulativeCellObservable_centered_sq_le_raw
    D (actualOddFiniteField D E hradius) Ncut σ U θ _ x₀ m₀ hm₀).trans
      (by simpa only [cumulativeCellObservable] using hraw)

/-- Literal canonical-mean centered client with corrected coherent E3 input. -/
theorem coherent_native_actualCoarse_centeredAtMean_explicit_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x₀ : Lattice)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s) :
    ∃ C : ℝ, 0 < C ∧
      (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
          (by linarith) P)) x₀ ω -
        ∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
            (by linarith) P)) x₀ ω ∂D.π) ^ 2 ∂D.π) ≤
        (18 + 128 * C * L ^ 2) * s ^ 2 := by
  exact coherent_exists_nativeActualCoarse_centeredSecondMoment_explicit_bound
    D E hradius hcross S L hL Ncut σ U θ x₀
    (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
      Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
        (by linarith) P)) x₀ ω ∂D.π)
    ν s hν hνs P hscale hp hq rfl

/-- The full periodic-grid no-far client under corrected coherent E3. The far
part is only the proved Young contribution; no covariance decay is asserted. -/
theorem coherent_native_actualCoarse_centeredAtMean_periodicGridAverage_explicit_bound_no_far
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (x₀ : Lattice) (d : ℕ)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s) :
    ∃ C : ℝ, 0 < C ∧
      (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D (actualOddFiniteField D E hradius)
            Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
              (by linarith) P)) (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω -
            ∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
              Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
                (by linarith) P)) x₀ ω ∂D.π)) ^ 2 ∂D.π) ≤
        ((18 + 128 * C * L ^ 2) * s ^ 2) * (2 * (d : ℝ) + 1) ^ 2 +
          (18 + 128 * C * L ^ 2) * s ^ 2 := by
  obtain ⟨C, hC, hbase⟩ := coherent_native_actualCoarse_centeredAtMean_explicit_bound
    D E hradius hcross S L hL Ncut σ U θ x₀ ν s hν hνs P hscale hp hq
  refine ⟨C, hC, ?_⟩
  exact integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_base
    D (actualOddFiniteField D E hradius) Ncut σ U θ hN x₀
    (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν (by linarith) P))
    (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
      Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
        (by linarith) P)) x₀ ω ∂D.π)
    d ((18 + 128 * C * L ^ 2) * s ^ 2) hbase

/-- Exact deterministic least-squares centering for the same native response,
now with the corrected coherent sign premise as its only sign-law input. -/
theorem coherent_native_actualCoarse_canonicalMean_leastSquares_explicit_bounds
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x₀ : Lattice)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s) :
    let X : Environment → ℝ := fun ω =>
      cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
          (by linarith) P)) x₀ ω
    let m₀ : ℝ := ∫ ω, X ω ∂D.π
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ,
      (∫ ω, (X ω - c) ^ 2 ∂D.π) =
          (∫ ω, (X ω - m₀) ^ 2 ∂D.π) + (c - m₀) ^ 2 ∧
        (c - m₀) ^ 2 ≤ ∫ ω, (X ω - c) ^ 2 ∂D.π ∧
        (∫ ω, (X ω - m₀) ^ 2 ∂D.π) ≤ ∫ ω, (X ω - c) ^ 2 ∂D.π ∧
        (∫ ω, (X ω - c) ^ 2 ∂D.π) ≤
          (18 + 128 * C * L ^ 2) * s ^ 2 + (c - m₀) ^ 2 := by
  let X : Environment → ℝ := fun ω =>
    cumulativeCellObservable D (actualOddFiniteField D E hradius)
      Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
        (by linarith) P)) x₀ ω
  let m₀ : ℝ := ∫ ω, X ω ∂D.π
  change ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ,
    (∫ ω, (X ω - c) ^ 2 ∂D.π) =
        (∫ ω, (X ω - m₀) ^ 2 ∂D.π) + (c - m₀) ^ 2 ∧
      (c - m₀) ^ 2 ≤ ∫ ω, (X ω - c) ^ 2 ∂D.π ∧
      (∫ ω, (X ω - m₀) ^ 2 ∂D.π) ≤ ∫ ω, (X ω - c) ^ 2 ∂D.π ∧
      (∫ ω, (X ω - c) ^ 2 ∂D.π) ≤
        (18 + 128 * C * L ^ 2) * s ^ 2 + (c - m₀) ^ 2
  obtain ⟨C, hC, hbase⟩ := coherent_native_actualCoarse_centeredAtMean_explicit_bound
    D E hradius hcross S L hL Ncut σ U θ x₀ ν s hν hνs P hscale hp hq
  refine ⟨C, hC, fun c => ?_⟩
  have hid : (∫ ω, (X ω - c) ^ 2 ∂D.π) =
      (∫ ω, (X ω - m₀) ^ 2 ∂D.π) + (c - m₀) ^ 2 :=
    integral_cumulativeCellObservable_sub_sq_eq_canonicalMean_add_error
      D (actualOddFiniteField D E hradius) Ncut σ U θ _ x₀ c
  have hvar : 0 ≤ ∫ ω, (X ω - m₀) ^ 2 ∂D.π :=
    integral_nonneg fun ω => sq_nonneg (X ω - m₀)
  refine ⟨hid, ?_, ?_, ?_⟩
  · rw [hid]
    exact le_add_of_nonneg_left hvar
  · rw [hid]
    exact le_add_of_nonneg_right (sq_nonneg (c - m₀))
  · rw [hid]
    exact add_le_add hbase (le_refl ((c - m₀) ^ 2))

end
end SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment
