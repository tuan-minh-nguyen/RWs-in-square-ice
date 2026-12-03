/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3WideCorrectorBoundaryStatisticsClient
import SquareIce.Components.CumulativeChangingCellQuadraticShearMoment
import SquareIce.Components.O3FiniteSetMaximum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

/-!
# Native interval source moments for wide correctors

The fixed-phase native interval is transported back to the original
arbitrary-radius field on the translate of each actual cell face. The
original arbitrary-radius maximum theorem then bounds the second moment of
`cellFaceMaxSq` on that same image of the cell faces. Stationarity is used
only for the checkerboard phase translation; no conditional law or product
factorization is introduced.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.SourceMoments

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation
open CellGrid.Rect
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.CumulativeChangingCellQuadraticShearMoment
open SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments
open SquareIce.ComponentBandBridge.CumulativeChangingCellAddedSignResampling
open SquareIce.ComponentBandBridge.O3FiniteSetMaximum
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundaryStatistics
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.Moments.Client
open SquareIce.InfiniteVolume.NativeO3MaximumMoments
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.TorusLimit
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.InfiniteVolume.NativeAbsoluteBandKhintchineRate

noncomputable section

local instance sourceNonemptyFace (U : Rect) : Nonempty (Face U) :=
  ⟨(⟨0, U.hm⟩, ⟨0, U.hn⟩)⟩

/-- The image of the literal cell faces at one fixed checkerboard phase. -/
def nativeFaceImage (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice) :
    Finset Lattice :=
  Finset.univ.image (fun f : Face U =>
    cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ)) - phaseAnchor σ)

lemma nativeFaceImage_nonempty (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice) :
    (nativeFaceImage σ U θ x).Nonempty := by
  let f₀ : Face U := (⟨0, U.hm⟩, ⟨0, U.hn⟩)
  exact ⟨cellAnchor U θ x + ((f₀.1.val : ℤ), (f₀.2.val : ℤ)) - phaseAnchor σ,
    Finset.mem_image.mpr ⟨f₀, Finset.mem_univ _, rfl⟩⟩

/-- Every fixed-phase cell-face value is the original arbitrary-radius
interval evaluated at the corresponding translated face and environment. -/
theorem nativeIntervalCellDataMap_eq_normalizedBandBetween
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M K : ℕ} (hMN : M ≤ K) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ω : Environment) (f : Face U) :
    (nativeIntervalCellDataMap D hfinite M K σ U θ x).toFun ω f =
      normalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ K)
        (intervalCylinder D hfinite ((2 : ℝ) ^ M) ((2 : ℝ) ^ K)
          (cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ)) - phaseAnchor σ))
        (cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ)) - phaseAnchor σ)
        (translate (phaseAnchor σ) ω) := by
  let z := phaseAnchor σ
  let y := cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ)) - z
  let sI := intervalCylinder D hfinite ((2 : ℝ) ^ M) ((2 : ℝ) ^ K) y
  let sK := cumulativeTailCylinder D hfinite K y
  have hR : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
  have hsub : sI ⊆ sK :=
    intervalCylinder_subset_cumulativeTailCylinder_of_upper D hfinite hR K y
  have hbetween := normalizedBandBetween_eq_of_subset
    D hfinite hR y hsub (translate z ω)
  have hband := normalizedBandBetween_pow_pow_eq_cumulativeInterval_of_cover
    D hfinite hMN sK y (translate z ω) (fun n hn =>
      dyadicCandidates_subset_cumulativeTailCylinder D hfinite
        (N := K) (n := n) (by
          have hn' := Finset.mem_range.mp hn
          omega) y)
  change cumulativeIntervalPhaseValue D hfinite M K σ
    (cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ))) ω =
    normalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ K) sI y (translate z ω)
  change normalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ K) sI y
      (translate z ω) = normalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ K)
        sK y (translate z ω) at hbetween
  calc
    _ = ∑ n ∈ Finset.Ico (M + 1) (K + 1),
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
          y (translate z ω) := rfl
    _ = normalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ K)
        sK y (translate z ω) := hband.symm
    _ = normalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ K)
        sI y (translate z ω) := hbetween.symm

lemma normalizedBandBetween_sq_le_finiteSetMaxSq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (R L : ℝ) (V : Finset Lattice) (hV : V.Nonempty) (y : Lattice)
    (hy : y ∈ V) (ω : Environment) :
    normalizedBandBetween R L (intervalCylinder D hfinite R L y) y ω ^ 2 ≤
      finiteSetMaxSq V hV (fun y => normalizedBandBetween R L
        (intervalCylinder D hfinite R L y) y) ω := by
  exact Finset.le_sup' (fun y : Lattice => normalizedBandBetween R L
    (intervalCylinder D hfinite R L y) y ω ^ 2) hy

/-- The maximum over the actual cell faces is bounded by the original
finite-set maximum on their translated image. -/
lemma cellFaceMaxSq_le_finiteSetMaxSq_translate
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M K : ℕ} (hMN : M ≤ K) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ω : Environment) :
    let X : Lattice → Environment → ℝ := fun y =>
      normalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ K)
        (intervalCylinder D hfinite ((2 : ℝ) ^ M) ((2 : ℝ) ^ K) y) y
    cellFaceMaxSq U ((nativeIntervalCellDataMap D hfinite M K σ U θ x).toFun ω) ≤
      finiteSetMaxSq (nativeFaceImage σ U θ x) (nativeFaceImage_nonempty σ U θ x)
        X (translate (phaseAnchor σ) ω) := by
  dsimp only
  obtain ⟨f, _hf, hmax⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    Finset.univ_nonempty (fun f : Face U =>
      (nativeIntervalCellDataMap D hfinite M K σ U θ x).toFun ω f ^ 2)
  have hrep := nativeIntervalCellDataMap_eq_normalizedBandBetween
    D hfinite hMN σ U θ x ω f
  have hle : normalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ K)
      (intervalCylinder D hfinite ((2 : ℝ) ^ M) ((2 : ℝ) ^ K)
        (cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ)) - phaseAnchor σ))
      (cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ)) - phaseAnchor σ)
      (translate (phaseAnchor σ) ω) ^ 2 ≤
    finiteSetMaxSq (nativeFaceImage σ U θ x) (nativeFaceImage_nonempty σ U θ x)
      (fun y => normalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ K)
        (intervalCylinder D hfinite ((2 : ℝ) ^ M) ((2 : ℝ) ^ K) y) y)
      (translate (phaseAnchor σ) ω) := by
    exact normalizedBandBetween_sq_le_finiteSetMaxSq D hfinite
      ((2 : ℝ) ^ M) ((2 : ℝ) ^ K) (nativeFaceImage σ U θ x)
      (nativeFaceImage_nonempty σ U θ x) _
      (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩)
      (translate (phaseAnchor σ) ω)
  exact hmax.trans_le ((congrArg (fun t : ℝ => t ^ 2) hrep).trans_le hle)

lemma integrable_originalInterval_finiteSetMaxSq_sq_translate
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (R L : ℝ) (V : Finset Lattice) (hV : V.Nonempty) (z : Lattice) :
    Integrable (fun ω => finiteSetMaxSq V hV
      (fun y => normalizedBandBetween R L (intervalCylinder D hfinite R L y) y)
      (translate z ω) ^ 2) D.π := by
  let X : Lattice → Environment → ℝ := fun y =>
    normalizedBandBetween R L (intervalCylinder D hfinite R L y) y
  let H : Environment → ℝ := fun ω => finiteSetMaxSq V hV X ω
  have hmeas : Measurable H := by
    have hm : Measurable (V.sup' hV (fun y => fun ω => X y ω ^ 2)) := by
      apply Finset.measurable_sup'
      intro y _hy
      exact (measurable_normalizedBandBetween R L _ y).pow_const _
    convert hm using 1
    ext ω
    simp only [H, finiteSetMaxSq, Finset.sup'_apply]
  have hsum : Integrable (fun ω => ∑ y ∈ V, X y ω ^ (2 * 2)) D.π := by
    apply integrable_finsetSum
    intro y _hy
    exact integrable_normalizedBandBetween_pow_two_mul D R L _ y 2
  have hHi : Integrable (fun ω => H ω ^ 2) D.π := by
    apply hsum.mono' (hmeas.pow_const _).aestronglyMeasurable
    exact ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (pow_nonneg (finiteSetMaxSq_nonneg V hV X ω) 2)]
      exact finiteSetMaxSq_pow_le_sum V hV X ω 2)
  exact (D.stationary z).integrable_comp_of_integrable hHi

/-- The second moment of the native fixed-phase cell maximum is controlled by
the original arbitrary-radius interval estimate on exactly the cell's image. -/
theorem exists_nativeInterval_cellFaceMaxSq_sq_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ {M K : ℕ}, M ≤ K →
      ∀ (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice),
      let hfinite := actualOddFiniteField D E hradius
      (∫ ω, cellFaceMaxSq U
        ((nativeIntervalCellDataMap D hfinite M K σ U θ x).toFun ω) ^ 2 ∂D.π) ≤
        A * (B * (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ K) : ℝ)) ^ 2 *
          ((3 : ℝ) + Real.logb 2
            (2 + ((nativeFaceImage σ U θ x).card : ℝ))) ^ 4 := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨A, B, hA, hB, hbound⟩ := exists_intervalFiniteSetMaxSq_pow_bound
    D E hradius hcross S
  refine ⟨A, B, hA, hB, ?_⟩
  intro M K hMN σ U θ x
  let V : Finset Lattice := nativeFaceImage σ U θ x
  have hV : V.Nonempty := nativeFaceImage_nonempty σ U θ x
  let X : Lattice → Environment → ℝ := fun y =>
    normalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ K)
      (intervalCylinder D hfinite ((2 : ℝ) ^ M) ((2 : ℝ) ^ K) y) y
  let Z : Environment → ℝ := fun ω => finiteSetMaxSq V hV X ω ^ 2
  have hR : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
  have hm := hbound 2 (by omega) ((2 : ℝ) ^ M) ((2 : ℝ) ^ K) hR V hV
  have hleft : Integrable (fun ω => cellFaceMaxSq U
      ((nativeIntervalCellDataMap D hfinite M K σ U θ x).toFun ω) ^ 2) D.π :=
    (nativeIntervalCellDataMap D hfinite M K σ U θ x).integrable_comp
      (fun g => cellFaceMaxSq U g ^ 2)
  have hright : Integrable (fun ω => Z (translate (phaseAnchor σ) ω)) D.π :=
    integrable_originalInterval_finiteSetMaxSq_sq_translate D hfinite
      ((2 : ℝ) ^ M) ((2 : ℝ) ^ K) V hV (phaseAnchor σ)
  have htrans : (∫ ω, Z (translate (phaseAnchor σ) ω) ∂D.π) = ∫ ω, Z ω ∂D.π :=
    MeasurePreserving.integral_comp' (f := translateEquiv (phaseAnchor σ))
      (D.stationary (phaseAnchor σ)) Z
  dsimp only
  calc
    (∫ ω, cellFaceMaxSq U
      ((nativeIntervalCellDataMap D hfinite M K σ U θ x).toFun ω) ^ 2 ∂D.π) ≤
        ∫ ω, Z (translate (phaseAnchor σ) ω) ∂D.π := by
      apply integral_mono hleft hright
      intro ω
      have hpoint := cellFaceMaxSq_le_finiteSetMaxSq_translate
        D hfinite hMN σ U θ x ω
      have hsq := (sq_le_sq₀ (cellFaceMaxSq_nonneg U _)
        (finiteSetMaxSq_nonneg V hV X _)).mpr hpoint
      exact hsq
    _ = ∫ ω, Z ω ∂D.π := htrans
    _ ≤ A * (B * (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ K) : ℝ)) ^ 2 *
        ((2 + 1 : ℝ) + Real.logb 2 (2 + (V.card : ℝ))) ^ (2 * 2) := by
      simpa only [Z, X, Nat.cast_ofNat] using hm
    _ = A * (B * (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ K) : ℝ)) ^ 2 *
        ((3 : ℝ) + Real.logb 2 (2 + (V.card : ℝ))) ^ 4 := by norm_num

end
end SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.SourceMoments
