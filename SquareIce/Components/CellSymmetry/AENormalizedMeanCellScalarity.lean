/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CellSymmetry.AENormalizedMeanCellFixedBand

set_option maxHeartbeats 800000

/-!
# Exact fixed-band scalarity criterion

Reflection or transposition invariance of the environment measure does not by
itself identify a marked band's response at transformed data with its original
response.  This file records that missing same-marked datum covariance
explicitly.  On the native axes, it is equivalent to scalarity of the `pp` and
`qq` blocks.  The equivalence is only a criterion: neither side is assumed for
the augmented client, and no scalar coefficient is manufactured.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open SquareIce.CelisoReflection
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoTranspose
open SquareIce.CelisoTranspose.DihedralObservable
open TorusLimit

noncomputable section

/-- The potential block of the actual fixed-band normalized matrix. -/
noncomputable def normalizedMeanCellPPBlock {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) (B : AEActualBandData D ι) (σ : Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => normalizedMeanCellMatrix μ B σ hN ν hν (Sum.inl i) (Sum.inl j)

/-- The flux block of the same matrix and normalization. -/
noncomputable def normalizedMeanCellQQBlock {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) (B : AEActualBandData D ι) (σ : Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => normalizedMeanCellMatrix μ B σ hN ν hν (Sum.inr i) (Sum.inr j)

/-- Image of the potential response entries under a datum-axis equivalence.
The band, environment measure, phase, cell and weight are all unchanged. -/
noncomputable def potentialDatumImage {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) (B : AEActualBandData D ι) (σ : Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (ρ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => centreResponse μ (phaseObservable B σ) hN ν hν
    (pair (ρ (![CelisoTranspose.SquareOrbit.e0,
      CelisoTranspose.SquareOrbit.e1] i)) 0)
    (pair (ρ (![CelisoTranspose.SquareOrbit.e0,
      CelisoTranspose.SquareOrbit.e1] j)) 0)

/-- The corresponding flux response image. -/
noncomputable def fluxDatumImage {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) (B : AEActualBandData D ι) (σ : Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (ρ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => centreResponse μ (phaseObservable B σ) hN ν hν
    (pair 0 (ρ (![CelisoTranspose.SquareOrbit.e0,
      CelisoTranspose.SquareOrbit.e1] i)))
    (pair 0 (ρ (![CelisoTranspose.SquareOrbit.e0,
      CelisoTranspose.SquareOrbit.e1] j)))

/-- **Exact missing geometric premise.**  Scalar diagonal blocks are
 equivalent to same-marked reflection and transpose covariance on the native
 response axes.  These covariance statements are not the fair conversion of a
 transposed marked representative, and are not implied merely by symmetry of
 the integrated environment law. -/
theorem normalizedMeanCell_diagonalScalar_iff_sameMarked_axisCovariance
    {D : StationaryModel} {ι : Type*} (μ : Measure Environment)
    (B : AEActualBandData D ι) (σ : Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    (normalizedMeanCellPPBlock μ B σ hN ν hν =
        normalizedMeanCellPPBlock μ B σ hN ν hν 0 0 •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      normalizedMeanCellQQBlock μ B σ hN ν hν =
        normalizedMeanCellQQBlock μ B σ hN ν hν 0 0 •
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) ↔
    (potentialDatumImage μ B σ hN ν hν GridReflection.reflectDatumAxis =
        normalizedMeanCellPPBlock μ B σ hN ν hν ∧
      potentialDatumImage μ B σ hN ν hν transposeDatumAxis =
        normalizedMeanCellPPBlock μ B σ hN ν hν ∧
      fluxDatumImage μ B σ hN ν hν GridReflection.reflectDatumAxis =
        normalizedMeanCellQQBlock μ B σ hN ν hν ∧
      fluxDatumImage μ B σ hN ν hν transposeDatumAxis =
        normalizedMeanCellQQBlock μ B σ hN ν hν) := by
  constructor
  · rintro ⟨hpp, hqq⟩
    have hP (i j : Fin 2) : normalizedMeanCellPPBlock μ B σ hN ν hν i j =
        if i = j then normalizedMeanCellPPBlock μ B σ hN ν hν 0 0 else 0 := by
      rw [hpp]
      by_cases hij : i = j <;> simp [hij]
    have hQ (i j : Fin 2) : normalizedMeanCellQQBlock μ B σ hN ν hν i j =
        if i = j then normalizedMeanCellQQBlock μ B σ hN ν hν 0 0 else 0 := by
      rw [hqq]
      by_cases hij : i = j <;> simp [hij]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      rw [hP]
      fin_cases i <;> fin_cases j <;>
        simp [potentialDatumImage,
          CelisoTranspose.SquareOrbit.reflect_e0,
          CelisoTranspose.SquareOrbit.reflect_e1,
          centreResponse_neg_left, centreResponse_neg_right']
      all_goals
        first
        | (simp [normalizedMeanCellPPBlock, normalizedMeanCellMatrix,
            nativeMeanCellBasis]; done)
        | simpa [normalizedMeanCellPPBlock, normalizedMeanCellMatrix,
            nativeMeanCellBasis] using hP 0 1
        | simpa [normalizedMeanCellPPBlock, normalizedMeanCellMatrix,
            nativeMeanCellBasis] using hP 1 0
        | simpa [normalizedMeanCellPPBlock, normalizedMeanCellMatrix,
            nativeMeanCellBasis] using hP 1 1
    · ext i j
      rw [hP]
      fin_cases i <;> fin_cases j <;>
        simp [potentialDatumImage,
          CelisoTranspose.SquareOrbit.transpose_e0,
          CelisoTranspose.SquareOrbit.transpose_e1]
      all_goals
        first
        | (simp [normalizedMeanCellPPBlock, normalizedMeanCellMatrix,
            nativeMeanCellBasis]; done)
        | simpa [normalizedMeanCellPPBlock, normalizedMeanCellMatrix,
            nativeMeanCellBasis] using hP 0 1
        | simpa [normalizedMeanCellPPBlock, normalizedMeanCellMatrix,
            nativeMeanCellBasis] using hP 1 0
        | simpa [normalizedMeanCellPPBlock, normalizedMeanCellMatrix,
            nativeMeanCellBasis] using hP 1 1
    · ext i j
      rw [hQ]
      fin_cases i <;> fin_cases j <;>
        simp [fluxDatumImage,
          CelisoTranspose.SquareOrbit.reflect_e0,
          CelisoTranspose.SquareOrbit.reflect_e1,
          centreResponse_neg_left, centreResponse_neg_right']
      all_goals
        first
        | (simp [normalizedMeanCellQQBlock, normalizedMeanCellMatrix,
            nativeMeanCellBasis]; done)
        | simpa [normalizedMeanCellQQBlock, normalizedMeanCellMatrix,
            nativeMeanCellBasis] using hQ 0 1
        | simpa [normalizedMeanCellQQBlock, normalizedMeanCellMatrix,
            nativeMeanCellBasis] using hQ 1 0
        | simpa [normalizedMeanCellQQBlock, normalizedMeanCellMatrix,
            nativeMeanCellBasis] using hQ 1 1
    · ext i j
      rw [hQ]
      fin_cases i <;> fin_cases j <;>
        simp [fluxDatumImage,
          CelisoTranspose.SquareOrbit.transpose_e0,
          CelisoTranspose.SquareOrbit.transpose_e1]
      all_goals
        first
        | (simp [normalizedMeanCellQQBlock, normalizedMeanCellMatrix,
            nativeMeanCellBasis]; done)
        | simpa [normalizedMeanCellQQBlock, normalizedMeanCellMatrix,
            nativeMeanCellBasis] using hQ 0 1
        | simpa [normalizedMeanCellQQBlock, normalizedMeanCellMatrix,
            nativeMeanCellBasis] using hQ 1 0
        | simpa [normalizedMeanCellQQBlock, normalizedMeanCellMatrix,
            nativeMeanCellBasis] using hQ 1 1
  · rintro ⟨hpr, hpt, hqr, hqt⟩
    have hp01 : normalizedMeanCellPPBlock μ B σ hN ν hν 0 1 = 0 := by
      have h := congrFun (congrFun hpr (0 : Fin 2)) (1 : Fin 2)
      have h' : -normalizedMeanCellPPBlock μ B σ hN ν hν 0 1 =
          normalizedMeanCellPPBlock μ B σ hN ν hν 0 1 := by
        simpa [potentialDatumImage, normalizedMeanCellPPBlock,
          normalizedMeanCellMatrix, nativeMeanCellBasis,
          CelisoTranspose.SquareOrbit.reflect_e0,
          CelisoTranspose.SquareOrbit.reflect_e1,
          pair_neg_zero, centreResponse_neg_left] using h
      linarith
    have hp10 : normalizedMeanCellPPBlock μ B σ hN ν hν 1 0 = 0 := by
      have hs := normalizedMeanCellMatrix_isSymm μ B σ hN ν hν
      have heq : normalizedMeanCellPPBlock μ B σ hN ν hν 1 0 =
          normalizedMeanCellPPBlock μ B σ hN ν hν 0 1 :=
        congrFun (congrFun hs (Sum.inl 0)) (Sum.inl 1)
      rw [hp01] at heq
      exact heq
    have hp00eq11 : normalizedMeanCellPPBlock μ B σ hN ν hν 0 0 =
        normalizedMeanCellPPBlock μ B σ hN ν hν 1 1 := by
      have h := congrFun (congrFun hpt (0 : Fin 2)) (0 : Fin 2)
      have h' : normalizedMeanCellPPBlock μ B σ hN ν hν 1 1 =
          normalizedMeanCellPPBlock μ B σ hN ν hν 0 0 := by
        simpa [potentialDatumImage, normalizedMeanCellPPBlock,
          normalizedMeanCellMatrix, nativeMeanCellBasis,
          CelisoTranspose.SquareOrbit.transpose_e0] using h
      exact h'.symm
    have hq01 : normalizedMeanCellQQBlock μ B σ hN ν hν 0 1 = 0 := by
      have h := congrFun (congrFun hqr (0 : Fin 2)) (1 : Fin 2)
      have h' : -normalizedMeanCellQQBlock μ B σ hN ν hν 0 1 =
          normalizedMeanCellQQBlock μ B σ hN ν hν 0 1 := by
        simpa [fluxDatumImage, normalizedMeanCellQQBlock,
          normalizedMeanCellMatrix, nativeMeanCellBasis,
          CelisoTranspose.SquareOrbit.reflect_e0,
          CelisoTranspose.SquareOrbit.reflect_e1,
          pair_zero_neg, centreResponse_neg_left] using h
      linarith
    have hq10 : normalizedMeanCellQQBlock μ B σ hN ν hν 1 0 = 0 := by
      have hs := normalizedMeanCellMatrix_isSymm μ B σ hN ν hν
      have heq : normalizedMeanCellQQBlock μ B σ hN ν hν 1 0 =
          normalizedMeanCellQQBlock μ B σ hN ν hν 0 1 :=
        congrFun (congrFun hs (Sum.inr 0)) (Sum.inr 1)
      rw [hq01] at heq
      exact heq
    have hq00eq11 : normalizedMeanCellQQBlock μ B σ hN ν hν 0 0 =
        normalizedMeanCellQQBlock μ B σ hN ν hν 1 1 := by
      have h := congrFun (congrFun hqt (0 : Fin 2)) (0 : Fin 2)
      have h' : normalizedMeanCellQQBlock μ B σ hN ν hν 1 1 =
          normalizedMeanCellQQBlock μ B σ hN ν hν 0 0 := by
        simpa [fluxDatumImage, normalizedMeanCellQQBlock,
          normalizedMeanCellMatrix, nativeMeanCellBasis,
          CelisoTranspose.SquareOrbit.transpose_e0] using h
      exact h'.symm
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hp01, hp10, hp00eq11]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hq01, hq10, hq00eq11]

end
end SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
