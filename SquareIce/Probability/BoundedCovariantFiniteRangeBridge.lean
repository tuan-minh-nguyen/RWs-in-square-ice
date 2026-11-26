/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ActualCutoffPositiveMassCellStatistics

/-!
# Finite-range and bounded-covariant cell-moment interfaces

A finite-range field with an explicit uniform source bound has an exact
bounded-covariant companion. The two cell restrictions and the two scalar
fourth cell moments are definitionally equal. This is the only identification
made here: the finite-range full-field jump envelope is not constructed from an
arbitrary bounded-covariant field.

For every bounded-covariant family, the positive-mass estimate is then consumed
by the actual paper-scale denominator and by the existing radius/growth sextic
majorant. The conclusion concerns the two scalar cell-moment ratio series. It
is not a changing-process fourth-jump theorem, for which the finite-range
full-field interface remains a separate hypothesis.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

set_option maxHeartbeats 800000

namespace SquareIce.ComponentBandBridge.ComponentNormalized

open SquareIce Components ComponentTranslation InfiniteVolume
open InfiniteVolume.PhaseAugmented InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection.GridTranspose
open FullPlaneWalk

noncomputable section

/-- A uniform source bound is the extra information needed to view a
finite-range field as bounded covariant data. Finite range of whole functions
alone does not supply a uniform bound over all lattice faces. -/
def boundedCovariantOfFiniteRange (G : FiniteRangeFaceField) (C : ℝ)
    (hC : ∀ (ω : Environment) (x : Lattice), ‖G.data.toFun ω x‖ ≤ C) :
    BoundedCovariantFaceField where
  toFun := G.data.toFun
  measurable_toFun x := (measurable_pi_apply x).comp G.data.measurable_toFun
  bound := C
  norm_le := hC
  covariant := G.covariant

@[simp] theorem boundedCovariantOfFiniteRange_apply
    (G : FiniteRangeFaceField) (C : ℝ)
    (hC : ∀ (ω : Environment) (x : Lattice), ‖G.data.toFun ω x‖ ≤ C)
    (ω : Environment) (x : Lattice) :
    (boundedCovariantOfFiniteRange G C hC).toFun ω x = G.data.toFun ω x := rfl

/-- The old and new cell restrictions agree exactly on the companion field. -/
theorem boundedCovariantCellFaceData_ofFiniteRange
    (G : FiniteRangeFaceField) (C : ℝ)
    (hC : ∀ (ω : Environment) (x : Lattice), ‖G.data.toFun ω x‖ ≤ C)
    (U : Rect) (a : Environment × GridOffset U) (x : Lattice) :
    boundedCovariantCellFaceData (boundedCovariantOfFiniteRange G C hC) U a x =
      fieldCellFaceData G U a x := rfl

/-- Exact scalar fourth-moment bridge; no comparison constant or almost
everywhere qualification is needed. -/
theorem boundedCovariantCoordinateFourthCellMoment_ofFiniteRange
    (D : StationaryModel) (G : FiniteRangeFaceField) (C : ℝ)
    (hC : ∀ (ω : Environment) (x : Lattice), ‖G.data.toFun ω x‖ ≤ C)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (i : Axis)
    (q : EuclideanSpace ℝ (Fin 2)) :
    boundedCovariantCoordinateFourthCellMoment D
      (boundedCovariantOfFiniteRange G C hC) U ν hν i q =
        FullPlaneWalk.coordinateFourthCellMoment D G U ν hν i q := by
  rfl

/-- The new positive-mass theorem therefore discharges the old scalar cell
consumer on precisely the finite-range/source-bounded interface. -/
theorem coordinateFourthCellMoment_le_fifty_via_boundedCovariant
    (D : StationaryModel) (G : FiniteRangeFaceField) (C : ℝ)
    (hC : ∀ (ω : Environment) (x : Lattice), ‖G.data.toFun ω x‖ ≤ C)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (i : Axis) (s : ℝ)
    (hs : max 1 ν⁻¹ ≤ s) (hsC : 2 * C ≤ s) :
    FullPlaneWalk.coordinateFourthCellMoment D G U ν hν i
      (s • EuclideanSpace.single i (1 : ℝ)) ≤ 50 * Rect.area U * s ^ 8 := by
  rw [← boundedCovariantCoordinateFourthCellMoment_ofFiniteRange D G C hC]
  exact boundedCovariantCoordinateFourthCellMoment_le_fifty_of_inv_le
    D (boundedCovariantOfFiniteRange G C hC) U ν hν i s hs hsC

end

end SquareIce.ComponentBandBridge.ComponentNormalized

namespace SquareIce.ComponentBandBridge.ComponentNormalized

open SquareIce Components ComponentTranslation InfiniteVolume
open InfiniteVolume.PhaseAugmented InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection.GridTranspose
open FullPlaneWalk

noncomputable section

/-- One bounded-covariant scalar cell ratio is controlled by the native
sextic scale term, with no finite-range or process premise. -/
theorem boundedCovariantCoordinateCellMoment_ratio_le_paperScale
    (D : StationaryModel) (G : ℕ → BoundedCovariantFaceField)
    (U : ℕ → Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (i : Axis)
    (q : ℕ → EuclideanSpace ℝ (Fin 2)) (r sCell s : ℕ → ℝ)
    {K Cscale : ℝ} (hK : 0 ≤ K) (hs : ∀ n, 0 < s n)
    (hsharp : ∀ n, boundedCovariantCoordinateFourthCellMoment D (G n) (U n)
      (ν n) (hν n) i (q n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2) (n : ℕ) :
    boundedCovariantCoordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
        i (q n) / dyadicCellDenominator s n ≤
      (K * Cscale) * (r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) := by
  have hT : 0 < (2 : ℝ) ^ n := by positivity
  have hs2 : 0 < s n ^ 2 := pow_pos (hs n) 2
  have hden : 0 < dyadicCellDenominator s n := by
    unfold dyadicCellDenominator
    positivity
  have hbase : 0 ≤ r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n := by positivity
  have hdiv : sCell n ^ 2 / s n ^ 2 ≤ Cscale := (div_le_iff₀ hs2).2 (hcompare n)
  calc
    boundedCovariantCoordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
        i (q n) / dyadicCellDenominator s n ≤
        (K * r n ^ 2 * sCell n ^ 8) / dyadicCellDenominator s n :=
      div_le_div_of_nonneg_right (hsharp n) hden.le
    _ = (K * (r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n)) *
        (sCell n ^ 2 / s n ^ 2) := by
      unfold dyadicCellDenominator
      field_simp [ne_of_gt hT, ne_of_gt (hs n)]
    _ ≤ (K * (r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n)) * Cscale :=
      mul_le_mul_of_nonneg_left hdiv (mul_nonneg hK hbase)
    _ = (K * Cscale) * (r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) := by ring

/-- The two bounded-covariant cell-moment ratios are jointly summable from
sharp cell estimates, the physical-scale comparison and the sextic series. -/
theorem summable_and_tsum_boundedCovariantCellMomentRatios_le
    (D : StationaryModel) (G : ℕ → BoundedCovariantFaceField)
    (U : ℕ → Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2)) (r sCell s : ℕ → ℝ)
    {K Cscale : ℝ} (hK : 0 ≤ K) (hs : ∀ n, 0 < s n)
    (hsharpP : ∀ n, boundedCovariantCoordinateFourthCellMoment D (G n) (U n)
      (ν n) (hν n) 0 (qP n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hsharpQ : ∀ n, boundedCovariantCoordinateFourthCellMoment D (G n) (U n)
      (ν n) (hν n) 1 (qQ n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hscale : Summable fun n => r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) :
    let A := fun n => boundedCovariantCoordinateFourthCellMoment D (G n) (U n)
      (ν n) (hν n) 0 (qP n) / dyadicCellDenominator s n
    let B := fun n => boundedCovariantCoordinateFourthCellMoment D (G n) (U n)
      (ν n) (hν n) 1 (qQ n) / dyadicCellDenominator s n
    Summable A ∧ Summable B ∧ (∑' n, A n) + (∑' n, B n) ≤
      2 * (K * Cscale) * (∑' n, r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) := by
  let A := fun n => boundedCovariantCoordinateFourthCellMoment D (G n) (U n)
    (ν n) (hν n) 0 (qP n) / dyadicCellDenominator s n
  let B := fun n => boundedCovariantCoordinateFourthCellMoment D (G n) (U n)
    (ν n) (hν n) 1 (qQ n) / dyadicCellDenominator s n
  let b := fun n => r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n
  have hPpoint : ∀ n, A n ≤ (K * Cscale) * b n := fun n =>
    boundedCovariantCoordinateCellMoment_ratio_le_paperScale
      D G U ν hν 0 qP r sCell s hK hs hsharpP hcompare n
  have hQpoint : ∀ n, B n ≤ (K * Cscale) * b n := fun n =>
    boundedCovariantCoordinateCellMoment_ratio_le_paperScale
      D G U ν hν 1 qQ r sCell s hK hs hsharpQ hcompare n
  have hmajor : Summable (fun n => (K * Cscale) * b n) := hscale.mul_left (K * Cscale)
  have hP0 : ∀ n, 0 ≤ A n := fun n => div_nonneg
    (boundedCovariantCoordinateFourthCellMoment_nonneg _ _ _ _ _ _ _)
    (by dsimp [dyadicCellDenominator]; positivity)
  have hQ0 : ∀ n, 0 ≤ B n := fun n => div_nonneg
    (boundedCovariantCoordinateFourthCellMoment_nonneg _ _ _ _ _ _ _)
    (by dsimp [dyadicCellDenominator]; positivity)
  have hP : Summable A := hmajor.of_nonneg_of_le hP0 hPpoint
  have hQ : Summable B := hmajor.of_nonneg_of_le hQ0 hQpoint
  have hPA : (∑' n, A n) ≤ (K * Cscale) * ∑' n, b n := by
    calc
      _ ≤ ∑' n, (K * Cscale) * b n := hP.tsum_le_tsum hPpoint hmajor
      _ = _ := tsum_mul_left
  have hQB : (∑' n, B n) ≤ (K * Cscale) * ∑' n, b n := by
    calc
      _ ≤ ∑' n, (K * Cscale) * b n := hQ.tsum_le_tsum hQpoint hmajor
      _ = _ := tsum_mul_left
  refine ⟨hP, hQ, ?_⟩
  change (∑' n, A n) + (∑' n, B n) ≤ _
  calc
    _ ≤ (K * Cscale) * (∑' n, b n) + (K * Cscale) * (∑' n, b n) :=
      add_le_add hPA hQB
    _ = 2 * (K * Cscale) * (∑' n, b n) := by ring

/-- Positive-mass bounded-covariant statistics consumed by the complete
radius/growth sextic mechanism. The inverse-mass/source amplitude conditions
are retained at every index. -/
theorem summable_and_tsum_boundedCovariantSquareCellMomentRatios_le_pi_sq
    (D : StationaryModel) (G : ℕ → BoundedCovariantFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (sCell s : ℕ → ℝ)
    (hsMass : ∀ n, max 1 (ν n)⁻¹ ≤ sCell n)
    (hsC : ∀ n, 2 * (G n).bound ≤ sCell n)
    {Cscale Cradius radiusC : ℝ} (k : ℕ) (hk : 2 ≤ k)
    (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hs : ∀ n, 0 < s n)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (k + 3)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) :
    let qP : ℕ → EuclideanSpace ℝ (Fin 2) := fun n =>
      sCell n • EuclideanSpace.single 0 (1 : ℝ)
    let qQ : ℕ → EuclideanSpace ℝ (Fin 2) := fun n =>
      sCell n • EuclideanSpace.single 1 (1 : ℝ)
    let A := fun n => boundedCovariantCoordinateFourthCellMoment D (G n)
      (squareRect (N n) (hN n)) (ν n) (hν n) 0 (qP n) / dyadicCellDenominator s n
    let B := fun n => boundedCovariantCoordinateFourthCellMoment D (G n)
      (squareRect (N n) (hN n)) (ν n) (hν n) 1 (qQ n) / dyadicCellDenominator s n
    Summable A ∧ Summable B ∧ (∑' n, A n) + (∑' n, B n) ≤
      100 * Cscale * ((Cradius / radiusC ^ k) * (Real.pi ^ 2 / 6)) := by
  let qP : ℕ → EuclideanSpace ℝ (Fin 2) := fun n =>
    sCell n • EuclideanSpace.single 0 (1 : ℝ)
  let qQ : ℕ → EuclideanSpace ℝ (Fin 2) := fun n =>
    sCell n • EuclideanSpace.single 1 (1 : ℝ)
  let A := fun n => boundedCovariantCoordinateFourthCellMoment D (G n)
    (squareRect (N n) (hN n)) (ν n) (hν n) 0 (qP n) / dyadicCellDenominator s n
  let B := fun n => boundedCovariantCoordinateFourthCellMoment D (G n)
    (squareRect (N n) (hN n)) (ν n) (hν n) 1 (qQ n) / dyadicCellDenominator s n
  let b := fun n => (N n : ℝ) ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n
  have hsCell : ∀ n, 0 < sCell n := fun n =>
    zero_lt_one.trans_le ((le_max_left 1 (ν n)⁻¹).trans (hsMass n))
  have hsharpP : ∀ n, boundedCovariantCoordinateFourthCellMoment D (G n)
      (squareRect (N n) (hN n)) (ν n) (hν n) 0 (qP n) ≤
        50 * (N n : ℝ) ^ 2 * sCell n ^ 8 := by
    intro n
    dsimp [qP]
    rw [← FullPlaneWalk.area_squareRect (N n) (hN n)]
    exact boundedCovariantCoordinateFourthCellMoment_le_fifty_of_inv_le
      D (G n) (squareRect (N n) (hN n)) (ν n) (hν n) 0 (sCell n)
      (hsMass n) (hsC n)
  have hsharpQ : ∀ n, boundedCovariantCoordinateFourthCellMoment D (G n)
      (squareRect (N n) (hN n)) (ν n) (hν n) 1 (qQ n) ≤
        50 * (N n : ℝ) ^ 2 * sCell n ^ 8 := by
    intro n
    dsimp [qQ]
    rw [← FullPlaneWalk.area_squareRect (N n) (hN n)]
    exact boundedCovariantCoordinateFourthCellMoment_le_fifty_of_inv_le
      D (G n) (squareRect (N n) (hN n)) (ν n) (hν n) 1 (sCell n)
      (hsMass n) (hsC n)
  have hscale0 := summable_and_tsum_paperQjumpSexticScaleTerm_tail_le
    (fun n => (N n : ℝ)) sCell Cradius radiusC k hk hCradius hradiusC
    hsCell hradius hqsize 0
  have hscale : Summable b := by
    simpa only [b, Nat.add_zero] using hscale0.1
  have hbudget : (∑' n, b n) ≤ (Cradius / radiusC ^ k) * (Real.pi ^ 2 / 6) := by
    simpa only [b, Nat.add_zero, paperQjumpQuarticTailBudget, Finset.range_zero,
      Finset.sum_empty, sub_zero] using hscale0.2
  obtain ⟨hP, hQ, htotal⟩ := summable_and_tsum_boundedCovariantCellMomentRatios_le
    D G (fun n => squareRect (N n) (hN n)) ν hν qP qQ
    (fun n => (N n : ℝ)) sCell s (K := 50) (Cscale := Cscale)
    (by norm_num) hs hsharpP hsharpQ hcompare hscale
  have hCscale : 0 ≤ Cscale := by
    have hc := hcompare 0
    have hs0 : 0 < s 0 ^ 2 := pow_pos (hs 0) 2
    nlinarith [sq_nonneg (sCell 0)]
  refine ⟨hP, hQ, ?_⟩
  change (∑' n, A n) + (∑' n, B n) ≤ _
  calc
    _ ≤ 2 * (50 * Cscale) * (∑' n, b n) := htotal
    _ ≤ (100 * Cscale) * ((Cradius / radiusC ^ k) * (Real.pi ^ 2 / 6)) := by
      have hm := mul_le_mul_of_nonneg_left hbudget
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) hCscale)
      nlinarith

end

end SquareIce.ComponentBandBridge.ComponentNormalized

namespace SquareIce.ComponentBandBridge.ComponentNormalized

open SquareIce Components ComponentTranslation InfiniteVolume
open InfiniteVolume.PhaseAugmented InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection.GridTranspose
open FullPlaneWalk

noncomputable section

/-- The complete sextic scalar-ratio estimate specialized to the literal
normalized dyadic cutoff family. Component finiteness remains an explicit
premise of the field construction. -/
theorem summable_and_tsum_dyadicNormalizedSquareCellMomentRatios_le_pi_sq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (sCell s : ℕ → ℝ)
    (hsMass : ∀ n, max 1 (ν n)⁻¹ ≤ sCell n)
    (hsC : ∀ n, 2 * (dyadicNormalizedFaceField D hfinite n).bound ≤ sCell n)
    {Cscale Cradius radiusC : ℝ} (k : ℕ) (hk : 2 ≤ k)
    (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hs : ∀ n, 0 < s n)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (k + 3)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) :
    let qP : ℕ → EuclideanSpace ℝ (Fin 2) := fun n =>
      sCell n • EuclideanSpace.single 0 (1 : ℝ)
    let qQ : ℕ → EuclideanSpace ℝ (Fin 2) := fun n =>
      sCell n • EuclideanSpace.single 1 (1 : ℝ)
    let A := fun n => boundedCovariantCoordinateFourthCellMoment D
      (dyadicNormalizedFaceField D hfinite n) (squareRect (N n) (hN n))
      (ν n) (hν n) 0 (qP n) / dyadicCellDenominator s n
    let B := fun n => boundedCovariantCoordinateFourthCellMoment D
      (dyadicNormalizedFaceField D hfinite n) (squareRect (N n) (hN n))
      (ν n) (hν n) 1 (qQ n) / dyadicCellDenominator s n
    Summable A ∧ Summable B ∧ (∑' n, A n) + (∑' n, B n) ≤
      100 * Cscale * ((Cradius / radiusC ^ k) * (Real.pi ^ 2 / 6)) := by
  exact summable_and_tsum_boundedCovariantSquareCellMomentRatios_le_pi_sq
    D (fun n => dyadicNormalizedFaceField D hfinite n) N hN ν hν sCell s
    hsMass hsC k hk hCradius hradiusC hs hcompare hradius hqsize

end

end SquareIce.ComponentBandBridge.ComponentNormalized
