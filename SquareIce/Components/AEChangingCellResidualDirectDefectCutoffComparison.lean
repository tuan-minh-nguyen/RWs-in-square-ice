/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualDirectDefect

set_option maxHeartbeats 800000

/-!
# Direct residual comparison between two actual cutoffs

Two seed-saturated actual bands on one stationary model have a finite-range
square residual difference. Its second moment is controlled by the sum of the
two direct fair-phase residual defects, with the exact Young constant two on
each summand. In particular, adjacent dyadic bands use the same supplied
all-odd finiteness field, probability law, phase law, cell and datum.

This is only a finite cutoff comparison. It does not identify the mixed cell
response, prove that the difference is small uniformly in the cutoff, or prove
`celiso`/`celshort`.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoDuality.AEFourfoldChangingCell
open SquareIce.CelisoReversal.AEPhaseResponse
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoReflection.GridTranspose

noncomputable section

local instance cutoffComparisonOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- One component summand cannot belong to two adjacent dyadic bands. The
same marked seed and the same environment are used on both sides. -/
theorem not_isActiveAt_dyadicBand_and_succ {D : StationaryModel}
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (i : OddFaceIndex) (x : Lattice) (ω : Environment) (n : ℕ) :
    ¬ ((AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω ∧
      (AEActualBandData.dyadicBand D hfinite (n + 1)).IsActiveAt i x ω) := by
  rintro ⟨hn, hn1⟩
  have heq := AEActualBandData.isActiveAt_dyadicBand_unique
    D hfinite i x ω hn hn1
  omega

private lemma integrable_augmentedResidualZValue_sub_sq_aux
    {D : StationaryModel} (B C : AEActualBandData D OddFaceIndex)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    Integrable (fun a =>
      (augmentedResidualZValue B U ν hν P i a x -
        augmentedResidualZValue C U ν hν P i a x) ^ 2)
      ((law D).prod (offsetLaw U)) := by
  let F := (augmentedResidualZFiniteMap B U ν hν P i x).pair
    (augmentedResidualZFiniteMap C U ν hν P i x)
  have hi := F.integrable_comp (μ := (law D).prod (offsetLaw U))
    (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2)
  simpa only [F, FiniteRangeMap.pair_toFun,
    augmentedResidualZFiniteMap_toFun] using hi

/-- **Direct finite comparison of two actual residual maps.** The left side
is the ordinary joint environment/offset second moment of `Z_B-Z_C`. The
right side is twice the direct fair-phase defect of `B` plus twice that of
`C`; the datum pairing is retained separately in each defect. -/
theorem nu_mul_integral_augmentedResidualZ_sub_sq_le_add_phaseCentreResponse
    {D : StationaryModel} (B C : AEActualBandData D OddFaceIndex)
    (hB : B.IsSeedSaturated) (hC : C.IsSeedSaturated)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (i : Axis) (x : Lattice) :
    ν * (∫ a, (augmentedResidualZValue B (squareRect N hN) ν hν P i a x -
        augmentedResidualZValue C (squareRect N hN) ν hν P i a x) ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) ≤
      2 * ((∫ σ, centreResponse D.π (phaseObservable B σ) hN ν hν P P
        ∂phaseLaw) - 2 * inner ℝ (WithLp.fst P) (WithLp.snd P)) +
      2 * ((∫ σ, centreResponse D.π (phaseObservable C σ) hN ν hν P P
        ∂phaseLaw) - 2 * inner ℝ (WithLp.fst P) (WithLp.snd P)) := by
  let U := squareRect N hN
  let μ := (law D).prod (offsetLaw U)
  let zB : Ω × GridOffset U → ℝ := fun a =>
    augmentedResidualZValue B U ν hν P i a x
  let zC : Ω × GridOffset U → ℝ := fun a =>
    augmentedResidualZValue C U ν hν P i a x
  have hiB : Integrable (fun a => zB a ^ 2) μ :=
    integrable_augmentedResidualZValue_sq B U ν hν P i x
  have hiC : Integrable (fun a => zC a ^ 2) μ :=
    integrable_augmentedResidualZValue_sq C U ν hν P i x
  have hiSub : Integrable (fun a => (zB a - zC a) ^ 2) μ :=
    integrable_augmentedResidualZValue_sub_sq_aux B C U ν hν P i x
  have hbase : (∫ a, (zB a - zC a) ^ 2 ∂μ) ≤
      2 * (∫ a, zB a ^ 2 ∂μ) + 2 * (∫ a, zC a ^ 2 ∂μ) := by
    calc
      (∫ a, (zB a - zC a) ^ 2 ∂μ) ≤
          ∫ a, (2 * zB a ^ 2 + 2 * zC a ^ 2) ∂μ := by
        apply integral_mono hiSub ((hiB.const_mul 2).add (hiC.const_mul 2))
        intro a
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (zB a + zC a)]
      _ = 2 * (∫ a, zB a ^ 2 ∂μ) + 2 * (∫ a, zC a ^ 2 ∂μ) := by
        rw [integral_add (hiB.const_mul 2) (hiC.const_mul 2),
          integral_const_mul, integral_const_mul]
  have hdirectB := augmentedResidualZ_sq_le_phaseCentreResponse
    B hB hN ν hν P i x
  have hdirectC := augmentedResidualZ_sq_le_phaseCentreResponse
    C hC hN ν hν P i x
  change ν * (∫ a, (zB a - zC a) ^ 2 ∂μ) ≤ _
  calc
    ν * (∫ a, (zB a - zC a) ^ 2 ∂μ) ≤
        ν * (2 * (∫ a, zB a ^ 2 ∂μ) + 2 * (∫ a, zC a ^ 2 ∂μ)) :=
      mul_le_mul_of_nonneg_left hbase hν.le
    _ = 2 * (ν * (∫ a, zB a ^ 2 ∂μ)) +
        2 * (ν * (∫ a, zC a ^ 2 ∂μ)) := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left hdirectB (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hdirectC (by norm_num : (0 : ℝ) ≤ 2))

/-- Adjacent-dyadic specialization of the direct comparison. Both bands are
built from the very same `hfinite` witness on the same `StationaryModel`. -/
theorem dyadicBand_nu_mul_integral_adjacentResidualZ_sub_sq_le
    {D : StationaryModel}
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (i : Axis) (x : Lattice) (n : ℕ) :
    let B := AEActualBandData.dyadicBand D hfinite n
    let C := AEActualBandData.dyadicBand D hfinite (n + 1)
    ν * (∫ a, (augmentedResidualZValue B (squareRect N hN) ν hν P i a x -
        augmentedResidualZValue C (squareRect N hN) ν hν P i a x) ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) ≤
      2 * ((∫ σ, centreResponse D.π (phaseObservable B σ) hN ν hν P P
        ∂phaseLaw) - 2 * inner ℝ (WithLp.fst P) (WithLp.snd P)) +
      2 * ((∫ σ, centreResponse D.π (phaseObservable C σ) hN ν hν P P
        ∂phaseLaw) - 2 * inner ℝ (WithLp.fst P) (WithLp.snd P)) := by
  dsimp only
  exact nu_mul_integral_augmentedResidualZ_sub_sq_le_add_phaseCentreResponse
    _ _ (AEActualBandData.saturated_isSeedSaturated D (dyadicScale n) hfinite)
    (AEActualBandData.saturated_isSeedSaturated D (dyadicScale (n + 1)) hfinite)
    hN ν hν P i x

end
end SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
