/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3CelnewResidualMoments
import SquareIce.Analysis.O3CelnewCentreGoodEventClient

/-!
# Native finite range and height moments for the nested changed cells

The regularized centres are finite-range observables on the actual fair-phase
carrier. Together with the old/new cumulative fields on the same sample this
proves integrability of every scalar statistic of the literal nested changed
cell. The proved centre geometry also transports every even moment of the
anchored regularized maximum to every nested cutoff height.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct ENNReal
open Finset MeasureTheory ProbabilityTheory
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation
open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell.Grid

namespace SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments

open SquareIce.Components SquareIce.InfiniteVolume SquareIce.Environment
open SquareIce.TorusLimit
open CompatibleO1 CompatibleO1.CoherentE3 CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CumulativeFixedPhaseCeliso
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.O3ActualFineCellContraction
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum
open SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum.Client
open SquareIce.ComponentBandBridge.O3CelnewCentreGeometry
open SquareIce.ComponentBandBridge.O3CelnewCentreGeometry.Client
open SquareIce.ComponentBandBridge.O3CelnewResidualMoments
open SquareIce.ComponentBandBridge.O3CelnewCentreGoodEventClient
open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData
open SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.Client
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Joint measurability of a regularized value on the fair-phase carrier. -/
lemma measurable_phaseRegularizedValueAt_augmented
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (x : Lattice) :
    Measurable (fun a : Ω => phaseRegularizedValueAt D hfinite I s η a.2 x a.1) := by
  unfold phaseRegularizedValueAt
  apply Finset.measurable_sum
  intro j _hj
  apply Finset.measurable_sum
  intro z _hz
  apply measurable_const.mul
  apply measurable_from_prod_countable_left
  intro σ
  exact ComponentNormalized.measurable_normalizedPhaseValue
    (AEActualBandData.dyadicBand D hfinite j) σ (x - z)

/-- The two fixed-phase sections give finite range on the fair-phase carrier. -/
lemma finite_range_phaseRegularizedValueAt_augmented
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (x : Lattice) :
    (Set.range (fun a : Ω =>
      phaseRegularizedValueAt D hfinite I s η a.2 x a.1)).Finite := by
  unfold phaseRegularizedValueAt
  apply CumulativeFixedPhaseCeliso.finite_range_finset_sum
  intro j _hj
  apply CumulativeFixedPhaseCeliso.finite_range_finset_sum
  intro z _hz
  have hnorm : (Set.range (fun a : Ω =>
      ComponentNormalized.normalizedPhaseValue
        (AEActualBandData.dyadicBand D hfinite j) a.2 (x - z) a.1)).Finite := by
    let t : Phase → Set ℝ := fun σ => Set.range (fun ω =>
      ComponentNormalized.normalizedPhaseValue
        (AEActualBandData.dyadicBand D hfinite j) σ (x - z) ω)
    apply (Set.Finite.biUnion (s := Set.univ) Set.finite_univ (t := t)
      (fun σ _ => CumulativeFixedPhaseCeliso.finite_range_normalizedPhaseValue
        (AEActualBandData.dyadicBand D hfinite j) σ (x - z))).subset
    rintro _ ⟨a, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_univ, exists_const]
    exact ⟨a.2, a.1, rfl⟩
  apply (hnorm.image (fun y => η j z * y)).subset
  rintro _ ⟨a, rfl⟩
  exact ⟨_, ⟨a, rfl⟩, rfl⟩

/-- One actual regularized centre as a finite-range observable. -/
noncomputable def phaseRegularizedValueMap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (x : Lattice) : FiniteRangeMap Ω ℝ where
  toFun a := phaseRegularizedValueAt D hfinite I s η a.2 x a.1
  measurable_toFun := measurable_phaseRegularizedValueAt_augmented D hfinite I s η x
  finite_range := finite_range_phaseRegularizedValueAt_augmented D hfinite I s η x

/-- All actual nested regularized centres, bundled into one finite-range map. -/
noncomputable def actualNestedAnchoredCentreMap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (N M a r : ℕ) (hN : 0 < N) (hM : 0 < M) (ha : 0 < a) (hr : 0 < r)
    (qj : (Fin N × Fin N) × (Fin M × Fin M)) :
    FiniteRangeMap Ω ((Fin a × Fin a) → ℝ) where
  toFun aω z := phaseRegularizedValueAt D hfinite I s η aω.2
    (nestedTileBasePoint N M a r hN hM ha hr qj z) aω.1
  measurable_toFun := by
    apply measurable_pi_lambda
    intro z
    exact measurable_phaseRegularizedValueAt_augmented D hfinite I s η _
  finite_range := by
    let t : (Fin a × Fin a) → Set ℝ := fun z => Set.range (fun aω : Ω =>
      phaseRegularizedValueAt D hfinite I s η aω.2
        (nestedTileBasePoint N M a r hN hM ha hr qj z) aω.1)
    apply (Set.Finite.pi (t := t) (fun z =>
      finite_range_phaseRegularizedValueAt_augmented D hfinite I s η
        (nestedTileBasePoint N M a r hN hM ha hr qj z))).subset
    rintro _ ⟨aω, rfl⟩
    intro z _hz
    exact ⟨aω, rfl⟩

/-- The literal old and new outer fields on one common fair-phase sample. -/
noncomputable def actualNestedOldNewMap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r) :
    FiniteRangeMap Ω
      ((Rect.Face (largeSquare N (M * (a * r)) hN
        (Nat.mul_pos hM (Nat.mul_pos ha hr))) → ℝ) ×
       (Rect.Face (largeSquare N (M * (a * r)) hN
        (Nat.mul_pos hM (Nat.mul_pos ha hr))) → ℝ)) :=
  (augmentedCellDataFixedMapOfFiniteRange
    (cumulativeAugmentedFaceField D hfinite oldCut)
    (cumulativeNormalized_finiteRange D hfinite oldCut)
    (largeSquare N (M * (a * r)) hN (Nat.mul_pos hM (Nat.mul_pos ha hr))) 0 0).pair
  (augmentedCellDataFixedMapOfFiniteRange
    (cumulativeAugmentedFaceField D hfinite newCut)
    (cumulativeNormalized_finiteRange D hfinite newCut)
    (largeSquare N (M * (a * r)) hN (Nat.mul_pos hM (Nat.mul_pos ha hr))) 0 0)

/-- Every scalar statistic of the actual regularized-centre nested cell is
integrable. The old/new fields and all centres are evaluated on one sample. -/
theorem integrable_actualNestedAnchoredChangedCell_comp
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r)
    (qj : (Fin N × Fin N) × (Fin M × Fin M))
    (Φ : ChangedCellTileData a r ha hr → ℝ) :
    Integrable (fun aω => Φ (actualNestedAnchoredChangedCellFamily
      D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω)) (law D) := by
  let A := actualNestedOldNewMap D hfinite oldCut newCut N M a r hN hM ha hr
  let C := actualNestedAnchoredCentreMap D hfinite I s η N M a r hN hM ha hr qj
  let build : ((Rect.Face (largeSquare N (M * (a * r)) hN
        (Nat.mul_pos hM (Nat.mul_pos ha hr))) → ℝ) ×
      (Rect.Face (largeSquare N (M * (a * r)) hN
        (Nat.mul_pos hM (Nat.mul_pos ha hr))) → ℝ)) ×
      ((Fin a × Fin a) → ℝ) → ChangedCellTileData a r ha hr := fun v =>
    { oldField := restrictTileFace M (a * r) hM (Nat.mul_pos ha hr) qj.2
        (restrictTileFace N (M * (a * r)) hN (Nat.mul_pos hM (Nat.mul_pos ha hr)) qj.1 v.1.1)
      newField := restrictTileFace M (a * r) hM (Nat.mul_pos ha hr) qj.2
        (restrictTileFace N (M * (a * r)) hN (Nat.mul_pos hM (Nat.mul_pos ha hr)) qj.1 v.1.2)
      shearCentre := v.2 }
  have h := (A.pair C).integrable_comp (μ := law D) (fun v => Φ (build v))
  have heq : (fun aω => Φ (actualNestedAnchoredChangedCellFamily
      D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω)) =
      (fun aω => Φ (build ((A.pair C).toFun aω))) := by
    funext aω
    apply congrArg Φ
    simp only [build, A, C, actualNestedAnchoredChangedCellFamily,
      actualNestedChangedCellFamily, actualNestedChangedCellTileData,
      actualNestedOldNewMap, actualNestedAnchoredCentreMap,
      FiniteRangeMap.pair_toFun, phaseRegularizedCentres,
      actualCumulativeFineCell, anchoredAugmentedCellFaceData,
      augmentedCellDataFixedMapOfFiniteRange, Prod.mk.eta]
  rw [heq]
  exact h

/-- Pointwise domination of every nested cutoff-height power by the actual
anchored regularized maximum. -/
lemma actualNestedAnchored_cutoffHeight_pow_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r) (k : ℕ)
    (aω : Ω) (qj : (Fin N × Fin N) × (Fin M × Fin M)) :
    (actualNestedAnchoredChangedCellFamily D hfinite I s η oldCut newCut N M a r
      hN hM ha hr qj aω).cutoffHeight ^ k ≤
    anchoredPhaseRegularizedHeight D hfinite I s η N M a r hN hM ha hr aω ^ k := by
  apply pow_le_pow_left₀
    (actualNestedAnchoredChangedCellFamily D hfinite I s η oldCut newCut N M a r
      hN hM ha hr qj aω).cutoffHeight_nonneg
  exact actualNested_anchoredBase_cutoffHeight_le D hfinite I s η
    oldCut newCut N M a r hN hM ha hr aω qj

/-- Every even cutoff-height moment has the native fair-phase maximum bound,
with exactly the same two-phase factor and the exact anchored-square card. -/
theorem exists_actualNestedAnchored_cutoffHeight_pow_two_mul_bound
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ (I : Finset ℕ), I.Nonempty →
      ∀ (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      ∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
      (∫ aω, (actualNestedAnchoredChangedCellFamily D hfinite I s η
        oldCut newCut N M a r hN hM ha hr qj aω).cutoffHeight ^ (2 * k) ∂law D) ≤
        2 * A * (B * (I.card : ℝ)) ^ k *
          ((k : ℝ) + 1 + Real.logb 2
            (2 + ((anchoredLatticeSquare (N * (M * (a * r)))).card : ℝ))) ^ (2 * k) := by
  obtain ⟨A, B, hA, hB, hmom⟩ :=
    exists_phaseRegularizedHeight_pow_two_mul_bound D S E hcross hfinite
  refine ⟨A, B, hA, hB, ?_⟩
  intro k hk I hI s η hIj hη hsum qj
  let V := anchoredLatticeSquare (N * (M * (a * r)))
  let hV : V.Nonempty := anchoredLatticeSquare_nonempty
    (Nat.mul_pos hN (Nat.mul_pos hM (Nat.mul_pos ha hr)))
  calc
    (∫ aω, (actualNestedAnchoredChangedCellFamily D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj aω).cutoffHeight ^ (2 * k) ∂law D) ≤
      ∫ aω, anchoredPhaseRegularizedHeight D hfinite I s η N M a r
        hN hM ha hr aω ^ (2 * k) ∂law D := by
      apply integral_mono
      · exact integrable_actualNestedAnchoredChangedCell_comp D hfinite I s η
          oldCut newCut N M a r hN hM ha hr qj (fun Z => Z.cutoffHeight ^ (2 * k))
      · exact (integrable_phaseRegularizedHeight_pow D hfinite I s η V hV
          (2 * k)).comp_fst phaseLaw
      · intro aω
        exact actualNestedAnchored_cutoffHeight_pow_le D hfinite I s η
          oldCut newCut N M a r hN hM ha hr (2 * k) aω qj
    _ ≤ 2 * A * (B * (I.card : ℝ)) ^ k *
        ((k : ℝ) + 1 + Real.logb 2 (2 + (V.card : ℝ))) ^ (2 * k) := by
      exact hmom k hk I hI s η hIj hη hsum V hV

end
end SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments
