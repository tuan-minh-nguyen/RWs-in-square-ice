/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CoherentBandAndShear
import SquareIce.Components.CumulativeChangingCellGaugeStatistics
import SquareIce.Components.CumulativeFairResidual

set_option autoImplicit false

/-!
# Fair phase/offset protected changing-cell comparison

This module lifts the fixed-phase protected two-cutoff gauge identity and its
sharp quadratic-shear estimate to the actual fair checkerboard phase and
independent area-uniform grid offset.  Both cutoffs, the complete added
interval, the native cell-constant event and the old-cell datum remain literal.
The exceptional event is not assigned a probability or a rough-cell estimate.
-/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter

namespace SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison

open SquareIce Components InfiniteVolume
open SquareIce.TorusLimit
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentE3
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.O1O3CoherentBatch
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellGaugeStatistics
open SquareIce.ComponentBandBridge.CumulativeChangingCellQuadraticShearMoment
open SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison
open SquareIce.ComponentBandBridge.CumulativeFixedPhaseCeliso
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.RawCumulativePhysicalComparison
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments
open InfiniteVolume.NativeAbsoluteBandKhintchineRate
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CellGrid SquareIce.FiniteCell
open FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance fairNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance fairNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance fairOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance fairJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- The complete interval value at one fixed phase and face, as a finite-range
map.  This is the same finite-range mechanism as the fixed-cell comparison. -/
private noncomputable def fixedIntervalValueMap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (x : Lattice) : FiniteRangeMap Environment ℝ where
  toFun ω := cumulativeIntervalPhaseValue D hfinite M N σ x ω
  measurable_toFun := measurable_cumulativeIntervalPhaseValue D hfinite M N σ x
  finite_range := by
    apply finite_range_finset_sum
    intro n _hn
    exact finite_range_normalizedPhaseValue
      (AEActualBandData.dyadicBand D hfinite n) σ x

/-- The same interval value jointly on the fair phase and independent offset.
Only finitely many anchors occur, so finite range persists jointly. -/
private noncomputable def fairIntervalValueMap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (U : Rect) (x : Lattice) :
    FiniteRangeMap (Ω × GridOffset U) ℝ where
  toFun a := cumulativeIntervalPhaseValue D hfinite M N a.1.2
    (cellAnchor U a.2 x) a.1.1
  measurable_toFun := by
    apply measurable_from_prod_countable_left
    intro θ
    apply measurable_from_prod_countable_left
    intro σ
    exact measurable_cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x)
  finite_range := by
    let t : GridOffset U → Set ℝ := fun θ => Set.range (fun a : Ω =>
      cumulativeIntervalPhaseValue D hfinite M N a.2 (cellAnchor U θ x) a.1)
    have ht : ∀ θ, (t θ).Finite := by
      intro θ
      let u : Phase → Set ℝ := fun σ => Set.range (fun ω =>
        cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω)
      have hu : ∀ σ, (u σ).Finite := fun σ =>
        (fixedIntervalValueMap D hfinite M N σ (cellAnchor U θ x)).finite_range
      apply (Set.Finite.biUnion (s := Set.univ) Set.finite_univ (t := u)
        (fun σ _ => hu σ)).subset
      rintro z ⟨⟨ω, σ⟩, rfl⟩
      simp only [Set.mem_iUnion, Set.mem_univ, exists_const]
      exact ⟨σ, ω, rfl⟩
    apply (Set.Finite.biUnion (s := Set.univ) Set.finite_univ (t := t)
      (fun θ _ => ht θ)).subset
    rintro z ⟨⟨⟨ω, σ⟩, θ⟩, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_univ, exists_const]
    exact ⟨θ, (ω, σ), rfl⟩

/-- Fixed-section integrability of every old/new response multiplied by any
power of the complete interval.  No product factorization is used. -/
private lemma integrable_fixedInterval_mul_coarse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N K : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (X Y : Datum2) (power : ℕ) :
    Integrable (fun ω =>
      (cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω) ^ power *
        inner ℝ X (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite K σ)
          U ν hν θ x ω Y)) D.π := by
  let c := fixedIntervalValueMap D hfinite M N σ (cellAnchor U θ x)
  let A := phaseCellDataFixedMapOfFiniteRange
    (cumulativeAugmentedFaceField D hfinite K)
    (cumulativeNormalized_finiteRange D hfinite K) σ U θ x
  have h := (c.pair A).integrable_comp (μ := D.π)
    (fun z : ℝ × (Rect.Face U → ℝ) => z.1 ^ power *
      inner ℝ X (CelisoDuality.cellCoarse U z.2 ν hν Y))
  simpa only [c, A, fixedIntervalValueMap, phaseCellDataFixedMapOfFiniteRange,
    FiniteRangeMap.pair, observableCoarse, augmentedCellFaceData,
    fixedPhaseCellFaceData, cumulativeAugmentedFaceField,
    cumulativeNormalizedPhaseObservable, fixedPhaseObservable] using h

/-- Joint fair phase/offset integrability, again from one finite-range pair on
one measure rather than from independence of the two factors. -/
private lemma integrable_fairInterval_mul_coarse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N K : ℕ) (U : Rect) (x : Lattice) (ν : ℝ) (hν : 0 < ν)
    (X Y : Datum2) (power : ℕ) :
    Integrable (fun a : Ω × GridOffset U =>
      (cumulativeIntervalPhaseValue D hfinite M N a.1.2
        (cellAnchor U a.2 x) a.1.1) ^ power *
        inner ℝ X (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite K a.1.2)
          U ν hν a.2 x a.1.1 Y)) ((law D).prod (offsetLaw U)) := by
  let c := fairIntervalValueMap D hfinite M N U x
  let A := augmentedJointCellDataMapOfFiniteRange
    (cumulativeAugmentedFaceField D hfinite K)
    (cumulativeNormalized_finiteRange D hfinite K) U x
  have h := (c.pair A).integrable_comp (μ := (law D).prod (offsetLaw U))
    (fun z : ℝ × (Rect.Face U → ℝ) => z.1 ^ power *
      inner ℝ X (CelisoDuality.cellCoarse U z.2 ν hν Y))
  simpa only [c, A, fairIntervalValueMap, augmentedJointCellDataMapOfFiniteRange,
    FiniteRangeMap.pair, observableCoarse, augmentedCellFaceData,
    cumulativeAugmentedFaceField, cumulativeNormalizedPhaseObservable,
    fixedPhaseObservable] using h

/-- The native protective event is measurable jointly in environment, phase
and offset; it is not replaced by an independently sampled event. -/
private lemma measurableSet_fairCellConstantBetween
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (U : Rect) (x : Lattice) :
    MeasurableSet {a : Ω × GridOffset U |
      CumulativeCellConstantBetween D hfinite M N a.1.2 U a.2 x a.1.1} := by
  rw [measurableSet_setOfPred]
  apply measurable_from_prod_countable_left
  intro θ
  apply measurable_from_prod_countable_left
  intro σ
  exact measurableSet_setOfPred.mp
    (measurableSet_cumulativeCellConstantBetween D hfinite M N σ U θ x)

/-- Fubini in the order used by the fixed-section comparison. -/
private lemma integral_fair_eq_offset_phase
    (D : StationaryModel) (U : Rect) (f : (Ω × GridOffset U) → ℝ)
    (hf : Integrable f ((law D).prod (offsetLaw U))) :
    (∫ a, f a ∂(law D).prod (offsetLaw U)) =
      ∫ θ, ∫ σ, ∫ ω, f ((ω, σ), θ) ∂D.π ∂phaseLaw ∂offsetLaw U := by
  rw [integral_prod_symm f hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_left_ae] with θ hθ
  exact integral_prod_symm _ hθ

/-- The fair protected quadratic term has the explicit area-normalized finite
offset sum.  In particular `Rect.area U > 0`; no zero-area denominator is
silently discarded. -/
theorem integral_fair_protective_quadraticShear_eq_area_inv_sum
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (U : Rect) (x : Lattice) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    let J := potentialShearDatum P
    let q := fun (σ : Phase) (θ : GridOffset U) (ω : Environment) =>
      {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}.indicator
        (fun ω => cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω ^ 2 *
          inner ℝ J (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
            U ν hν θ x ω J)) ω
    (∫ a : Ω × GridOffset U,
      {a | CumulativeCellConstantBetween D hfinite M N a.1.2 U a.2 x a.1.1}.indicator
        (fun a => cumulativeIntervalPhaseValue D hfinite M N a.1.2
          (cellAnchor U a.2 x) a.1.1 ^ 2 *
          inner ℝ J (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M a.1.2)
            U ν hν a.2 x a.1.1 J)) a ∂(law D).prod (offsetLaw U)) =
      (Rect.area U)⁻¹ * ∑ r : ZMod U.m, ∑ s : ZMod U.n,
        ∫ σ, ∫ ω, q σ (r, s) ω ∂D.π ∂phaseLaw := by
  classical
  dsimp only
  let J := potentialShearDatum P
  let f : (Ω × GridOffset U) → ℝ := fun a =>
    {a | CumulativeCellConstantBetween D hfinite M N a.1.2 U a.2 x a.1.1}.indicator
      (fun a => cumulativeIntervalPhaseValue D hfinite M N a.1.2
        (cellAnchor U a.2 x) a.1.1 ^ 2 *
        inner ℝ J (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M a.1.2)
          U ν hν a.2 x a.1.1 J)) a
  have hf : Integrable f ((law D).prod (offsetLaw U)) := by
    exact (integrable_fairInterval_mul_coarse D hfinite M N M U x ν hν J J 2).indicator
      (measurableSet_fairCellConstantBetween D hfinite M N U x)
  rw [integral_fair_eq_offset_phase D U f hf, integral_offset_eq_area_inv_sum]
  rfl

/-- **Fair phase/offset protected changing-cutoff comparison.**  The exact
good-event new-minus-old response equals the positive quadratic-shear term on
one common measure.  Its upper bound retains the actual interval second-moment
source budget and the old normalization.  This says nothing about the
exceptional-cell contribution or scale contraction. -/
theorem integral_fair_protective_cumulativeNormalized_twoCutoffs_sub_eq_quadratic
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (U : Rect) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs) :
    let A : Set (Ω × GridOffset U) := {a |
      CumulativeCellConstantBetween D hfinite M N a.1.2 U a.2 x a.1.1}
    let c := fun a : Ω × GridOffset U => cumulativeIntervalPhaseValue D hfinite M N
      a.1.2 (cellAnchor U a.2 x) a.1.1
    let J := potentialShearDatum P
    let old := fun a : Ω × GridOffset U => observableCoarse
      (cumulativeNormalizedPhaseObservable D hfinite M a.1.2) U ν hν a.2 x a.1.1
    let new := fun a : Ω × GridOffset U => observableCoarse
      (cumulativeNormalizedPhaseObservable D hfinite N a.1.2) U ν hν a.2 x a.1.1
    let q := fun a : Ω × GridOffset U => A.indicator
      (fun a => c a ^ 2 * inner ℝ J (old a J)) a
    ((∫ a, A.indicator (fun a => inner ℝ P (new a P) - inner ℝ P (old a P)) a
        ∂(law D).prod (offsetLaw U)) = ∫ a, q a ∂(law D).prod (offsetLaw U)) ∧
      0 ≤ (∫ a, q a ∂(law D).prod (offsetLaw U)) ∧
      (∫ a, q a ∂(law D).prod (offsetLaw U)) ≤
        4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
          ((ComponentSigns.oddDF 1 : ℝ) * Cs *
            (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) := by
  classical
  dsimp only
  let A : Set (Ω × GridOffset U) := {a |
    CumulativeCellConstantBetween D hfinite M N a.1.2 U a.2 x a.1.1}
  let c := fun a : Ω × GridOffset U => cumulativeIntervalPhaseValue D hfinite M N
    a.1.2 (cellAnchor U a.2 x) a.1.1
  let J := potentialShearDatum P
  let old := fun a : Ω × GridOffset U => observableCoarse
    (cumulativeNormalizedPhaseObservable D hfinite M a.1.2) U ν hν a.2 x a.1.1
  let new := fun a : Ω × GridOffset U => observableCoarse
    (cumulativeNormalizedPhaseObservable D hfinite N a.1.2) U ν hν a.2 x a.1.1
  let d : (Ω × GridOffset U) → ℝ := A.indicator
    (fun a => inner ℝ P (new a P) - inner ℝ P (old a P))
  let q : (Ω × GridOffset U) → ℝ := A.indicator
    (fun a => c a ^ 2 * inner ℝ J (old a J))
  have hA : MeasurableSet A := measurableSet_fairCellConstantBetween D hfinite M N U x
  have hd : Integrable d ((law D).prod (offsetLaw U)) := by
    apply Integrable.indicator _ hA
    apply ((integrable_fairInterval_mul_coarse D hfinite M N N U x ν hν P P 0).sub
      (integrable_fairInterval_mul_coarse D hfinite M N M U x ν hν P P 0)).congr
    filter_upwards [] with a
    simp only [pow_zero, one_mul, Pi.sub_apply]
    rfl
  have hq : Integrable q ((law D).prod (offsetLaw U)) :=
    (integrable_fairInterval_mul_coarse D hfinite M N M U x ν hν J J 2).indicator hA
  have heq : (∫ a, d a ∂(law D).prod (offsetLaw U)) =
      ∫ a, q a ∂(law D).prod (offsetLaw U) := by
    rw [integral_fair_eq_offset_phase D U d hd, integral_fair_eq_offset_phase D U q hq]
    apply integral_congr_ae
    filter_upwards [] with θ
    apply integral_congr_ae
    filter_upwards [] with σ
    have hlin : Integrable ({ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}.indicator
        (fun ω => -2 * cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω *
          inner ℝ J (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
            U ν hν θ x ω P))) D.π := by
      apply Integrable.indicator _ (measurableSet_cumulativeCellConstantBetween
        D hfinite M N σ U θ x)
      simpa only [pow_one, mul_assoc] using
        (integrable_fixedInterval_mul_coarse D hfinite M N M σ U θ x ν hν J P 1).const_mul (-2)
    have hquad : Integrable ({ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}.indicator
        (fun ω => cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω ^ 2 *
          inner ℝ J (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
            U ν hν θ x ω J))) D.π :=
      (integrable_fixedInterval_mul_coarse D hfinite M N M σ U θ x ν hν J J 2).indicator
        (measurableSet_cumulativeCellConstantBetween D hfinite M N σ U θ x)
    exact integral_protective_coarse_difference_eq_quadratic_coherent
      D S hfinite hMN σ U θ x ν hν P hlin hquad
  have hqnon : ∀ a, 0 ≤ q a := by
    intro a
    by_cases ha : a ∈ A
    · simp only [q, Set.indicator_of_mem ha]
      exact mul_nonneg (sq_nonneg _) (CelisoDuality.cellCoarse_quadratic_nonneg U
        (cellFaceData U a.2 x (fun y => cumulativeNormalizedPhaseObservable D hfinite M a.1.2 y a.1.1))
        ν hν J)
    · simp [q, Set.indicator_of_notMem ha]
  have hq0 : 0 ≤ (∫ a, q a ∂(law D).prod (offsetLaw U)) := integral_nonneg hqnon
  refine ⟨heq, hq0, ?_⟩
  rw [integral_fair_eq_offset_phase D U q hq]
  have hsection (σ : Phase) (θ : GridOffset U) :
      0 ≤ (∫ ω, q ((ω, σ), θ) ∂D.π) ∧
      (∫ ω, q ((ω, σ), θ) ∂D.π) ≤
        4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
          ((ComponentSigns.oddDF 1 : ℝ) * Cs *
            (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) := by
    exact integral_protective_quadraticShear_le_pureFlux_coherent
      D E hcross S hfinite hMN σ U θ x ν hν P Cs hCs hsource
  calc
    (∫ θ, ∫ σ, ∫ ω, q ((ω, σ), θ) ∂D.π ∂phaseLaw ∂offsetLaw U) ≤
        ∫ _θ : GridOffset U, ∫ _σ : Phase,
          4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
            ((ComponentSigns.oddDF 1 : ℝ) * Cs *
              (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N)))
          ∂phaseLaw ∂offsetLaw U := by
      apply integral_mono_of_nonneg
      · filter_upwards [] with θ
        exact integral_nonneg (fun σ => (hsection σ θ).1)
      · exact integrable_const _
      · filter_upwards [] with θ
        have h := integral_mono_of_nonneg
          (μ := phaseLaw)
          (f := fun σ => ∫ ω, q ((ω, σ), θ) ∂D.π)
          (g := fun _ => 4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
            ((ComponentSigns.oddDF 1 : ℝ) * Cs *
              (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))))
          (ae_of_all _ (fun σ => (hsection σ θ).1)) (integrable_const _)
          (ae_of_all _ (fun σ => (hsection σ θ).2))
        simpa using h
    _ = 4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
          ((ComponentSigns.oddDF 1 : ℝ) * Cs *
            (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) := by simp

end
end SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison
