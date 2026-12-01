/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeChangingCellQuadraticShearMoment
import SquareIce.Components.CumulativeFairResidual

set_option autoImplicit false

/-!
# Protected changing-cell energy comparison

On the native cell-constant event, this module assembles the exact two-cutoff
constant-height gauge expansion, cancellation of its mixed term by physical
component-sign resampling, and the protected quadratic-shear moment estimate.
The old and new fields are the literal normalized cumulative fields at cutoffs
`M` and `N`, on one fixed environment, checkerboard phase, grid offset and cell
anchor.  No exceptional-event probability, changing-scale contraction, or
phase/offset interchange is asserted.
-/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter

namespace SquareIce.ComponentBandBridge.CumulativeChangingCellProtectedComparison

open SquareIce Components InfiniteVolume
open SquareIce.TorusLimit
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open InfiniteVolume.NativeAbsoluteBandKhintchineRate
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.CumulativeFixedPhaseCeliso
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.RawCumulativePhysicalComparison
open InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellAddedSignResampling
open SquareIce.ComponentBandBridge.CumulativeChangingCellQuadraticShearMoment
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CellGrid SquareIce.FiniteCell
open FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- The literal added interval as a finite-range map. -/
private noncomputable def cumulativeIntervalPhaseValueMap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (x : Lattice) : FiniteRangeMap Environment ℝ where
  toFun ω := cumulativeIntervalPhaseValue D hfinite M N σ x ω
  measurable_toFun := by
    apply Finset.measurable_sum
    intro n _hn
    exact measurable_normalizedPhaseValue
      (AEActualBandData.dyadicBand D hfinite n) σ x
  finite_range := by
    apply finite_range_finset_sum
    intro n _hn
    exact finite_range_normalizedPhaseValue
      (AEActualBandData.dyadicBand D hfinite n) σ x


/-- Integrability of the complete mixed and quadratic terms in the exact
constant-height polarization.  Both factors come from one finite-range pair,
so no product-factorization or conditional-independence assertion is used. -/
private lemma integrable_cumulativePhase_gauge_correction
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (power : ℕ) :
    Integrable (fun ω =>
      (cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω) ^ power *
        inner ℝ (potentialShearDatum P)
          (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
            U ν hν θ x ω
            (if power = 1 then P else potentialShearDatum P))) D.π := by
  let c := cumulativeIntervalPhaseValueMap D hfinite M N σ (cellAnchor U θ x)
  let A := phaseCellDataFixedMapOfFiniteRange
    (cumulativeAugmentedFaceField D hfinite M)
    (cumulativeNormalized_finiteRange D hfinite M) σ U θ x
  have h := (c.pair A).integrable_comp (μ := D.π) (fun z : ℝ × (Rect.Face U → ℝ) =>
    z.1 ^ power * inner ℝ (potentialShearDatum P)
      (CelisoDuality.cellCoarse U z.2 ν hν
        (if power = 1 then P else potentialShearDatum P)))
  simpa only [c, A, cumulativeIntervalPhaseValueMap,
    phaseCellDataFixedMapOfFiniteRange, FiniteRangeMap.pair,
    observableCoarse, augmentedCellFaceData, fixedPhaseCellFaceData,
    cumulativeAugmentedFaceField, cumulativeNormalizedPhaseObservable,
    fixedPhaseObservable] using h

/-- **Protected changing-cutoff increment identity.**  On the native
cell-constant event, the new-minus-old quadratic response has exactly the
protected quadratic-shear expectation.  The mixed term is cancelled using the
actual E3 physical-component sign law; no symmetry of the original finite
cell orbit or a separate torus law is substituted for it. -/
theorem integral_protective_cumulativeNormalized_twoCutoffs_sub_eq_quadraticShear
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    let A := {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}
    let c := fun ω => cumulativeIntervalPhaseValue D hfinite M N σ
      (cellAnchor U θ x) ω
    let q₀ := fun ω => inner ℝ P
      (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
        U ν hν θ x ω P)
    let q₁ := fun ω => inner ℝ P
      (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite N σ)
        U ν hν θ x ω P)
    let q := fun ω => inner ℝ (potentialShearDatum P)
      (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
        U ν hν θ x ω (potentialShearDatum P))
    (∫ ω, A.indicator (fun ω => q₁ ω - q₀ ω) ω ∂D.π) =
      ∫ ω, A.indicator (fun ω => c ω ^ 2 * q ω) ω ∂D.π := by
  classical
  dsimp only
  let A : Set Environment :=
    {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}
  let c : Environment → ℝ := fun ω =>
    cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω
  let q₀ : Environment → ℝ := fun ω => inner ℝ P
    (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
      U ν hν θ x ω P)
  let q₁ : Environment → ℝ := fun ω => inner ℝ P
    (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite N σ)
      U ν hν θ x ω P)
  let l : Environment → ℝ := fun ω => -2 * c ω * inner ℝ (potentialShearDatum P)
    (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
      U ν hν θ x ω P)
  let q : Environment → ℝ := fun ω => inner ℝ (potentialShearDatum P)
    (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
      U ν hν θ x ω (potentialShearDatum P))
  have hA : MeasurableSet A := measurableSet_cumulativeCellConstantBetween
    D hfinite M N σ U θ x
  have hil : Integrable l D.π := by
    have h := integrable_cumulativePhase_gauge_correction
      D hfinite (M := M) (N := N) σ U θ x ν hν P 1
    dsimp only [l, c]
    simpa only [pow_one, if_true, mul_assoc] using h.const_mul (-2)
  have hiq : Integrable (fun ω => c ω ^ 2 * q ω) D.π := by
    have h := integrable_cumulativePhase_gauge_correction
      D hfinite (M := M) (N := N) σ U θ x ν hν P 2
    dsimp only [q, c]
    simpa only [show (2 : ℕ) ≠ 1 by omega, if_false] using h
  have hpoint : A.indicator (fun ω => q₁ ω - q₀ ω) =
      fun ω => A.indicator l ω + A.indicator (fun ω => c ω ^ 2 * q ω) ω := by
    funext ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω,
        Set.indicator_of_mem hω]
      have hg := cumulativeNormalized_observableCoarse_twoCutoffs_of_cellConstant
        D hfinite hMN σ U θ x hω ν hν P
      dsimp only at hg
      change q₁ ω - q₀ ω = l ω + c ω ^ 2 * q ω
      dsimp only [q₁, q₀, l, q, c]
      rw [hg]
      ring
    · simp only [Set.indicator_of_notMem hω, add_zero]
  rw [hpoint, integral_add (hil.indicator hA) (hiq.indicator hA)]
  have hlzero : (∫ ω, A.indicator l ω ∂D.π) = 0 := by
    exact integral_cumulativeInterval_potentialShearDatum_linearCorrection_eq_zero
      S hfinite hMN σ U θ x ν hν P
  rw [hlzero, zero_add]

/-- **Protected changing-cell energy bounds.**  The protected new-minus-old
response is nonnegative and at most the exact old-cell envelope times the
complete interval's arbitrary-radius second-moment bound.  The exceptional
event, its probability, and the complementary rough-cell contribution remain
outside this theorem. -/
theorem integral_protective_cumulativeNormalized_twoCutoffs_sub_bounds
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs) :
    let A := {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}
    let q₀ := fun ω => inner ℝ P
      (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
        U ν hν θ x ω P)
    let q₁ := fun ω => inner ℝ P
      (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite N σ)
        U ν hν θ x ω P)
    (0 ≤ ∫ ω, A.indicator (fun ω => q₁ ω - q₀ ω) ω ∂D.π) ∧
      (∫ ω, A.indicator (fun ω => q₁ ω - q₀ ω) ω ∂D.π) ≤
        cumulativeOldCellResponseBound D hfinite N U
          (θ - offsetCast U (phaseAnchor σ)) (x - phaseAnchor σ) ν P *
        ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) := by
  have heq := integral_protective_cumulativeNormalized_twoCutoffs_sub_eq_quadraticShear
    S hfinite hMN σ U θ x ν hν P
  have hq := integral_protective_cumulativeInterval_quadraticShear_bounds
    D E hcross S hfinite hMN σ U θ x ν hν P Cs hCs hsource
  dsimp only at heq hq ⊢
  rw [heq]
  exact hq

#check @cumulativeIntervalPhaseValueMap
#check @integrable_cumulativePhase_gauge_correction
#check @integral_protective_cumulativeNormalized_twoCutoffs_sub_eq_quadraticShear
#check @integral_protective_cumulativeNormalized_twoCutoffs_sub_bounds

#print axioms cumulativeIntervalPhaseValueMap
#print axioms integrable_cumulativePhase_gauge_correction
#print axioms integral_protective_cumulativeNormalized_twoCutoffs_sub_eq_quadraticShear
#print axioms integral_protective_cumulativeNormalized_twoCutoffs_sub_bounds

end
end SquareIce.ComponentBandBridge.CumulativeChangingCellProtectedComparison
