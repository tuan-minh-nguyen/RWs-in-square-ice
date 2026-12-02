import SquareIce.Components.CumulativeChangingCellCircuitTransport

/-!
# Actual changing-cutoff initial-energy assembly

The protected gauge expansion and the strict-circuit rough-response estimate
are proved on the same coherent common law.  This module joins them by the
pointwise partition into the cell-constant event and its complement.  The
full new-minus-old coarse-response expectation therefore has one exact
quadratic-shear term and one exceptional-response term.  Finite range of the
cumulative field discharges all integrability side conditions.

No coarse-matrix error, contraction factor, good-event probability, or
decaying-error conclusion is assumed.
-/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter Set Classical

namespace SquareIce.ComponentBandBridge.O3ActualInitialEnergy

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CumulativeFixedPhaseCeliso
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellQuadraticShearMoment
open SquareIce.ComponentBandBridge.CumulativeChangingCellCircuitTransport
open SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison
open SquareIce.ComponentBandBridge.O1O3CoherentBatch
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.CelisoReflection.AEObservableResponse
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

set_option maxHeartbeats 800000
set_option warningAsError true
set_option autoImplicit false

noncomputable section

/-- The complete added interval, packaged with its finite range. -/
private noncomputable def intervalValueMap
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

/-- Every fixed-cutoff cell response times a power of the complete added
interval is integrable.  This uses one finite-range pair, not independence. -/
private lemma integrable_interval_mul_coarse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N K : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (X Y : Datum2) (power : ℕ) :
    Integrable (fun ω =>
      (cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω) ^ power *
        inner ℝ X (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite K σ)
          U ν hν θ x ω Y)) D.π := by
  let c := intervalValueMap D hfinite M N σ (cellAnchor U θ x)
  let A := phaseCellDataFixedMapOfFiniteRange
    (cumulativeAugmentedFaceField D hfinite K)
    (cumulativeNormalized_finiteRange D hfinite K) σ U θ x
  have h := (c.pair A).integrable_comp (μ := D.π)
    (fun z : ℝ × (Rect.Face U → ℝ) => z.1 ^ power *
      inner ℝ X (CelisoDuality.cellCoarse U z.2 ν hν Y))
  simpa only [c, A, intervalValueMap, phaseCellDataFixedMapOfFiniteRange,
    FiniteRangeMap.pair, observableCoarse, augmentedCellFaceData,
    fixedPhaseCellFaceData, cumulativeAugmentedFaceField,
    cumulativeNormalizedPhaseObservable, fixedPhaseObservable] using h

/-- **Exact actual initial-energy decomposition.**  The unrestricted
new-minus-old response expectation is the protected quadratic shear plus the
exceptional response, on one coherent law and at one fixed phase and offset. -/
theorem integral_cumulativeNativeCoarseResponse_sub_eq_good_add_bad
    (D : StationaryModel) (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    let A := {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}
    let c := fun ω => cumulativeIntervalPhaseValue D hfinite M N σ
      (cellAnchor U θ x) ω
    let J := potentialShearDatum P
    let qN := cumulativeNativeCoarseResponse D hfinite N σ U θ x ν hν P
    let qM := cumulativeNativeCoarseResponse D hfinite M σ U θ x ν hν P
    let qJ := fun ω => inner ℝ J
      (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
        U ν hν θ x ω J)
    (∫ ω, qN ω - qM ω ∂D.π) =
      (∫ ω, A.indicator (fun ω => c ω ^ 2 * qJ ω) ω ∂D.π) +
        ∫ ω, Aᶜ.indicator (fun ω => qN ω - qM ω) ω ∂D.π := by
  classical
  dsimp only
  let A : Set Environment :=
    {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}
  let c : Environment → ℝ := fun ω =>
    cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω
  let J := potentialShearDatum P
  let qN := cumulativeNativeCoarseResponse D hfinite N σ U θ x ν hν P
  let qM := cumulativeNativeCoarseResponse D hfinite M σ U θ x ν hν P
  let qJ : Environment → ℝ := fun ω => inner ℝ J
    (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
      U ν hν θ x ω J)
  change (∫ ω, qN ω - qM ω ∂D.π) = _
  have hA : MeasurableSet A := measurableSet_cumulativeCellConstantBetween
    D hfinite M N σ U θ x
  have hN : Integrable qN D.π :=
    (memLp_cumulativeNativeCoarseResponse D hfinite N σ U θ x ν hν P 1).integrable
      (by norm_num)
  have hM : Integrable qM D.π :=
    (memLp_cumulativeNativeCoarseResponse D hfinite M σ U θ x ν hν P 1).integrable
      (by norm_num)
  have hlin : Integrable (A.indicator (fun ω => -2 * c ω * inner ℝ J
      (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
        U ν hν θ x ω P))) D.π := by
    apply Integrable.indicator _ hA
    simpa only [c, pow_one, mul_assoc] using
      (integrable_interval_mul_coarse D hfinite M N M σ U θ x ν hν J P 1).const_mul (-2)
  have hquad : Integrable (A.indicator (fun ω => c ω ^ 2 * qJ ω)) D.π := by
    exact (integrable_interval_mul_coarse D hfinite M N M σ U θ x ν hν J J 2).indicator hA
  have hgood : (∫ ω, A.indicator (fun ω => qN ω - qM ω) ω ∂D.π) =
      ∫ ω, A.indicator (fun ω => c ω ^ 2 * qJ ω) ω ∂D.π := by
    simpa only [A, c, J, qN, qM, qJ,
      cumulativeNativeCoarseResponse_eq_observable] using
      (integral_protective_coarse_difference_eq_quadratic_coherent
        D S hfinite hMN σ U θ x ν hν P hlin hquad)
  have hsplit (ω : Environment) : qN ω - qM ω =
      A.indicator (fun ω => qN ω - qM ω) ω +
        Aᶜ.indicator (fun ω => qN ω - qM ω) ω := by
    by_cases hω : ω ∈ A
    · simp [hω]
    · simp [hω]
  calc
    (∫ ω, qN ω - qM ω ∂D.π) = ∫ ω,
        A.indicator (fun ω => qN ω - qM ω) ω +
          Aᶜ.indicator (fun ω => qN ω - qM ω) ω ∂D.π :=
      integral_congr_ae (ae_of_all _ hsplit)
    _ = (∫ ω, A.indicator (fun ω => qN ω - qM ω) ω ∂D.π) +
        ∫ ω, Aᶜ.indicator (fun ω => qN ω - qM ω) ω ∂D.π :=
      integral_add ((hN.sub hM).indicator hA) ((hN.sub hM).indicator hA.compl)
    _ = _ := by rw [hgood]

/-- **Actual changing-cutoff initial-energy bound.**  The good-event term is
bounded by the pure-flux zero-variation estimate and the bad-event term by
the strict-circuit rough response.  The retained constants and exponents are
exactly those of the two constituent theorems. -/
theorem exists_integral_cumulativeNativeCoarseResponse_sub_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hcutM : (M + 1 : ℝ) ≤ L * s ^ 2) (hcutN : (N + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hmR : U.m ≤ ⌊R⌋₊) (hnR : U.n ≤ ⌊R⌋₊)
    (hcircuit : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1)) :
    ∃ C : ℝ, 0 < C ∧
      (∫ ω, cumulativeNativeCoarseResponse D (actualOddFiniteField D E hradius)
          N σ U θ x ν (by linarith) P ω -
        cumulativeNativeCoarseResponse D (actualOddFiniteField D E hradius)
          M σ U θ x ν (by linarith) P ω ∂D.π) ≤
        4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
          ((ComponentSigns.oddDF 1 : ℝ) * Cs *
            (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) +
        Real.sqrt (4 * C) * s * Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by
  let hfinite := actualOddFiniteField D E hradius
  have hν0 : 0 < ν := by linarith
  let A : Set Environment :=
    {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}
  let qN := cumulativeNativeCoarseResponse D hfinite N σ U θ x ν hν0 P
  let qM := cumulativeNativeCoarseResponse D hfinite M σ U θ x ν hν0 P
  obtain ⟨C, hC, hbad⟩ := exists_integral_cumulativeNativeCoarseResponse_abs_sub_compl_le
    D E hradius hK hcross S L hL M N σ U θ x ν s hν hνs P
      hcutM hcutN hp hq hr hrR hmr hnr hmR hnR hcircuit
  refine ⟨C, hC, ?_⟩
  have hg := integral_protective_quadraticShear_le_pureFlux_coherent
    D E hcross S hfinite hMN σ U θ x ν hν0 P Cs hCs hsource
  have hid := integral_cumulativeNativeCoarseResponse_sub_eq_good_add_bad
    D S hfinite hMN σ U θ x ν hν0 P
  dsimp only at hg hid
  change (∫ ω, qN ω - qM ω ∂D.π) ≤ _
  rw [show (∫ ω, qN ω - qM ω ∂D.π) =
      (∫ ω, A.indicator (fun ω =>
        cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω ^ 2 *
          inner ℝ (potentialShearDatum P)
            (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
              U ν hν0 θ x ω (potentialShearDatum P))) ω ∂D.π) +
        ∫ ω, Aᶜ.indicator (fun ω => qN ω - qM ω) ω ∂D.π from hid]
  have hd : Integrable (fun ω => qN ω - qM ω) D.π :=
    ((memLp_cumulativeNativeCoarseResponse D hfinite N σ U θ x ν hν0 P 1).integrable
      (by norm_num)).sub
    ((memLp_cumulativeNativeCoarseResponse D hfinite M σ U θ x ν hν0 P 1).integrable
      (by norm_num))
  have hA : MeasurableSet A := measurableSet_cumulativeCellConstantBetween
    D hfinite M N σ U θ x
  have hbadInt : Integrable (Aᶜ.indicator (fun ω => qN ω - qM ω)) D.π :=
    hd.indicator hA.compl
  have habsInt : Integrable (Aᶜ.indicator (fun ω => |qN ω - qM ω|)) D.π :=
    hd.abs.indicator hA.compl
  have hsigned : (∫ ω, Aᶜ.indicator (fun ω => qN ω - qM ω) ω ∂D.π) ≤
      ∫ ω, Aᶜ.indicator (fun ω => |qN ω - qM ω|) ω ∂D.π := by
    apply integral_mono hbadInt habsInt
    intro ω
    by_cases hω : ω ∈ Aᶜ
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      exact le_abs_self _
    · simp only [Set.indicator_of_notMem hω, le_refl]
  exact add_le_add hg.2 (hsigned.trans hbad)

end

end SquareIce.ComponentBandBridge.O3ActualInitialEnergy
