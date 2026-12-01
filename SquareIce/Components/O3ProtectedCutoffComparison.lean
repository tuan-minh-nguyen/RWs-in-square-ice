import SquareIce.Components.CumulativeChangingCellQuadraticShearMoment
import SquareIce.Components.CumulativeFairResidual
import SquareIce.Analysis.CellShortInterval
import SquareIce.Analysis.AlternatingComparison

/-!
# Protected changing-cutoff comparison

The old mixed linear term is cancelled by the verified physical added-sign
resampling theorem. The quadratic correction is evaluated at a pure-flux
datum; use the zero-variation estimate, not a bound depending on the size
of the finite marked cylinder. These are the good-event estimates in
celshort and the small-gap part of celall, not the full contraction.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory Filter Set

namespace SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison

open SquareIce Components InfiniteVolume
open SquareIce.TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellAddedSignResampling
open SquareIce.ComponentBandBridge.CumulativeChangingCellQuadraticShearMoment
open SquareIce.ComponentBandBridge.CumulativeSameField
open SquareIce.ComponentBandBridge.CumulativeFixedPhaseCeliso
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.CelisoReflection.AEObservableResponse
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation FiniteCell.ConstantStreamResponse FiniteCell.CellIsotropy
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.RawCumulativePhysicalComparison
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments

noncomputable section

/-- The shear of a pure-potential datum has precisely four times the squared
Euclidean potential norm in its flux component. -/
theorem potentialShear_flux_norm_sq (P : Datum2) :
    ‖vectorOf (constantData 1 (planeOf (WithLp.fst P)))‖ ^ 2 =
      4 * ‖WithLp.fst P‖ ^ 2 := by
  rw [vectorOf_norm_sq, constantData_apply, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp only [planeOf, Prod.fst, Prod.snd, Real.norm_eq_abs, sq_abs]
  ring

/-- The native old-cell response on the shear datum is bounded by the pure
flux zero-variation estimate, uniformly in the old height and rectangle. -/
theorem observableCoarse_potentialShear_le
    (H : FaceObservable) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (θ : GridOffset U) (x : Lattice) (ω : Environment) (P : Datum2) :
    inner ℝ (potentialShearDatum P)
      (observableCoarse H U ν hν θ x ω (potentialShearDatum P)) ≤
        4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 := by
  have h := CelisoDuality.cellCoarse_zeroTrial_qq_le U
    (cellFaceData U θ x (fun y => H y ω)) ν hν
    (vectorOf (constantData 1 (planeOf (WithLp.fst P))))
  rw [potentialShear_flux_norm_sq P] at h
  change inner ℝ (potentialShearDatum P)
    (observableCoarse H U ν hν θ x ω (potentialShearDatum P)) ≤ _ at h
  calc
    _ ≤ _ := h
    _ = _ := by ring

/-- The sharp cell-size-independent protected second-order error in the
old normalization. No independence between the old response and the new
interval amplitude is used. -/
theorem integral_protective_quadraticShear_le_pureFlux
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs) :
    let c := fun ω => cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω
    let J := potentialShearDatum P
    let q := fun ω => inner ℝ J
      (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
        U ν hν θ x ω J)
    0 ≤ (∫ ω, {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}.indicator
      (fun ω => c ω ^ 2 * q ω) ω ∂D.π) ∧
    (∫ ω, {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}.indicator
      (fun ω => c ω ^ 2 * q ω) ω ∂D.π) ≤
      4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
        ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) := by
  classical
  dsimp only
  let c := fun ω => cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω
  let J := potentialShearDatum P
  let q := fun ω => inner ℝ J
    (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
      U ν hν θ x ω J)
  let A := {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}
  let K := 4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hc := integrable_and_integral_cumulativeIntervalPhaseValue_sq_le_of_source_bound
    D E hcross S hfinite hMN σ (cellAnchor U θ x) Cs hCs hsource
  have hcint : Integrable (fun ω => c ω ^ 2) D.π := hc.1
  have hq (ω : Environment) : 0 ≤ q ω := by
    exact CelisoDuality.cellCoarse_quadratic_nonneg U
      (cellFaceData U θ x
        (fun y => cumulativeNormalizedPhaseObservable D hfinite M σ y ω)) ν hν J
  have hqu (ω : Environment) : q ω ≤ K :=
    observableCoarse_potentialShear_le
      (cumulativeNormalizedPhaseObservable D hfinite M σ) U ν hν θ x ω P
  have hnon (ω : Environment) : 0 ≤ A.indicator (fun ω => c ω ^ 2 * q ω) ω := by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      exact mul_nonneg (sq_nonneg _) (hq ω)
    · simp [Set.indicator_of_notMem hω]
  have hupper (ω : Environment) :
      A.indicator (fun ω => c ω ^ 2 * q ω) ω ≤ K * c ω ^ 2 := by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      calc
        _ ≤ c ω ^ 2 * K := mul_le_mul_of_nonneg_left (hqu ω) (sq_nonneg _)
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hω]
      positivity
  refine ⟨integral_nonneg hnon, ?_⟩
  calc
    _ ≤ ∫ ω, K * c ω ^ 2 ∂D.π :=
      integral_mono_of_nonneg (ae_of_all _ hnon) (hcint.const_mul K)
        (ae_of_all _ hupper)
    _ = K * ∫ ω, c ω ^ 2 ∂D.π := by rw [integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc.2.2 hK

/-- Integrate the actual good-event gauge expansion, cancel the linear
term, and retain the sharp positive quadratic correction. Integrability
of both indicated terms is explicit; bounded finite-cell data can discharge
it without any assumption about independence. -/
theorem integral_protective_coarse_difference_eq_quadratic
    (D : StationaryModel) (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    let c := fun ω => cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω
    let A := {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}
    let J := potentialShearDatum P
    let old := fun ω => observableCoarse
      (cumulativeNormalizedPhaseObservable D hfinite M σ) U ν hν θ x ω
    let new := fun ω => observableCoarse
      (cumulativeNormalizedPhaseObservable D hfinite N σ) U ν hν θ x ω
    Integrable (A.indicator (fun ω => -2 * c ω * inner ℝ J (old ω P))) D.π →
    Integrable (A.indicator (fun ω => c ω ^ 2 * inner ℝ J (old ω J))) D.π →
    (∫ ω, A.indicator (fun ω => inner ℝ P (new ω P) -
        inner ℝ P (old ω P)) ω ∂D.π) =
      ∫ ω, A.indicator (fun ω => c ω ^ 2 * inner ℝ J (old ω J)) ω ∂D.π := by
  classical
  dsimp only
  intro hlin hquad
  let c := fun ω => cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω
  let A := {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}
  let J := potentialShearDatum P
  let old := fun ω => observableCoarse
    (cumulativeNormalizedPhaseObservable D hfinite M σ) U ν hν θ x ω
  let new := fun ω => observableCoarse
    (cumulativeNormalizedPhaseObservable D hfinite N σ) U ν hν θ x ω
  have he (ω : Environment) :
      A.indicator (fun ω => inner ℝ P (new ω P) - inner ℝ P (old ω P)) ω =
      A.indicator (fun ω => -2 * c ω * inner ℝ J (old ω P)) ω +
      A.indicator (fun ω => c ω ^ 2 * inner ℝ J (old ω J)) ω := by
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω]
      have h := cumulativeNormalized_observableCoarse_twoCutoffs_of_cellConstant
        D hfinite hMN σ U θ x hω ν hν P
      change inner ℝ P (new ω P) = inner ℝ P (old ω P) -
        2 * c ω * inner ℝ J (old ω P) + c ω ^ 2 * inner ℝ J (old ω J) at h
      linarith only [h]
    · simp [Set.indicator_of_notMem hω]
  calc
    _ = ∫ ω, A.indicator (fun ω => -2 * c ω * inner ℝ J (old ω P)) ω +
        A.indicator (fun ω => c ω ^ 2 * inner ℝ J (old ω J)) ω ∂D.π :=
      integral_congr_ae (ae_of_all _ he)
    _ = _ := by
      rw [integral_add hlin hquad]
      have hz := integral_cumulativeInterval_potentialShearDatum_linearCorrection_eq_zero
        S hfinite hMN σ U θ x ν hν P
      change (∫ ω, A.indicator (fun ω => -2 * c ω * inner ℝ J (old ω P)) ω ∂D.π) = 0 at hz
      rw [hz, zero_add]

/-- Exceptional-event estimate for a nonnegative quadratic response.
The probability factor is retained explicitly. -/
theorem integral_indicator_response_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Q : Ω → ℝ}
    (hQ : MemLp Q 2 μ) (hnon : ∀ ω, 0 ≤ Q ω)
    {G : Set Ω} (hG : MeasurableSet G) :
    (∫ ω, G.indicator Q ω ∂μ) ≤
      Real.sqrt (∫ ω, Q ω^2 ∂μ) * Real.sqrt (μ.real G) := by
  let g : Ω → ℝ := G.indicator (fun _ => 1)
  have hg : MemLp g 2 μ := MemLp.indicator hG (memLp_const 1)
  have hpq : (2:ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (f := Q) (g := g) (ae_of_all _ hnon)
    (ae_of_all _ (fun ω => by by_cases hω : ω ∈ G <;> simp [g,hω]))
    (by simpa only [ENNReal.ofReal_ofNat] using hQ)
    (by simpa only [ENNReal.ofReal_ofNat] using hg)
  have hleft : (∫ ω, Q ω*g ω ∂μ) = ∫ ω, G.indicator Q ω ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with ω
    by_cases hω : ω ∈ G <;> simp [g,hω]
  have hg_sq : (fun ω => g ω^(2:ℝ)) = g := by
    funext ω
    by_cases hω : ω ∈ G <;> simp [g,hω]
  have hg_int : (∫ ω, g ω^(2:ℝ) ∂μ) = μ.real G := by
    rw [hg_sq]
    exact integral_indicator_one hG
  have hQ_int : (∫ ω, Q ω^(2:ℝ) ∂μ) = ∫ ω, Q ω^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with ω
    rw [Real.rpow_two]
  rw [hleft,hQ_int,hg_int] at hcs
  simpa only [Real.sqrt_eq_rpow,one_div] using hcs

/-- With a rough second-moment estimate, the exceptional response is of
order s times the square root of the exceptional probability. -/
theorem integral_indicator_response_le_of_sq_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Q : Ω → ℝ} (hQ : MemLp Q 2 μ) (hnon : ∀ ω, 0 ≤ Q ω)
    {G : Set Ω} (hG : MeasurableSet G) {C s : ℝ}
    (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hM : (∫ ω, Q ω^2 ∂μ) ≤ C*s^2) :
    (∫ ω, G.indicator Q ω ∂μ) ≤
      Real.sqrt C * s * Real.sqrt (μ.real G) := by
  apply (integral_indicator_response_le hQ hnon hG).trans
  have h := Real.sqrt_le_sqrt hM
  rw [Real.sqrt_mul hC, Real.sqrt_sq hs] at h
  exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)


end
end SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison
