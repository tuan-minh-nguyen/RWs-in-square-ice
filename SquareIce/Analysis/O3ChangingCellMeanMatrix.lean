/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ChangingCellRecursion
import SquareIce.Components.CumulativeFairPhaseScaleArithmetic
import SquareIce.Components.ChangingScaleDefect

/-!
# Changing-cell normalized responses and the fair mean matrix

The independent-offset average of any scalar statistic of an actual cell is
identified with its zero-offset fair-phase average by translating through the
cell anchor.  This transports the existing zero-offset probabilistic recursion
to the fair `celiso` matrix without replacing either measure.  Normalized
coarse quadratic forms are then evaluated on the same law.
-/

open scoped BigOperators InnerProductSpace ENNReal Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.O3ChangingCellMeanMatrix

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open CumulativeFairResidual CumulativeSameField CumulativeFixedPhaseCeliso
open RawCumulativeMeanCellCorrection
open SquareIce.CelisoReflection SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality
open CellGrid FiniteCell FiniteCell.Grid
open CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Translation through a cell anchor identifies its independent-offset scalar
statistics with the zero-offset statistics on the fair-phase law.  The proof
uses the augmented translation on the nose, including its phase increment. -/
theorem integral_augmentedCellFaceData_offset_eq_anchored
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (Φ : (Rect.Face U → ℝ) → ℝ) :
    (∫ a, Φ (augmentedCellFaceData G U a 0) ∂(law D).prod (offsetLaw U)) =
      ∫ a, Φ (anchoredAugmentedCellFaceData G U a) ∂law D := by
  let _ : NeZero U.m := ⟨U.hm.ne'⟩
  let _ : NeZero U.n := ⟨U.hn.ne'⟩
  let _ : IsProbabilityMeasure (offsetLaw U) := by
    unfold offsetLaw
    infer_instance
  have hi : Integrable (fun a => Φ (augmentedCellFaceData G U a 0))
      ((law D).prod (offsetLaw U)) :=
    (augmentedJointCellDataMapOfFiniteRange G hrange U 0).integrable_comp Φ
  rw [integral_prod_symm _ hi]
  rw [← show (∫ _ : GridOffset U, (∫ a,
      Φ (anchoredAugmentedCellFaceData G U a) ∂law D) ∂offsetLaw U) =
      ∫ a, Φ (anchoredAugmentedCellFaceData G U a) ∂law D by simp]
  apply integral_congr_ae
  filter_upwards [] with θ
  let z := cellAnchor U θ 0
  let F : Ω → ℝ := fun a => Φ (anchoredAugmentedCellFaceData G U a)
  have hstat := MeasurePreserving.integral_comp'
    (f := augTranslateEquiv z) (measurePreserving_augTranslate D z) F
  calc
    (∫ a, Φ (augmentedCellFaceData G U (a, θ) 0) ∂law D) =
        ∫ a, F (augTranslate z a) ∂law D := by
      apply integral_congr_ae
      filter_upwards [] with a
      apply congrArg Φ
      funext f
      rw [anchoredAugmentedCellFaceData_apply, G.covariant]
      simp only [augmentedCellFaceData_apply, z]
      abel_nf
    _ = ∫ a, F a ∂law D := hstat

/-- Any scalar zero-offset cell statistic has the same phase-integral
representation as the independent-offset statistic. -/
theorem integral_anchoredCellObservable_eq_phase_integral
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (Φ : (Rect.Face U → ℝ) → ℝ) :
    (∫ a, Φ (anchoredAugmentedCellFaceData G U a) ∂law D) =
      ∫ σ, ∫ a, Φ ((phaseJointCellDataMapOfFiniteRange G hrange σ U 0).toFun a)
        ∂D.π.prod (offsetLaw U) ∂phaseLaw := by
  rw [← integral_augmentedCellFaceData_offset_eq_anchored D G hrange U Φ]
  exact integral_augmentedCellObservable_eq_phase_integral_of_finiteRange
    D G hrange U Φ

/-- The diagonal datum scaling is self-adjoint for the real inner product. -/
theorem inner_datumDiagonalScale_left (t : ℝ) (X Y : Datum2) :
    inner ℝ X (datumDiagonalScale t Y) = inner ℝ (datumDiagonalScale t X) Y := by
  rw [show datumDiagonalScale t X =
      pair (t • WithLp.fst X) (t⁻¹ • WithLp.snd X) from rfl,
    show datumDiagonalScale t Y =
      pair (t • WithLp.fst Y) (t⁻¹ • WithLp.snd Y) from rfl]
  simp only [inner_pair_left, inner_pair_right,
    real_inner_smul_left, real_inner_smul_right]
  rfl

/-- Normalized coarse quadratic forms on the zero-offset law have exactly the
fixed-phase centre-response representation, with no additional integrability
hypothesis beyond the actual finite-range field. -/
theorem integral_anchored_normalizedCellCoarse_quadratic
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (t : ℝ) (Q : Datum2) :
    (∫ a, inner ℝ Q (normalizedCellCoarse (squareRect N hN)
        (anchoredAugmentedCellFaceData G (squareRect N hN) a) ν hν t Q) ∂law D) =
      ∫ σ, centreResponse D.π (fixedPhaseObservable G σ) hN ν hν
        (datumDiagonalScale t Q) (datumDiagonalScale t Q) ∂phaseLaw := by
  rw [integral_anchoredCellObservable_eq_phase_integral D G hrange (squareRect N hN)
    (fun g => inner ℝ Q (normalizedCellCoarse (squareRect N hN) g ν hν t Q))]
  apply integral_congr_ae
  filter_upwards [] with σ
  calc
    (∫ a, inner ℝ Q (normalizedCellCoarse (squareRect N hN)
        ((phaseJointCellDataMapOfFiniteRange G hrange σ (squareRect N hN) 0).toFun a)
        ν hν t Q) ∂D.π.prod (offsetLaw (squareRect N hN))) =
      ∫ a, inner ℝ (datumDiagonalScale t Q)
        (CelisoDuality.cellCoarse (squareRect N hN)
          (fixedPhaseCellFaceData G σ (squareRect N hN) a 0) ν hν
          (datumDiagonalScale t Q)) ∂D.π.prod (offsetLaw (squareRect N hN)) := by
        apply integral_congr_ae
        filter_upwards [] with a
        simp only [phaseJointCellDataMapOfFiniteRange_apply]
        change inner ℝ Q (datumDiagonalScale t (coarseOperator ν hν
          (streamOperator (squareRect N hN)
            (fixedPhaseCellFaceData G σ (squareRect N hN) a 0))
          (datumConstant (squareRect N hN)) (potZero (squareRect N hN))
          (solZero (squareRect N hN)) (datumDiagonalScale t Q))) = _
        exact inner_datumDiagonalScale_left t Q _
    _ = centreResponse D.π (fixedPhaseObservable G σ) hN ν hν
        (datumDiagonalScale t Q) (datumDiagonalScale t Q) :=
      (centreResponse_fixedPhase_eq_joint G σ hN ν hν (datumDiagonalScale t Q)).symm

open RawCumulativeMeanCellDihedral.ChangingScaleDefect
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open SquareIce.CelisoDuality.AESaturatedSameField

/-- Scaling both inputs scales a centre response by the square of the scalar. -/
theorem centreResponse_smul_self
    (H : FaceObservable) {μ : Measure Environment} {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (c : ℝ) (Q : Datum2) :
    centreResponse μ H hN ν hν (c • Q) (c • Q) =
      c ^ 2 * centreResponse μ H hN ν hν Q Q := by
  unfold centreResponse
  simp_rw [map_smul, real_inner_smul_left, real_inner_smul_right,
    integral_const_mul]
  ring

/-- Entries of the fair matrix are phase integrals of the native centre
responses. -/
theorem fairPhaseMeanCellMatrix_apply_phase_integral
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i j : Fin 2 ⊕ Fin 2) :
    fairPhaseMeanCellMatrix D G hN ν hν i j =
      ∫ σ, centreResponse D.π (fixedPhaseObservable G σ) hN ν hν
        (nativeMeanCellBasis i) (nativeMeanCellBasis j) ∂phaseLaw := rfl

/-- The normalized pure-flux quadratic response at the native unit vector. -/
theorem integral_anchored_normalizedCellCoarse_pureFlux
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    let Q : Datum2 := pair 0 CelisoTranspose.SquareOrbit.e0
    (∫ a, inner ℝ Q (normalizedCellCoarse (squareRect N hN)
        (anchoredAugmentedCellFaceData G (squareRect N hN) a) ν hν t Q) ∂law D) =
      (t⁻¹) ^ 2 * meanCellQQ00 (fairPhaseMeanCellMatrix D G hN ν hν) := by
  dsimp only
  rw [integral_anchored_normalizedCellCoarse_quadratic D G hrange hN ν hν t]
  have hpoint (σ : Phase) :
      centreResponse D.π (fixedPhaseObservable G σ) hN ν hν
        (datumDiagonalScale t (pair 0 CelisoTranspose.SquareOrbit.e0)) (datumDiagonalScale t (pair 0 CelisoTranspose.SquareOrbit.e0)) =
      (t⁻¹) ^ 2 * centreResponse D.π (fixedPhaseObservable G σ) hN ν hν
        (pair 0 CelisoTranspose.SquareOrbit.e0) (pair 0 CelisoTranspose.SquareOrbit.e0) := by
    rw [show datumDiagonalScale t (pair 0 CelisoTranspose.SquareOrbit.e0) =
      pair (t • (0 : EuclideanSpace ℝ (Fin 2))) (t⁻¹ • CelisoTranspose.SquareOrbit.e0) from rfl,
      show pair (t • (0 : EuclideanSpace ℝ (Fin 2))) (t⁻¹ • CelisoTranspose.SquareOrbit.e0) =
        t⁻¹ • pair 0 CelisoTranspose.SquareOrbit.e0 by apply pair_ext <;> simp]
    exact centreResponse_smul_self (fixedPhaseObservable G σ) hN ν hν t⁻¹ (pair 0 CelisoTranspose.SquareOrbit.e0)
  simp_rw [hpoint, integral_const_mul]
  exact congrArg ((t⁻¹) ^ 2 * ·) (by
    simpa only [meanCellQQ00, nativeMeanCellBasis, Matrix.cons_val_zero] using
      (fairPhaseMeanCellMatrix_apply_phase_integral D G hN ν hν
        (Sum.inr 0) (Sum.inr 0)).symm)

/-- Cauchy--Schwarz controls the normalized coarse quadratic error by the
operator-error second moment on the actual law. -/
theorem abs_integral_normalizedCellCoarse_error_le
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (t : ℝ) (Q : Datum2) (hQ : ‖Q‖ = 1) :
    |∫ a, inner ℝ Q ((normalizedCellCoarse U
      (anchoredAugmentedCellFaceData G U a) ν hν t -
        ContinuousLinearMap.id ℝ Datum2) Q) ∂law D| ≤
      Real.sqrt (∫ a, ‖normalizedCellCoarse U
        (anchoredAugmentedCellFaceData G U a) ν hν t -
          ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) := by
  let B : Ω → Datum2 →L[ℝ] Datum2 := fun a =>
    normalizedCellCoarse U (anchoredAugmentedCellFaceData G U a) ν hν t -
      ContinuousLinearMap.id ℝ Datum2
  have hi : Integrable (fun a => ‖B a‖ ^ 2) (law D) := by
    exact integrable_anchoredAugmentedCellFaceData_ofFiniteRange D G hrange U
      (fun g => ‖normalizedCellCoarse U g ν hν t -
        ContinuousLinearMap.id ℝ Datum2‖ ^ 2)
  have hcs := InfiniteVolume.StationaryCellTrial.abs_integral_le_sqrt_integral_mul_sqrt_integral
    (μ := law D) (e := fun a => inner ℝ Q (B a Q))
    (A := fun a => ‖B a‖ ^ 2) (B := fun _ => (1 : ℝ))
    hi (integrable_const 1) (ae_of_all _ fun a => sq_nonneg ‖B a‖)
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun a => by
      have he : |inner ℝ Q (B a Q)| ≤ ‖B a‖ := by
        calc
          |inner ℝ Q (B a Q)| ≤ ‖Q‖ * ‖B a Q‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖Q‖ * (‖B a‖ * ‖Q‖) :=
            mul_le_mul_of_nonneg_left ((B a).le_opNorm Q) (norm_nonneg Q)
          _ = ‖B a‖ := by rw [hQ]; ring
      simpa only [Real.sqrt_sq (norm_nonneg (B a)), Real.sqrt_one, mul_one] using he)
  simpa only [B, integral_const, probReal_univ, one_smul, Real.sqrt_one, mul_one] using hcs

/-- Exact normalized-error formula for the current mismatch of two fair mean
cells, with independent cutoffs, cells and finite-range fields. -/
theorem integral_normalizedCellCoarse_error_pureFlux_eq_oldScaleCurrentResidual
    (D : StationaryModel)
    (G₀ : AugmentedBoundedCovariantFaceField)
    (hrange₀ : ∀ σ x, (Set.range (fun ω => G₀.toFun (ω, σ) x)).Finite)
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    {N₀ N : ℕ} (hN₀ : 0 < N₀) (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (t : ℝ)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D G₀ hN₀ ν hν))⁻¹) :
    let M₀ := fairPhaseMeanCellMatrix D G₀ hN₀ ν hν
    let M := fairPhaseMeanCellMatrix D G hN ν hν
    let Q : Datum2 := pair 0 CelisoTranspose.SquareOrbit.e0
    (∫ a, inner ℝ Q ((normalizedCellCoarse (squareRect N hN)
      (anchoredAugmentedCellFaceData G (squareRect N hN) a) ν hν t -
        ContinuousLinearMap.id ℝ Datum2) Q) ∂law D) =
      oldScaleCurrentResidual M₀ M := by
  dsimp only
  let M₀ := fairPhaseMeanCellMatrix D G₀ hN₀ ν hν
  let M := fairPhaseMeanCellMatrix D G hN ν hν
  let Q : Datum2 := pair 0 CelisoTranspose.SquareOrbit.e0
  have hflux := integral_anchored_normalizedCellCoarse_pureFlux D G hrange hN ν hν t
  have hscale : (t⁻¹) ^ 2 = meanCellInverseFlux M₀ := by
    calc
      (t⁻¹) ^ 2 = (t ^ 2)⁻¹ := inv_pow t 2
      _ = ((meanCellInverseFlux M₀)⁻¹)⁻¹ := by rw [hts]
      _ = meanCellInverseFlux M₀ := inv_inv _
  have holdqq : (meanCellInverseFlux M₀)⁻¹ = meanCellQQ00 M₀ := inv_inv _
  have hq₀ := fairPhaseMeanCellMatrix_qq00_pos D G₀ hrange₀ hN₀ ν hν
  have hOldScale : (t⁻¹) ^ 2 * meanCellQQ00 M = oldScaleFlux M₀ M := by
    rw [hscale]
    unfold oldScaleFlux meanCellInverseFlux
    field_simp [hq₀.ne']
  have hi : Integrable (fun a => inner ℝ Q (normalizedCellCoarse (squareRect N hN)
      (anchoredAugmentedCellFaceData G (squareRect N hN) a) ν hν t Q)) (law D) := by
    exact integrable_anchoredAugmentedCellFaceData_ofFiniteRange D G hrange
      (squareRect N hN) (fun g => inner ℝ Q (normalizedCellCoarse (squareRect N hN)
        g ν hν t Q))
  have hnorm : inner ℝ Q Q = (1 : ℝ) := by
    dsimp only [Q]
    simp
  simp only [sub_apply, ContinuousLinearMap.id_apply,
    inner_sub_right]
  rw [integral_sub hi (integrable_const (inner ℝ Q Q)), hnorm]
  dsimp only at hflux
  rw [hflux, hOldScale]
  simp only [oldScaleCurrentResidual, integral_const, probReal_univ, one_smul]
  rfl

/-- The normalized coarse-error second moment bounds the current mismatch. -/
theorem abs_oldScaleCurrentResidual_le_sqrt_of_normalizedError
    (D : StationaryModel)
    (G₀ : AugmentedBoundedCovariantFaceField)
    (hrange₀ : ∀ σ x, (Set.range (fun ω => G₀.toFun (ω, σ) x)).Finite)
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    {N₀ N : ℕ} (hN₀ : 0 < N₀) (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (t : ℝ)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D G₀ hN₀ ν hν))⁻¹) :
    |oldScaleCurrentResidual (fairPhaseMeanCellMatrix D G₀ hN₀ ν hν)
      (fairPhaseMeanCellMatrix D G hN ν hν)| ≤
      Real.sqrt (∫ a, ‖normalizedCellCoarse (squareRect N hN)
        (anchoredAugmentedCellFaceData G (squareRect N hN) a) ν hν t -
          ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) := by
  rw [← integral_normalizedCellCoarse_error_pureFlux_eq_oldScaleCurrentResidual
    D G₀ hrange₀ G hrange hN₀ hN ν hν t hts]
  exact abs_integral_normalizedCellCoarse_error_le D G hrange (squareRect N hN)
    ν hν t (pair 0 CelisoTranspose.SquareOrbit.e0) (by
      have hs : ‖pair (0 : EuclideanSpace ℝ (Fin 2)) CelisoTranspose.SquareOrbit.e0‖ ^ 2 = 1 := by
        simp [norm_pair_sq, norm_native_e0]
      nlinarith [norm_nonneg (pair (0 : EuclideanSpace ℝ (Fin 2))
        CelisoTranspose.SquareOrbit.e0)])

/-- If the current mismatch is below one, it controls the change of the
inverse-flux scale with the exact reciprocal factor. -/
theorem abs_meanCellInverseFlux_change_le
    (M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hb₀ : 0 < meanCellQQ00 M₀) (hb : 0 < meanCellQQ00 M)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc : c < 1)
    (hcurrent : |oldScaleCurrentResidual M₀ M| ≤ c) :
    |meanCellInverseFlux M - meanCellInverseFlux M₀| ≤
      meanCellInverseFlux M₀ * c / (1 - c) := by
  have hs₀ : 0 < meanCellInverseFlux M₀ := inv_pos.mpr hb₀
  have hb' : 0 < oldScaleFlux M₀ M := div_pos hb hb₀
  have hid := oldScaleFlux_inverseFlux M₀ M hb₀.ne' hb.ne'
  have hcup : oldScaleCurrentResidual M₀ M ≤ c := (le_abs_self _).trans hcurrent
  have hclow : -c ≤ oldScaleCurrentResidual M₀ M := neg_le_of_abs_le hcurrent
  have hb'low : 1 - c ≤ oldScaleFlux M₀ M := by
    unfold oldScaleCurrentResidual at hclow
    linarith
  have hden : 0 < 1 - c := by linarith
  have hEq : meanCellInverseFlux M - meanCellInverseFlux M₀ =
      -meanCellInverseFlux M₀ * oldScaleCurrentResidual M₀ M / oldScaleFlux M₀ M := by
    rw [hid]
    unfold oldScaleCurrentResidual
    field_simp [hb'.ne']
    ring
  rw [hEq, abs_div, abs_of_pos hb', abs_mul, abs_neg, abs_of_pos hs₀]
  have hdiv : meanCellInverseFlux M₀ * |oldScaleCurrentResidual M₀ M| / oldScaleFlux M₀ M ≤
      meanCellInverseFlux M₀ * c / (1 - c) := by
    apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcurrent hs₀.le) hden hb'low
  simpa only [abs_of_pos hs₀] using hdiv

/-- Evaluate a scalar four-block mean response on a diagonally scaled datum.
The mixed blocks vanish by the supplied literal `celiso` identity. -/
theorem centreResponse_smul_pair_of_celiso
    (H : FaceObservable) {μ : Measure Environment} [IsFiniteMeasure μ]
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (hint : ∀ (θ : GridOffset (squareRect N hN)) (i j : Fin 2 ⊕ Fin 2),
      Integrable (fun ω => inner ℝ (datum2Basis i)
        (observableCoarse H (squareRect N hN) ν hν θ 0 ω (datum2Basis j))) μ)
    {s d : ℝ}
    (hM : fixedPhaseMeanCellMatrix μ H hN ν hν = fixedBandCelisoDiagonal s d)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) (a b : ℝ) :
    centreResponse μ H hN ν hν (pair (a • p) (b • p)) (pair (a • p) (b • p)) =
      a ^ 2 * s * (1 + d / 2) + b ^ 2 * s⁻¹ := by
  let Q : Datum2 := pair (a • p) (b • p)
  have hquad := centreResponse_eq_fixedPhaseMeanCellMatrix_quadratic
    H hN ν hν hint Q
  rw [hM] at hquad
  have hz_inl (k : Fin 2) :
      (datum2Basis.repr Q) (Sum.inl k) = a * p.ofLp k := by
    have h := datumCoordinates_pair_inl (a • p) (b • p) k
    simpa only [datumCoordinates, Equiv.symm_apply_apply, Q,
      PiLp.smul_apply, smul_eq_mul] using h
  have hz_inr (k : Fin 2) :
      (datum2Basis.repr Q) (Sum.inr k) = b * p.ofLp k := by
    have h := datumCoordinates_pair_inr (a • p) (b • p) k
    simpa only [datumCoordinates, Equiv.symm_apply_apply, Q,
      PiLp.smul_apply, smul_eq_mul] using h
  have hnorm : (∑ k : Fin 2, p.ofLp k ^ 2) = 1 := by
    calc
      (∑ k : Fin 2, p.ofLp k ^ 2) = ‖p‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
          star_trivial]
        apply Finset.sum_congr rfl
        intro k _hk
        ring
      _ = 1 := hp
  change centreResponse μ H hN ν hν Q Q = _
  simp only [fixedBandCelisoDiagonal, hz_inl, hz_inr,
    Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
    smul_eq_mul, zero_mul, mul_zero, add_zero, zero_add] at hquad
  norm_num at hquad
  rw [hquad]
  calc
    _ = a ^ 2 * s * (1 + d / 2) * (∑ k : Fin 2, p.ofLp k ^ 2) +
        b ^ 2 * s⁻¹ * (∑ k : Fin 2, p.ofLp k ^ 2) := by
      rw [Fin.sum_univ_two]
      ring
    _ = _ := by rw [hnorm]; ring

/-- On the actual fair cumulative law, normalized dual energy is exactly the
old-scale balanced residual.  The two cutoffs and square-cell sizes are
independent, and the matrix is the fair checkerboard-phase matrix used by the
probabilistic recursion. -/
theorem integral_cumulativeNormalized_dualCellEnergy_eq_oldScaleEquatorResidual
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut₀ Ncut : ℕ) {N₀ N : ℕ} (hN₀ : 0 < N₀) (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut₀) hN₀ ν hν))⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    let G₀ := cumulativeAugmentedFaceField D hfinite Ncut₀
    let G := cumulativeAugmentedFaceField D hfinite Ncut
    let M₀ := fairPhaseMeanCellMatrix D G₀ hN₀ ν hν
    let M := fairPhaseMeanCellMatrix D G hN ν hν
    (∫ a, dualCellEnergy (squareRect N hN)
      (anchoredAugmentedCellFaceData G (squareRect N hN) a) ν hν
      (datumDiagonalScale t (pair p p)) ∂law D) = oldScaleEquatorResidual M₀ M := by
  dsimp only
  let G₀ := cumulativeAugmentedFaceField D hfinite Ncut₀
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  let M₀ := fairPhaseMeanCellMatrix D G₀ hN₀ ν hν
  let M := fairPhaseMeanCellMatrix D G hN ν hν
  let U := squareRect N hN
  let Q : Datum2 := pair p p
  have hrange₀ : ∀ σ x, (Set.range (fun ω => G₀.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite Ncut₀
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite Ncut
  have hq₀ : 0 < meanCellQQ00 M₀ := fairPhaseMeanCellMatrix_qq00_pos D G₀ hrange₀ hN₀ ν hν
  have hs₀ : 0 < meanCellInverseFlux M₀ := inv_pos.mpr hq₀
  have ht : t ≠ 0 := by
    intro ht
    subst t
    norm_num at hts
    have hpós : 0 < (meanCellInverseFlux M₀)⁻¹ := inv_pos.mpr hs₀
    linarith
  have hscale : (t⁻¹) ^ 2 = meanCellInverseFlux M₀ := by
    calc
      (t⁻¹) ^ 2 = (t ^ 2)⁻¹ := inv_pow t 2
      _ = ((meanCellInverseFlux M₀)⁻¹)⁻¹ := by rw [hts]
      _ = meanCellInverseFlux M₀ := inv_inv _
  have hEint : Integrable (fun a => dualCellEnergy U
      (anchoredAugmentedCellFaceData G U a) ν hν (datumDiagonalScale t Q)) (law D) := by
    exact integrable_anchoredAugmentedCellFaceData_ofFiniteRange D G hrange U
      (fun g => dualCellEnergy U g ν hν (datumDiagonalScale t Q))
  have hphase (σ : Phase) :
      centreResponse D.π (fixedPhaseObservable G σ) hN ν hν
        (datumDiagonalScale t Q) (datumDiagonalScale t Q) =
      t ^ 2 * meanCellPP00 (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hN ν hν) +
        (t⁻¹) ^ 2 * meanCellQQ00 (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hN ν hν) := by
    let Mσ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hN ν hν
    let sσ := meanCellInverseFlux Mσ
    let dσ := meanCellDefect Mσ
    have hM : fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G σ) hN ν hν =
        fixedBandCelisoDiagonal sσ dσ := by
      exact (cumulativeNormalizedMeanCellMatrix_celiso_fixedPhase
        D hfinite hreflect htrans hrev Ncut σ hN ν hν).2.2.2
    have hform := centreResponse_smul_pair_of_celiso (fixedPhaseObservable G σ)
      hN ν hν (fun θ i j => integrable_cumulativeNormalized_observableCoarse_entry
        D hfinite Ncut σ U θ 0 ν hν i j) hM p hp t t⁻¹
    have hpp : meanCellPP00 Mσ = sσ * (1 + dσ / 2) := by
      change meanCellPP00 (fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G σ) hN ν hν) = _
      rw [hM]
      simp [meanCellPP00, fixedBandCelisoDiagonal]
    have hqq : meanCellQQ00 Mσ = (sσ)⁻¹ := by
      change meanCellQQ00 (fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G σ) hN ν hν) = _
      rw [hM]
      simp [meanCellQQ00, fixedBandCelisoDiagonal]
    change centreResponse D.π (fixedPhaseObservable G σ) hN ν hν
      (datumDiagonalScale t Q) (datumDiagonalScale t Q) = _
    rw [show datumDiagonalScale t Q = pair (t • p) (t⁻¹ • p) from rfl]
    rw [hform, hpp, hqq]
    ring
  have hsum : (∫ a, dualCellEnergy U (anchoredAugmentedCellFaceData G U a) ν hν
      (datumDiagonalScale t Q) ∂law D) + 2 * ‖p‖ ^ 2 =
      oldScalePotential M₀ M + oldScaleFlux M₀ M := by
    calc
      (∫ a, dualCellEnergy U (anchoredAugmentedCellFaceData G U a) ν hν
        (datumDiagonalScale t Q) ∂law D) + 2 * ‖p‖ ^ 2 =
        (∫ a, dualCellEnergy U (anchoredAugmentedCellFaceData G U a) ν hν
          (datumDiagonalScale t Q) ∂law D) +
        (∫ _a : Ω, (2 * ‖p‖ ^ 2 : ℝ) ∂law D) := by simp
      _ = ∫ a, (dualCellEnergy U (anchoredAugmentedCellFaceData G U a) ν hν
          (datumDiagonalScale t Q) + 2 * ‖p‖ ^ 2) ∂law D :=
        (integral_add hEint (integrable_const (2 * ‖p‖ ^ 2))).symm
      _ = ∫ a, inner ℝ Q (normalizedCellCoarse U
          (anchoredAugmentedCellFaceData G U a) ν hν t Q) ∂law D := by
        apply integral_congr_ae
        filter_upwards [] with a
        exact dualCellEnergy_normalized_add U (anchoredAugmentedCellFaceData G U a)
          ν hν ht p
      _ = ∫ σ, centreResponse D.π (fixedPhaseObservable G σ) hN ν hν
          (datumDiagonalScale t Q) (datumDiagonalScale t Q) ∂phaseLaw := by
        exact integral_anchored_normalizedCellCoarse_quadratic D G hrange hN ν hν t Q
      _ = ∫ σ, (t ^ 2 * meanCellPP00
          (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hN ν hν) +
        (t⁻¹) ^ 2 * meanCellQQ00
          (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hN ν hν)) ∂phaseLaw := by
        apply integral_congr_ae
        filter_upwards [] with σ
        exact hphase σ
      _ = t ^ 2 * meanCellPP00 M + (t⁻¹) ^ 2 * meanCellQQ00 M := by
        have hiP : Integrable (fun σ => t ^ 2 * meanCellPP00
            (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hN ν hν)) phaseLaw :=
          Integrable.of_finite
        have hiQ : Integrable (fun σ => (t⁻¹) ^ 2 * meanCellQQ00
            (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hN ν hν)) phaseLaw :=
          Integrable.of_finite
        rw [integral_add hiP hiQ, integral_const_mul, integral_const_mul]
        have hfP : (∫ σ, meanCellPP00
            (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hN ν hν) ∂phaseLaw) =
            meanCellPP00 M := by
          simpa only [meanCellPP00, cumulativeNormalizedMeanCellMatrix, cumulativeNormalizedPhaseObservable,
            fixedPhaseMeanCellMatrix, nativeMeanCellBasis, Matrix.cons_val_zero, M] using
            (fairPhaseMeanCellMatrix_apply_phase_integral D G hN ν hν
              (Sum.inl 0) (Sum.inl 0)).symm
        have hfQ : (∫ σ, meanCellQQ00
            (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hN ν hν) ∂phaseLaw) =
            meanCellQQ00 M := by
          simpa only [meanCellQQ00, cumulativeNormalizedMeanCellMatrix, cumulativeNormalizedPhaseObservable,
            fixedPhaseMeanCellMatrix, nativeMeanCellBasis, Matrix.cons_val_zero, M] using
            (fairPhaseMeanCellMatrix_apply_phase_integral D G hN ν hν
              (Sum.inr 0) (Sum.inr 0)).symm
        rw [hfP, hfQ]
      _ = oldScalePotential M₀ M + oldScaleFlux M₀ M := by
        have hPot : t ^ 2 * meanCellPP00 M = oldScalePotential M₀ M := by
          rw [hts]
          unfold oldScalePotential meanCellInverseFlux
          rw [inv_inv]
          ring
        have hFlux : (t⁻¹) ^ 2 * meanCellQQ00 M = oldScaleFlux M₀ M := by
          rw [hscale]
          unfold oldScaleFlux meanCellInverseFlux
          field_simp [hq₀.ne']
        rw [hPot, hFlux]
  unfold oldScaleEquatorResidual at hsum ⊢
  change (∫ a, dualCellEnergy U (anchoredAugmentedCellFaceData G U a) ν hν
    (datumDiagonalScale t Q) ∂law D) = _
  rw [hp] at hsum
  linarith

/-- Changed-cell output of a genuine probabilistic nested-energy comparison.
The outer normalized error supplies the current control, the balanced-energy
identity supplies the equator control, and the exact reciprocal formula gives
the scale change.  No positivity-only or defect-only shortcut is used. -/
theorem cumulativeNormalized_changingCell_defect_and_scale_of_energy_comparison
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut₀ Ncut : ℕ) {N₀ N Ns : ℕ} (hN₀ : 0 < N₀) (hN : 0 < N) (hNs : 0 < Ns)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut₀) hN₀ ν hν))⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    {ρ θ ε η R : ℝ} (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hη : 0 ≤ η) (hR : 0 ≤ R)
    (hρθ : ρ ≤ θ / (1 + ε))
    (hcontract : (∫ a, dualCellEnergy (squareRect N hN)
      (anchoredAugmentedCellFaceData (cumulativeAugmentedFaceField D hfinite Ncut)
        (squareRect N hN) a) ν hν (datumDiagonalScale t (pair p p)) ∂law D) ≤
      ρ * (∫ a, dualCellEnergy (squareRect Ns hNs)
        (anchoredAugmentedCellFaceData (cumulativeAugmentedFaceField D hfinite Ncut)
          (squareRect Ns hNs) a) ν hν (datumDiagonalScale t (pair p p)) ∂law D) + R)
    (hinitial : (∫ a, dualCellEnergy (squareRect Ns hNs)
      (anchoredAugmentedCellFaceData (cumulativeAugmentedFaceField D hfinite Ncut)
        (squareRect Ns hNs) a) ν hν (datumDiagonalScale t (pair p p)) ∂law D) ≤
      meanCellDefect (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D hfinite Ncut₀) hN₀ ν hν) / 2 + η)
    (hOuter : (∫ a, ‖normalizedCellCoarse (squareRect N hN)
      (anchoredAugmentedCellFaceData (cumulativeAugmentedFaceField D hfinite Ncut)
        (squareRect N hN) a) ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ ε ^ 2) :
    let M₀ := fairPhaseMeanCellMatrix D (cumulativeAugmentedFaceField D hfinite Ncut₀) hN₀ ν hν
    let M := fairPhaseMeanCellMatrix D (cumulativeAugmentedFaceField D hfinite Ncut) hN ν hν
    meanCellDefect M ≤ θ * meanCellDefect M₀ + 2 * (1 + ε) * (ρ * η + R) -
        2 * (oldScaleCurrentResidual M₀ M) ^ 2 ∧
      |meanCellInverseFlux M - meanCellInverseFlux M₀| ≤
        meanCellInverseFlux M₀ * ε / (1 - ε) := by
  dsimp only
  let G₀ := cumulativeAugmentedFaceField D hfinite Ncut₀
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  let M₀ := fairPhaseMeanCellMatrix D G₀ hN₀ ν hν
  let M := fairPhaseMeanCellMatrix D G hN ν hν
  have hrange₀ : ∀ σ x, (Set.range (fun ω => G₀.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite Ncut₀
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite Ncut
  have hq₀ : 0 < meanCellQQ00 M₀ := fairPhaseMeanCellMatrix_qq00_pos D G₀ hrange₀ hN₀ ν hν
  have hq : 0 < meanCellQQ00 M := fairPhaseMeanCellMatrix_qq00_pos D G hrange hN ν hν
  have hd₀ : 0 ≤ meanCellDefect M₀ :=
    meanCellDefect_nonneg_of_one_le_pressure (one_le_fairPhaseMeanCellPressure D G₀ hrange₀ hN₀ ν hν)
  have hcur0 : |oldScaleCurrentResidual M₀ M| ≤
      Real.sqrt (∫ a, ‖normalizedCellCoarse (squareRect N hN)
        (anchoredAugmentedCellFaceData G (squareRect N hN) a) ν hν t -
          ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) :=
    abs_oldScaleCurrentResidual_le_sqrt_of_normalizedError
      D G₀ hrange₀ G hrange hN₀ hN ν hν t hts
  have hcur : |oldScaleCurrentResidual M₀ M| ≤ ε :=
    hcur0.trans ((Real.sqrt_le_sqrt hOuter).trans_eq (Real.sqrt_sq hε))
  have henergy := integral_cumulativeNormalized_dualCellEnergy_eq_oldScaleEquatorResidual
    D hfinite hreflect htrans hrev Ncut₀ Ncut hN₀ hN ν hν t hts p hp
  dsimp only at henergy
  have he : oldScaleEquatorResidual M₀ M ≤
      θ * meanCellDefect M₀ / (2 * (1 + ε)) + (ρ * η + R) := by
    have hstep : oldScaleEquatorResidual M₀ M ≤
        ρ * (meanCellDefect M₀ / 2 + η) + R := by
      rw [← henergy]
      have hm := mul_le_mul_of_nonneg_left hinitial hρ
      exact hcontract.trans (by nlinarith)
    have hden : 0 < 1 + ε := by linarith
    have hdef : ρ * (meanCellDefect M₀ / 2) ≤ θ * meanCellDefect M₀ / (2 * (1 + ε)) := by
      have hm := mul_le_mul_of_nonneg_right hρθ (div_nonneg hd₀ (by norm_num : (0 : ℝ) ≤ 2))
      calc
        ρ * (meanCellDefect M₀ / 2) ≤ (θ / (1 + ε)) * (meanCellDefect M₀ / 2) := hm
        _ = θ * meanCellDefect M₀ / (2 * (1 + ε)) := by field_simp
    exact hstep.trans (by nlinarith)
  have hdefect := meanCellDefect_le_of_equator_and_current M₀ M hq₀ hq hε hcur hθ hd₀
    (add_nonneg (mul_nonneg hρ hη) hR) he
  have hscale := abs_meanCellInverseFlux_change_le M₀ M hq₀ hq hε hε1 hcur
  exact ⟨hdefect, hscale⟩

end
end SquareIce.ComponentBandBridge.O3ChangingCellMeanMatrix
