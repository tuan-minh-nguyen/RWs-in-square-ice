/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ChangingCellMeanMatrixClient
import SquareIce.Components.O3CelstartJointResponse

/-!
# Fair-datum initial energy for the changing-cell recursion

The changing-cutoff response estimate is applied at one common datum, namely
the datum aligned with the old fair-phase inverse-flux scale.  In particular,
no fixed-phase response is evaluated at another phase's own aligned datum.
The finite phase and offset averages then give the literal initial-energy
input of the nested changing-cell recursion, retaining the source band and
strict-circuit terms.
-/

open scoped BigOperators InnerProductSpace ENNReal Matrix ProbabilityTheory
open MeasureTheory Filter Set Classical

namespace SquareIce.ComponentBandBridge.O3ChangingCellFairInitial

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
open SquareIce.ComponentBandBridge.CumulativeSameField
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellCircuitTransport
open SquareIce.ComponentBandBridge.O3ActualInitialEnergy
open SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart
open SquareIce.ComponentBandBridge.O3ChangingCellMeanMatrix
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The normalized dual energy at any fixed cutoff is its joint fixed-phase
response, minus two, with all responses evaluated at one common datum. -/
private lemma integral_dualCellEnergy_add_two_eq_phase_jointResponse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : t ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    let U := squareRect Ncell hNcell
    let G := cumulativeAugmentedFaceField D hfinite Ncut
    let P := datumDiagonalScale t (pair p p)
    (∫ a, dualCellEnergy U (anchoredAugmentedCellFaceData G U a) ν hν P ∂law D) + 2 =
      ∫ σ, ∫ a, cumulativeCelstartJointResponse D hfinite Ncut σ U ν hν P a
        ∂D.π.prod (offsetLaw U) ∂phaseLaw := by
  classical
  dsimp only
  let U := squareRect Ncell hNcell
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  let P := datumDiagonalScale t (pair p p)
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite Ncut
  have hEint : Integrable (fun a =>
      dualCellEnergy U (anchoredAugmentedCellFaceData G U a) ν hν P) (law D) :=
    integrable_anchoredAugmentedCellFaceData_ofFiniteRange D G hrange U
      (fun g => dualCellEnergy U g ν hν P)
  have hnorm := integral_anchored_normalizedCellCoarse_quadratic
    D G hrange hNcell ν hν t (pair p p)
  calc
    (∫ a, dualCellEnergy U (anchoredAugmentedCellFaceData G U a) ν hν P ∂law D) + 2 =
        ∫ a, (dualCellEnergy U (anchoredAugmentedCellFaceData G U a) ν hν P +
          2 * ‖p‖ ^ 2) ∂law D := by
      rw [integral_add hEint (integrable_const _), integral_const]
      simp [hp]
    _ = ∫ a, inner ℝ (pair p p) (normalizedCellCoarse U
        (anchoredAugmentedCellFaceData G U a) ν hν t (pair p p)) ∂law D := by
      apply integral_congr_ae
      filter_upwards [] with a
      exact dualCellEnergy_normalized_add U (anchoredAugmentedCellFaceData G U a)
        ν hν ht p
    _ = ∫ σ, centreResponse D.π (fixedPhaseObservable G σ) hNcell ν hν P P
        ∂phaseLaw := hnorm
    _ = ∫ σ, ∫ a, cumulativeCelstartJointResponse D hfinite Ncut σ U ν hν P a
        ∂D.π.prod (offsetLaw U) ∂phaseLaw := by
      apply integral_congr_ae
      filter_upwards [] with σ
      simpa only [cumulativeCelstartJointResponse, cumulativeNativeCoarseResponse,
        fixedPhaseCellFaceData, P, U] using
        (centreResponse_fixedPhase_eq_joint G σ hNcell ν hν P)


/-- **Fair-datum `celstart` initial energy.**  The old inverse-flux scale is
formed after averaging the two phases.  Every fixed-phase estimate below uses
the same resulting datum.  The strict-circuit constant is chosen uniformly on
the finite phase/offset product; the source band and circuit factor are not
replaced by a new statistical hypothesis. -/
theorem exists_fairCelstart_dualCellEnergy_band
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (L : ℝ) (hL : 0 ≤ L) {Ncut₀ Ncut : ℕ} (hMN : Ncut₀ ≤ Ncut)
    {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 1 ≤ ν) (t : ℝ)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
        hNcell ν (by linarith)))⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hcutM : (Ncut₀ + 1 : ℝ) ≤ L * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
        hNcell ν (by linarith))) ^ 2)
    (hcutN : (Ncut + 1 : ℝ) ≤ L * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
        hNcell ν (by linarith))) ^ 2)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : Ncell ≤ ⌊r⌋₊) (hnr : Ncell ≤ ⌊r⌋₊)
    (hmR : Ncell ≤ ⌊R⌋₊) (hnR : Ncell ≤ ⌊R⌋₊)
    (hcircuit : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (Ncut₀ + 1)) :
    let hfinite := actualOddFiniteField D E hradius
    let U := squareRect Ncell hNcell
    let M₀ := fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut₀) hNcell ν (by linarith)
    let s := meanCellInverseFlux M₀
    let P := datumDiagonalScale t (pair p p)
    ∃ C : ℝ, 0 < C ∧
      (∫ a, dualCellEnergy U
        (anchoredAugmentedCellFaceData
          (cumulativeAugmentedFaceField D hfinite Ncut) U a) ν (by linarith) P ∂law D) ≤
      meanCellDefect M₀ / 2 +
        (4 * ν⁻¹ * s⁻¹ * ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut))) +
        Real.sqrt (4 * C) * s * Real.sqrt 2 * (r / R) ^ (E.beta / 2)) := by
  classical
  dsimp only
  let hfinite := actualOddFiniteField D E hradius
  let U := squareRect Ncell hNcell
  let G₀ := cumulativeAugmentedFaceField D hfinite Ncut₀
  let G₁ := cumulativeAugmentedFaceField D hfinite Ncut
  let M₀ := fairPhaseMeanCellMatrix D G₀ hNcell ν (by linarith)
  let s := meanCellInverseFlux M₀
  let P := datumDiagonalScale t (pair p p)
  let _ : NeZero U.m := ⟨U.hm.ne'⟩
  let _ : NeZero U.n := ⟨U.hn.ne'⟩
  let _ : IsProbabilityMeasure (offsetLaw U) := by
    unfold offsetLaw
    infer_instance
  let B := 4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
    ((ComponentSigns.oddDF 1 : ℝ) * Cs *
      (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut)))
  let T : ℝ → ℝ := fun C => Real.sqrt (4 * C) * s * Real.sqrt 2 *
    (r / R) ^ (E.beta / 2)
  have hν0 : 0 < ν := by linarith
  obtain ⟨hd₀, hq₀, hνs, hM₀⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D hfinite hreflect htrans hrev Ncut₀ hNcell ν hν0
  have hs : 0 < s := hν0.trans_le hνs
  have ht : t ≠ 0 := by
    intro ht
    subst t
    norm_num at hts
    have hpos : 0 < s⁻¹ := inv_pos.mpr hs
    change (0 : ℝ) = s at hts
    linarith
  have hPfst : ‖WithLp.fst P‖ ^ 2 = s⁻¹ := by
    rw [show WithLp.fst P = t • p from rfl, norm_smul, Real.norm_eq_abs,
      mul_pow, hp, mul_one, sq_abs]
    exact hts
  have hPsnd : ‖WithLp.snd P‖ ^ 2 = s := by
    rw [show WithLp.snd P = t⁻¹ • p from rfl, norm_smul, Real.norm_eq_abs,
      mul_pow, hp, mul_one, sq_abs, inv_pow]
    rw [hts, inv_inv]
  have hqSnd : ν ≤ s := hνs
  have hex (σ : Phase) (θ : GridOffset U) : ∃ C : ℝ, 0 < C ∧
      (∫ ω, cumulativeCelstartJointResponse D hfinite Ncut σ U ν hν0 P (ω, θ) -
        cumulativeCelstartJointResponse D hfinite Ncut₀ σ U ν hν0 P (ω, θ) ∂D.π) ≤
        B + T C := by
    obtain ⟨C, hC, h⟩ := exists_integral_cumulativeNativeCoarseResponse_sub_le
      D E hradius hK hcross S L hL hMN σ U θ 0 ν s hν hqSnd P
      (by simpa only [s, M₀, G₀] using hcutM)
      (by simpa only [s, M₀, G₀] using hcutN) hPfst.le hPsnd.le Cs hCs hsource
      hr hrR (by simpa only [U, squareRect] using hmr)
      (by simpa only [U, squareRect] using hnr)
      (by simpa only [U, squareRect] using hmR)
      (by simpa only [U, squareRect] using hnR) hcircuit
    exact ⟨C, hC, by simpa only [cumulativeCelstartJointResponse, B, T] using h⟩
  have hjoint (σ : Phase) : ∃ C : ℝ, 0 < C ∧
      (∫ a, cumulativeCelstartJointResponse D hfinite Ncut σ U ν hν0 P a -
        cumulativeCelstartJointResponse D hfinite Ncut₀ σ U ν hν0 P a
        ∂D.π.prod (offsetLaw U)) ≤ B + T C := by
    let c : GridOffset U → ℝ := fun θ => Classical.choose (hex σ θ)
    have hc (θ : GridOffset U) : 0 < c θ := (Classical.choose_spec (hex σ θ)).1
    have hcBound (θ : GridOffset U) := (Classical.choose_spec (hex σ θ)).2
    let C : ℝ := ∑ θ, c θ
    have hcC (θ : GridOffset U) : c θ ≤ C := by
      dsimp only [C]
      exact Finset.single_le_sum (fun i _hi => (hc i).le) (Finset.mem_univ θ)
    have hC : 0 < C := (hc 0).trans_le (hcC 0)
    have hr0 : 0 ≤ r := by linarith
    have hR0 : 0 < R := by linarith
    have hrR0 : 0 ≤ r / R := div_nonneg hr0 hR0.le
    have hpow : 0 ≤ (r / R) ^ (E.beta / 2) := Real.rpow_nonneg hrR0 _
    have hfactor : 0 ≤ s * Real.sqrt 2 * (r / R) ^ (E.beta / 2) :=
      mul_nonneg (mul_nonneg hs.le (Real.sqrt_nonneg 2)) hpow
    have htail (θ : GridOffset U) : T (c θ) ≤ T C := by
      have hsquare : Real.sqrt (4 * c θ) ≤ Real.sqrt (4 * C) :=
        Real.sqrt_le_sqrt (by linarith [hcC θ])
      simpa only [T, mul_assoc] using mul_le_mul_of_nonneg_right hsquare hfactor
    have hcBound' (θ : GridOffset U) :
        (∫ ω, cumulativeCelstartJointResponse D hfinite Ncut σ U ν hν0 P (ω, θ) -
          cumulativeCelstartJointResponse D hfinite Ncut₀ σ U ν hν0 P (ω, θ) ∂D.π) ≤
          B + T C := (hcBound θ).trans (add_le_add_right (htail θ) B)
    have hqN : Integrable (cumulativeCelstartJointResponse D hfinite Ncut σ U ν hν0 P)
        (D.π.prod (offsetLaw U)) :=
      integrable_cumulativeCelstartJointResponse D hfinite Ncut σ U ν hν0 P
    have hqM : Integrable (cumulativeCelstartJointResponse D hfinite Ncut₀ σ U ν hν0 P)
        (D.π.prod (offsetLaw U)) :=
      integrable_cumulativeCelstartJointResponse D hfinite Ncut₀ σ U ν hν0 P
    have havg : (∫ a, cumulativeCelstartJointResponse D hfinite Ncut σ U ν hν0 P a -
        cumulativeCelstartJointResponse D hfinite Ncut₀ σ U ν hν0 P a
        ∂D.π.prod (offsetLaw U)) ≤ B + T C := by
      rw [integral_prod_symm
        (fun a => cumulativeCelstartJointResponse D hfinite Ncut σ U ν hν0 P a -
          cumulativeCelstartJointResponse D hfinite Ncut₀ σ U ν hν0 P a) (hqN.sub hqM)]
      calc
        (∫ θ, ∫ ω, cumulativeCelstartJointResponse D hfinite Ncut σ U ν hν0 P (ω, θ) -
            cumulativeCelstartJointResponse D hfinite Ncut₀ σ U ν hν0 P (ω, θ)
            ∂D.π ∂offsetLaw U) ≤ ∫ _θ : GridOffset U, B + T C ∂offsetLaw U := by
          apply integral_mono (hqN.sub hqM).integral_prod_right (integrable_const _)
          intro θ
          exact hcBound' θ
        _ = B + T C := by simp
    exact ⟨C, hC, havg⟩
  let c : Phase → ℝ := fun σ => Classical.choose (hjoint σ)
  have hc (σ : Phase) : 0 < c σ := (Classical.choose_spec (hjoint σ)).1
  have hcBound (σ : Phase) := (Classical.choose_spec (hjoint σ)).2
  let C : ℝ := ∑ σ, c σ
  have hcC (σ : Phase) : c σ ≤ C := by
    dsimp only [C]
    exact Finset.single_le_sum (fun i _hi => (hc i).le) (Finset.mem_univ σ)
  have hC : 0 < C := (hc 0).trans_le (hcC 0)
  have hr0 : 0 ≤ r := by linarith
  have hR0 : 0 < R := by linarith
  have hrR0 : 0 ≤ r / R := div_nonneg hr0 hR0.le
  have hpow : 0 ≤ (r / R) ^ (E.beta / 2) := Real.rpow_nonneg hrR0 _
  have hfactor : 0 ≤ s * Real.sqrt 2 * (r / R) ^ (E.beta / 2) :=
    mul_nonneg (mul_nonneg hs.le (Real.sqrt_nonneg 2)) hpow
  have htail (σ : Phase) : T (c σ) ≤ T C := by
    have hsquare : Real.sqrt (4 * c σ) ≤ Real.sqrt (4 * C) :=
      Real.sqrt_le_sqrt (by linarith [hcC σ])
    simpa only [T, mul_assoc] using mul_le_mul_of_nonneg_right hsquare hfactor
  have hcBound' (σ : Phase) :
      (∫ a, cumulativeCelstartJointResponse D hfinite Ncut σ U ν hν0 P a -
        cumulativeCelstartJointResponse D hfinite Ncut₀ σ U ν hν0 P a
        ∂D.π.prod (offsetLaw U)) ≤ B + T C :=
    (hcBound σ).trans (add_le_add_right (htail σ) B)
  have hphase : (∫ σ, ∫ a,
      cumulativeCelstartJointResponse D hfinite Ncut σ U ν hν0 P a -
        cumulativeCelstartJointResponse D hfinite Ncut₀ σ U ν hν0 P a
        ∂D.π.prod (offsetLaw U) ∂phaseLaw) ≤ B + T C := by
    calc
      _ ≤ ∫ _σ : Phase, B + T C ∂phaseLaw := by
        apply integral_mono Integrable.of_finite (integrable_const _)
        intro σ
        exact hcBound' σ
      _ = B + T C := by simp
  have hresp₀ := integral_dualCellEnergy_add_two_eq_phase_jointResponse
    D hfinite Ncut₀ hNcell ν hν0 ht p hp
  have hresp₁ := integral_dualCellEnergy_add_two_eq_phase_jointResponse
    D hfinite Ncut hNcell ν hν0 ht p hp
  dsimp only at hresp₀ hresp₁
  have hdiff : (∫ σ, ∫ a,
      cumulativeCelstartJointResponse D hfinite Ncut σ U ν hν0 P a -
        cumulativeCelstartJointResponse D hfinite Ncut₀ σ U ν hν0 P a
        ∂D.π.prod (offsetLaw U) ∂phaseLaw) =
      (∫ a, dualCellEnergy U (anchoredAugmentedCellFaceData G₁ U a) ν hν0 P ∂law D) -
        ∫ a, dualCellEnergy U (anchoredAugmentedCellFaceData G₀ U a) ν hν0 P ∂law D := by
    calc
      _ = (∫ σ, ∫ a, cumulativeCelstartJointResponse D hfinite Ncut σ U ν hν0 P a
          ∂D.π.prod (offsetLaw U) ∂phaseLaw) -
        ∫ σ, ∫ a, cumulativeCelstartJointResponse D hfinite Ncut₀ σ U ν hν0 P a
          ∂D.π.prod (offsetLaw U) ∂phaseLaw := by
        rw [← integral_sub Integrable.of_finite Integrable.of_finite]
        apply integral_congr_ae
        filter_upwards [] with σ
        exact integral_sub
          (integrable_cumulativeCelstartJointResponse D hfinite Ncut σ U ν hν0 P)
          (integrable_cumulativeCelstartJointResponse D hfinite Ncut₀ σ U ν hν0 P)
      _ = _ := by linarith
  have hold := integral_cumulativeNormalized_dualCellEnergy_eq_oldScaleEquatorResidual
    D hfinite hreflect htrans hrev Ncut₀ Ncut₀ hNcell hNcell ν hν0 t hts p hp
  dsimp only at hold
  have hsame : oldScaleEquatorResidual M₀ M₀ = meanCellDefect M₀ / 2 := by
    unfold oldScaleEquatorResidual oldScalePotential oldScaleFlux
    unfold meanCellDefect meanCellPressure
    rw [div_self hq₀.ne']
    ring
  have hE₀ : (∫ a, dualCellEnergy U (anchoredAugmentedCellFaceData G₀ U a)
      ν hν0 P ∂law D) = meanCellDefect M₀ / 2 := by
    exact hold.trans hsame
  refine ⟨C, hC, ?_⟩
  rw [hdiff, hE₀] at hphase
  simp only [B, T, hPfst] at hphase
  dsimp only [P, U, G₁, M₀, s] at hphase ⊢
  linarith

end

end SquareIce.ComponentBandBridge.O3ChangingCellFairInitial
