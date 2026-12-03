/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeChangingCellFairInitialEnergy
import SquareIce.Components.O3CelstartQrateScale

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option warningAsError true

/-!
# The fair initial comparison at the manuscript short-cycle scale

The uniform fair phase/offset comparison already contains the protected gauge
identity, the corrected coherent signs, the common exceptional event and its
rough-response estimate.  This module supplies the two scale calculations
needed by `celstart`: the logarithmic source-band estimate and absorption of
the rough term into `s⁻²`.  It then packages the actual new-cutoff dual energy
at the old fair aligned datum.  No fixed-cutoff contraction or later scale
conclusion is asserted.
-/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter Set Classical

namespace SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale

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
open SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy
open SquareIce.ComponentBandBridge.O3ChangingCellMeanMatrix
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect
open SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart
open SquareIce.ComponentBandBridge.O3FiniteSetMaximum
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open InfiniteVolume.NativeO3LocalMoments
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- The protected pure-flux/source term is logarithmic once `1 ≤ log s` and
the cumulative band has width at most `κ * log s`. -/
lemma celstart_sourceTerm_le_log
    (ν s Cs b κ : ℝ) (hν : 0 < ν) (hs : 0 < s) (hCs : 0 ≤ Cs)
    (hκ : 0 ≤ κ) (hlog : 1 ≤ Real.log s)
    (hb : b ≤ (3 + (Real.log 2)⁻¹) * (1 + κ * Real.log s)) :
    4 * ν⁻¹ * s⁻¹ * ((ComponentSigns.oddDF 1 : ℝ) * Cs * b) ≤
      (4 * (ComponentSigns.oddDF 1 : ℝ) * Cs *
        (3 + (Real.log 2)⁻¹) * (1 + κ)) * (Real.log s / (ν * s)) := by
  have hB : 0 ≤ 3 + (Real.log 2)⁻¹ := by positivity
  have hwidth : 1 + κ * Real.log s ≤ (1 + κ) * Real.log s := by
    nlinarith
  have hb' : b ≤ (3 + (Real.log 2)⁻¹) * ((1 + κ) * Real.log s) :=
    hb.trans (mul_le_mul_of_nonneg_left hwidth hB)
  have hbc := mul_le_mul_of_nonneg_left hb'
    (mul_nonneg (by positivity : 0 ≤ (ComponentSigns.oddDF 1 : ℝ)) hCs)
  have hmul := mul_le_mul_of_nonneg_left hbc
    (by positivity : 0 ≤ 4 * ν⁻¹ * s⁻¹)
  calc
    4 * ν⁻¹ * s⁻¹ * ((ComponentSigns.oddDF 1 : ℝ) * Cs * b) ≤
        4 * ν⁻¹ * s⁻¹ * ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          ((3 + (Real.log 2)⁻¹) * ((1 + κ) * Real.log s))) := hmul
    _ = _ := by
      field_simp [hν.ne', hs.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- At the short-cycle ratio `r/R ≤ Cρ * s^(-a)` with `6 ≤ a*β`, the
exceptional rough response is absorbed into the `s⁻²` term. -/
lemma celstart_roughTerm_le_inv_sq
    (C s Cρ r R β a : ℝ) (hC : 0 ≤ C) (hs : 1 ≤ s) (hCρ : 0 ≤ Cρ)
    (hr : 0 ≤ r) (hR : 0 < R) (hβ : 0 < β) (ha : 6 ≤ a * β)
    (hratio : r / R ≤ Cρ * s ^ (-a)) :
    C * s * (r / R) ^ (β / 2) ≤
      C * Cρ ^ (β / 2) * (s ^ 2)⁻¹ := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hq : 0 ≤ r / R := div_nonneg hr hR.le
  have hsa : 0 ≤ s ^ (-a) := (Real.rpow_pos_of_pos hs0 _).le
  have hpow := Real.rpow_le_rpow hq hratio (by positivity : 0 ≤ β / 2)
  rw [Real.mul_rpow hCρ hsa, ← Real.rpow_mul hs0.le] at hpow
  have hexponent : 1 + -a * (β / 2) ≤ -2 := by
    nlinarith
  have hspow : s ^ (1 + -a * (β / 2)) ≤ s ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hs hexponent
  calc
    C * s * (r / R) ^ (β / 2) ≤
        C * s * (Cρ ^ (β / 2) * s ^ (-a * (β / 2))) := by
      exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hC hs0.le)
    _ = C * Cρ ^ (β / 2) * s ^ (1 + -a * (β / 2)) := by
      rw [Real.rpow_add hs0, Real.rpow_one]
      ring
    _ ≤ C * Cρ ^ (β / 2) * s ^ (-2 : ℝ) := by
      exact mul_le_mul_of_nonneg_left hspow
        (mul_nonneg hC (Real.rpow_nonneg hCρ _))
    _ = C * Cρ ^ (β / 2) * (s ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hs0.le]
      norm_num [Real.rpow_natCast]

/-- The manuscript's lower power bound for `R/r`, stated without a
reciprocal cutoff, is equivalent to the ratio bound used by the rough term. -/
lemma div_le_mul_rpow_neg_of_div_ratio_lower
    (r R s Cρ a : ℝ) (hr : 0 < r) (hR : 0 < R) (hs : 0 < s) (hCρ : 0 < Cρ)
    (hratio : Cρ⁻¹ * s ^ a ≤ R / r) :
    r / R ≤ Cρ * s ^ (-a) := by
  have hspow : 0 < s ^ a := Real.rpow_pos_of_pos hs a
  have hfactor : 0 < Cρ⁻¹ * s ^ a := mul_pos (inv_pos.mpr hCρ) hspow
  calc
    r / R = (R / r)⁻¹ := by field_simp
    _ ≤ (Cρ⁻¹ * s ^ a)⁻¹ := (inv_le_inv₀ (div_pos hR hr) hfactor).2 hratio
    _ = Cρ * s ^ (-a) := by
      rw [Real.rpow_neg hs.le]
      simp only [mul_inv_rev, inv_inv]
      ring

/-- **Fair `celstart` at the manuscript scale.**  The old scale and datum are
those of the fair two-phase mean matrix.  The hypotheses are exactly the
literal geometry/source/symmetry inputs of the uniform fair comparison, plus
its logarithmic cutoff width and the short-cycle power-ratio hypothesis.  The
conclusion controls the actual new-cutoff dual energy by the old defect and
the two manuscript error terms. -/
theorem exists_fairCelstart_dualCellEnergy_logWidth_manuscriptScale
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (L : ℝ) (hL : 0 ≤ L) {Ncut₀ Ncut : ℕ} (hMN : Ncut₀ < Ncut)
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
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hwidth : Real.log ((2 : ℝ) ^ Ncut / (2 : ℝ) ^ Ncut₀) ≤ κ * Real.log
      (meanCellInverseFlux (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
          hNcell ν (by linarith))))
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (Cρ a : ℝ) (hCρ : 0 ≤ Cρ) (ha : 6 ≤ a * E.beta)
    (hlog : 1 ≤ Real.log (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
        hNcell ν (by linarith))))
    (hratio : r / R ≤ Cρ * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
        hNcell ν (by linarith))) ^ (-a))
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
      meanCellDefect M₀ / 2 + C * (Real.log s / (ν * s) + (s ^ 2)⁻¹) := by
  classical
  dsimp only
  let hfinite := actualOddFiniteField D E hradius
  let U := squareRect Ncell hNcell
  let M₀ := fairPhaseMeanCellMatrix D
    (cumulativeAugmentedFaceField D hfinite Ncut₀) hNcell ν (by linarith)
  let s := meanCellInverseFlux M₀
  let P := datumDiagonalScale t (pair p p)
  have hν0 : 0 < ν := by linarith
  obtain ⟨hd₀, hq₀, hνs, hM₀⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D hfinite hreflect htrans hrev Ncut₀ hNcell ν hν0
  have hs0 : 0 < s := hν0.trans_le hνs
  have hs1 : 1 ≤ s := hν.trans hνs
  have hlog' : 1 ≤ Real.log s := by simpa only [s, M₀, hfinite] using hlog
  have hratio' : r / R ≤ Cρ * s ^ (-a) := by
    simpa only [s, M₀, hfinite] using hratio
  obtain ⟨C₀, hC₀, h⟩ := exists_fairCelstart_dualCellEnergy_band_uniformFourthMoment
    D E hradius hK hcross S hreflect htrans hrev L hL hMN.le hNcell ν hν t
    (by simpa only [s, M₀, hfinite] using hts) p hp
    (by simpa only [s, M₀, hfinite] using hcutM)
    (by simpa only [s, M₀, hfinite] using hcutN) Cs hCs hsource
    hr hrR hmr hnr hmR hnR hcircuit
  have h' : (∫ a, dualCellEnergy U
      (anchoredAugmentedCellFaceData
        (cumulativeAugmentedFaceField D hfinite Ncut) U a) ν hν0 P ∂law D) ≤
      meanCellDefect M₀ / 2 +
        (4 * ν⁻¹ * s⁻¹ * ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut))) +
        Real.sqrt (4 * (2 * (18 + 128 * C₀ * L ^ 2))) * s * Real.sqrt 2 *
          (r / R) ^ (E.beta / 2)) := by
    simpa only [hfinite, U, M₀, s, P] using h
  have h2M : (1 : ℝ) ≤ (2 : ℝ) ^ Ncut₀ := one_le_pow₀ (by norm_num)
  have h2MN : (2 : ℝ) ^ Ncut₀ ≤ (2 : ℝ) ^ Ncut :=
    pow_le_pow_right₀ (by norm_num) hMN.le
  have hband₀ := bandJ_le_natural_log_width h2M h2MN
  have hw : Real.log ((2 : ℝ) ^ Ncut / (2 : ℝ) ^ Ncut₀) ≤ κ * Real.log s := by
    simpa only [s, M₀, hfinite] using hwidth
  have hband : (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut) : ℝ) ≤
      (3 + (Real.log 2)⁻¹) * (1 + κ * Real.log s) := by
    apply hband₀.trans
    exact mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log ((2 : ℝ) ^ Ncut /
      (2 : ℝ) ^ Ncut₀) ≤ 1 + κ * Real.log s) (by positivity)
  have hsourceBound := celstart_sourceTerm_le_log ν s Cs
    (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut) : ℝ) κ
    hν0 hs0 hCs hκ hlog' hband
  let Crough : ℝ := Real.sqrt (4 * (2 * (18 + 128 * C₀ * L ^ 2))) * Real.sqrt 2
  have hCrough : 0 ≤ Crough := by dsimp only [Crough]; positivity
  have hrough : Real.sqrt (4 * (2 * (18 + 128 * C₀ * L ^ 2))) * s * Real.sqrt 2 *
      (r / R) ^ (E.beta / 2) ≤ Crough * Cρ ^ (E.beta / 2) * (s ^ 2)⁻¹ := by
    have hR : 0 < R := by linarith
    have hr0 : 0 ≤ r := by linarith
    have hscaled := celstart_roughTerm_le_inv_sq Crough s Cρ r R E.beta a
      hCrough hs1 hCρ hr0 hR E.beta_pos ha hratio'
    simpa only [Crough, mul_assoc, mul_left_comm, mul_comm] using hscaled
  let A : ℝ := 4 * (ComponentSigns.oddDF 1 : ℝ) * Cs *
    (3 + (Real.log 2)⁻¹) * (1 + κ)
  let B : ℝ := Crough * Cρ ^ (E.beta / 2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by
    exact mul_nonneg hCrough (Real.rpow_nonneg hCρ _)
  let x : ℝ := Real.log s / (ν * s)
  let y : ℝ := (s ^ 2)⁻¹
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hy : 0 ≤ y := by dsimp only [y]; positivity
  have hAx : A * x ≤ (A + B + 1) * x := by
    apply mul_le_mul_of_nonneg_right _ hx
    nlinarith
  have hBy : B * y ≤ (A + B + 1) * y := by
    apply mul_le_mul_of_nonneg_right _ hy
    nlinarith
  refine ⟨A + B + 1, by positivity, ?_⟩
  change (∫ a, dualCellEnergy U
    (anchoredAugmentedCellFaceData
      (cumulativeAugmentedFaceField D hfinite Ncut) U a) ν hν0 P ∂law D) ≤
    meanCellDefect M₀ / 2 + (A + B + 1) * (x + y)
  calc
    _ ≤ meanCellDefect M₀ / 2 +
        (4 * ν⁻¹ * s⁻¹ * ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut))) +
        Real.sqrt (4 * (2 * (18 + 128 * C₀ * L ^ 2))) * s * Real.sqrt 2 *
          (r / R) ^ (E.beta / 2)) := h'
    _ ≤ meanCellDefect M₀ / 2 + (A * x + B * y) := by
      exact add_le_add (le_refl _) (add_le_add (by simpa only [A, x] using hsourceBound)
        (by simpa only [B, y] using hrough))
    _ ≤ meanCellDefect M₀ / 2 + ((A + B + 1) * x + (A + B + 1) * y) := by
      exact add_le_add (le_refl _) (add_le_add hAx hBy)
    _ = _ := by ring

/-- **Selected nonempty fair short-cycle band.**  Given the actual fair old
scale and `2 < s^κ`, this chooses the new dyadic cutoff, proves its logarithmic
width and both cutoff inequalities, and applies the manuscript-scale fair
energy comparison.  The ratio hypothesis is the direct lower bound on `R/r`;
no separately assumed rough-response smallness remains. -/
theorem exists_fairCelstart_dualCellEnergy_logarithmicBand_manuscriptScale
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (M : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 1 ≤ ν) (t : ℝ)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) M)
        hNcell ν (by linarith)))⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (L : ℝ) (hL : 0 ≤ L)
    (hcutM : (M + 1 : ℝ) ≤ L * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) M)
        hNcell ν (by linarith))) ^ 2)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hlarge : 2 < (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) M)
        hNcell ν (by linarith))) ^ κ)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (Cρ a : ℝ) (hCρ : 0 < Cρ) (ha : 6 ≤ a * E.beta)
    (hlog : 1 ≤ Real.log (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) M)
        hNcell ν (by linarith))))
    (hratio : Cρ⁻¹ * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) M)
        hNcell ν (by linarith))) ^ a ≤ R / r)
    (hmr : Ncell ≤ ⌊r⌋₊) (hnr : Ncell ≤ ⌊r⌋₊)
    (hmR : Ncell ≤ ⌊R⌋₊) (hnR : Ncell ≤ ⌊R⌋₊)
    (hcircuit : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1)) :
    let hfinite := actualOddFiniteField D E hradius
    let U := squareRect Ncell hNcell
    let M₀ := fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite M) hNcell ν (by linarith)
    let s := meanCellInverseFlux M₀
    let P := datumDiagonalScale t (pair p p)
    ∃ N : ℕ, M < N ∧
      (2 : ℝ) ^ (N - M) < s ^ κ ∧ s ^ κ ≤ 2 * (2 : ℝ) ^ (N - M) ∧
      ∃ C : ℝ, 0 < C ∧
        (∫ a, dualCellEnergy U
          (anchoredAugmentedCellFaceData
            (cumulativeAugmentedFaceField D hfinite N) U a) ν (by linarith) P ∂law D) ≤
        meanCellDefect M₀ / 2 + C * (Real.log s / (ν * s) + (s ^ 2)⁻¹) := by
  classical
  dsimp only
  let hfinite := actualOddFiniteField D E hradius
  let U := squareRect Ncell hNcell
  let M₀ := fairPhaseMeanCellMatrix D
    (cumulativeAugmentedFaceField D hfinite M) hNcell ν (by linarith)
  let s := meanCellInverseFlux M₀
  let P := datumDiagonalScale t (pair p p)
  have hν0 : 0 < ν := by linarith
  obtain ⟨hd₀, hq₀, hνs, hM₀⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D hfinite hreflect htrans hrev M hNcell ν hν0
  have hs0 : 0 < s := hν0.trans_le hνs
  obtain ⟨n, hnpos, hnlow, hnhigh⟩ := exists_pos_dyadic_rpow_band
    (by simpa only [s, M₀, hfinite] using hlarge)
  let N := M + n
  have hMN : M < N := by dsimp only [N]; omega
  have hsub : N - M = n := by dsimp only [N]; omega
  have hlow : (2 : ℝ) ^ (N - M) < s ^ κ := by simpa only [hsub] using hnlow
  have hhigh : s ^ κ ≤ 2 * (2 : ℝ) ^ (N - M) := by simpa only [hsub] using hnhigh
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcutM₀ : (M + 1 : ℝ) ≤ L * s ^ 2 := by
    simpa only [s, M₀, hfinite] using hcutM
  have hnlog : (n : ℝ) * Real.log 2 ≤ κ * Real.log s := by
    have hloglt := Real.log_lt_log (by positivity : (0 : ℝ) < 2 ^ n) hnlow
    rw [Real.log_pow, Real.log_rpow hs0] at hloglt
    exact hloglt.le
  have hlogs : Real.log s ≤ s ^ 2 := by
    calc
      Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs0
      _ ≤ s ^ 2 := by nlinarith [sq_nonneg (s - 1)]
  have hnle : (n : ℝ) * Real.log 2 ≤ κ * s ^ 2 :=
    hnlog.trans (mul_le_mul_of_nonneg_left hlogs hκ)
  have hn' : (n : ℝ) ≤ (κ * s ^ 2) / Real.log 2 :=
    (le_div_iff₀ hlog2).2 hnle
  let L' : ℝ := L + κ / Real.log 2
  have hL' : 0 ≤ L' := by dsimp only [L']; positivity
  have haux : 0 ≤ (κ / Real.log 2) * s ^ 2 := by positivity
  have hcutM' : (M + 1 : ℝ) ≤ L' * s ^ 2 := by
    apply hcutM₀.trans
    dsimp only [L']
    nlinarith
  have hcutN : (N + 1 : ℝ) ≤ L' * s ^ 2 := by
    have hcast : (N + 1 : ℝ) = (M + 1 : ℝ) + (n : ℝ) := by
      dsimp only [N]
      push_cast
      ring
    rw [hcast]
    calc
      (M + 1 : ℝ) + (n : ℝ) ≤ L * s ^ 2 + (κ * s ^ 2) / Real.log 2 :=
        add_le_add hcutM₀ hn'
      _ = L' * s ^ 2 := by dsimp only [L']; ring
  have hwidth : Real.log ((2 : ℝ) ^ N / (2 : ℝ) ^ M) ≤ κ * Real.log s :=
    log_two_pow_div_two_pow_le_of_rpow_le hMN.le hs0 hlow.le
  have hratio' : r / R ≤ Cρ * s ^ (-a) := by
    apply div_le_mul_rpow_neg_of_div_ratio_lower r R s Cρ a
      (by linarith) (by linarith) hs0 hCρ
    simpa only [s, M₀, hfinite] using hratio
  obtain ⟨C, hC, h⟩ := exists_fairCelstart_dualCellEnergy_logWidth_manuscriptScale
    D E hradius hK hcross S hreflect htrans hrev L' hL' hMN hNcell
    ν hν t (by simpa only [s, M₀, hfinite] using hts) p hp
    (by simpa only [s, M₀, hfinite] using hcutM')
    (by simpa only [s, M₀, hfinite] using hcutN) κ hκ
    (by simpa only [s, M₀, hfinite] using hwidth) Cs hCs hsource hr hrR
    Cρ a hCρ.le ha (by simpa only [s, M₀, hfinite] using hlog) hratio'
    hmr hnr hmR hnR hcircuit
  refine ⟨N, hMN, by simpa only [s, M₀, hfinite] using hlow,
    by simpa only [s, M₀, hfinite] using hhigh, C, hC, ?_⟩
  simpa only [hfinite, U, M₀, s, P] using h

end
end SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale
