/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.O3CelstartQrateScale

/-!
# The actual new-cutoff response at the old `celstart` datum

The fixed-offset changing-cutoff estimate is integrated over the independent
cell offset and added to the exact old fixed-phase `celiso` evaluation.  The
finite offset space lets us choose one strict-circuit constant uniformly over
all offsets.  The conclusion concerns the actual new-cutoff response, rather
than only its increment or a dyadic scale calculation.
-/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter Set Classical

namespace SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart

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
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

set_option maxHeartbeats 800000
set_option warningAsError true
set_option autoImplicit false

noncomputable section

/-- The fixed-phase native coarse response viewed on the environment-offset
product.  This is definitionally the integrand in the old-cell evaluation. -/
def cumulativeCelstartJointResponse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Environment × GridOffset U → ℝ := fun a =>
  cumulativeNativeCoarseResponse D hfinite N σ U a.2 0 ν hν P a.1

/-- Finite local range gives joint integrability, not merely integrability at
each fixed offset. -/
theorem integrable_cumulativeCelstartJointResponse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Integrable (cumulativeCelstartJointResponse D hfinite N σ U ν hν P)
      (D.π.prod (offsetLaw U)) := by
  let _ : NeZero U.m := ⟨U.hm.ne'⟩
  let _ : NeZero U.n := ⟨U.hn.ne'⟩
  let _ : IsProbabilityMeasure (offsetLaw U) := by
    unfold offsetLaw
    infer_instance
  let G := cumulativeAugmentedFaceField D hfinite N
  let hrange := cumulativeNormalized_finiteRange D hfinite N
  let A := phaseJointCellDataMapOfFiniteRange G hrange σ U 0
  exact A.integrable_comp (fun g =>
    inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))

/-- **New-cutoff `celstart` response.**  The independent-offset average of the
actual new-cutoff response at the old aligned datum is at most the exact old
response `2 + d/2` plus the logarithmic source budget and the strict-circuit
term.  All geometric, source, symmetry and cutoff hypotheses are unchanged
from the fixed-offset increment theorem. -/
theorem exists_celstart_jointResponse_logWidth
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (L : ℝ) (hL : 0 ≤ L) {M N : ℕ} (hMN : M < N) (σ : Phase)
    {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 1 ≤ ν) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hcutM : (M + 1 : ℝ) ≤ L * (cumulativeCelstartScale D
      (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)) ^ 2)
    (hcutN : (N + 1 : ℝ) ≤ L * (cumulativeCelstartScale D
      (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)) ^ 2)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hwidth : Real.log ((2 : ℝ) ^ N / (2 : ℝ) ^ M) ≤ κ * Real.log
      (cumulativeCelstartScale D (actualOddFiniteField D E hradius) M σ
        hNcell ν (by linarith)))
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : Ncell ≤ ⌊r⌋₊) (hnr : Ncell ≤ ⌊r⌋₊)
    (hmR : Ncell ≤ ⌊R⌋₊) (hnR : Ncell ≤ ⌊R⌋₊)
    (hcircuit : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1)) :
    ∃ C : ℝ, 0 < C ∧
      (∫ a, cumulativeCelstartJointResponse D (actualOddFiniteField D E hradius)
          N σ (squareRect Ncell hNcell) ν (by linarith)
          (cumulativeCelstartDatum D (actualOddFiniteField D E hradius) M σ
            hNcell ν (by linarith) p) a
        ∂D.π.prod (offsetLaw (squareRect Ncell hNcell))) ≤
        2 + meanCellDefect (cumulativeNormalizedMeanCellMatrix D
          (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)) / 2 +
        (4 * ν⁻¹ * (cumulativeCelstartScale D (actualOddFiniteField D E hradius)
          M σ hNcell ν (by linarith))⁻¹ *
          ((ComponentSigns.oddDF 1 : ℝ) * Cs * (3 + (Real.log 2)⁻¹) *
            (1 + κ * Real.log (cumulativeCelstartScale D
              (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)))) +
        Real.sqrt (4 * C) * (cumulativeCelstartScale D
          (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)) *
          Real.sqrt 2 * (r / R) ^ (E.beta / 2)) := by
  classical
  let hfinite := actualOddFiniteField D E hradius
  let U := squareRect Ncell hNcell
  let _ : NeZero U.m := ⟨U.hm.ne'⟩
  let _ : NeZero U.n := ⟨U.hn.ne'⟩
  let _ : IsProbabilityMeasure (offsetLaw U) := by
    unfold offsetLaw
    infer_instance
  let s := cumulativeCelstartScale D hfinite M σ hNcell ν (by linarith)
  let P := cumulativeCelstartDatum D hfinite M σ hNcell ν (by linarith) p
  let B := 4 * ν⁻¹ * s⁻¹ * ((ComponentSigns.oddDF 1 : ℝ) * Cs *
    (3 + (Real.log 2)⁻¹) * (1 + κ * Real.log s))
  have hν0 : 0 < ν := by linarith
  have hmat := cumulativeNormalizedMeanCellMatrix_celiso_fixedPhase
    D hfinite hreflect htrans hrev M σ hNcell ν hν0
  have hνs : ν ≤ s := hmat.2.2.1
  have hs : 0 < s := hν0.trans_le hνs
  have hold := integral_cumulativeNormalized_celstartDatum_oldResponse
    D hfinite hreflect htrans hrev M σ hNcell ν hν0 p hp
  have hold' : (∫ a, cumulativeCelstartJointResponse D hfinite M σ U ν hν0 P a
      ∂D.π.prod (offsetLaw U)) =
      2 + meanCellDefect (cumulativeNormalizedMeanCellMatrix D hfinite M σ
        hNcell ν hν0) / 2 := by
    simpa only [cumulativeCelstartJointResponse, cumulativeNativeCoarseResponse,
      fixedPhaseCellFaceData, cumulativeCelstartDatum, cumulativeCelstartScale,
      P, s, U] using hold
  have hex (θ : GridOffset U) : ∃ C : ℝ, 0 < C ∧
      (∫ ω, cumulativeCelstartJointResponse D hfinite N σ U ν hν0 P (ω, θ) -
        cumulativeCelstartJointResponse D hfinite M σ U ν hν0 P (ω, θ) ∂D.π) ≤
        B + Real.sqrt (4 * C) * s * Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by
    obtain ⟨C, hC, h⟩ := exists_celstart_fixedOffset_logWidth
      D E hradius hK hcross S hreflect htrans hrev L hL hMN σ hNcell θ 0
      ν hν p hp hcutM hcutN κ hκ hwidth Cs hCs hsource hr hrR hmr hnr hmR hnR
      hcircuit
    exact ⟨C, hC, by simpa only [cumulativeCelstartJointResponse, B, P, s, U] using h⟩
  let c : GridOffset U → ℝ := fun θ => Classical.choose (hex θ)
  have hc (θ : GridOffset U) : 0 < c θ := (Classical.choose_spec (hex θ)).1
  have hcBound (θ : GridOffset U) :=
    (Classical.choose_spec (hex θ)).2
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
  have htail (θ : GridOffset U) :
      Real.sqrt (4 * c θ) * s * Real.sqrt 2 * (r / R) ^ (E.beta / 2) ≤
        Real.sqrt (4 * C) * s * Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by
    have hsquare : Real.sqrt (4 * c θ) ≤ Real.sqrt (4 * C) :=
      Real.sqrt_le_sqrt (by linarith [hcC θ])
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsquare hfactor
  have hcBound' (θ : GridOffset U) :
      (∫ ω, cumulativeCelstartJointResponse D hfinite N σ U ν hν0 P (ω, θ) -
        cumulativeCelstartJointResponse D hfinite M σ U ν hν0 P (ω, θ) ∂D.π) ≤
        B + Real.sqrt (4 * C) * s * Real.sqrt 2 * (r / R) ^ (E.beta / 2) :=
    (hcBound θ).trans (add_le_add_right (htail θ) B)
  have hqN : Integrable (cumulativeCelstartJointResponse D hfinite N σ U ν hν0 P)
      (D.π.prod (offsetLaw U)) :=
    integrable_cumulativeCelstartJointResponse D hfinite N σ U ν hν0 P
  have hqM : Integrable (cumulativeCelstartJointResponse D hfinite M σ U ν hν0 P)
      (D.π.prod (offsetLaw U)) :=
    integrable_cumulativeCelstartJointResponse D hfinite M σ U ν hν0 P
  have hjoint : (∫ a, cumulativeCelstartJointResponse D hfinite N σ U ν hν0 P a -
      cumulativeCelstartJointResponse D hfinite M σ U ν hν0 P a
      ∂D.π.prod (offsetLaw U)) ≤
      B + Real.sqrt (4 * C) * s * Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by
    rw [integral_prod_symm
      (fun a => cumulativeCelstartJointResponse D hfinite N σ U ν hν0 P a -
        cumulativeCelstartJointResponse D hfinite M σ U ν hν0 P a) (hqN.sub hqM)]
    calc
      (∫ θ, ∫ ω, cumulativeCelstartJointResponse D hfinite N σ U ν hν0 P (ω, θ) -
          cumulativeCelstartJointResponse D hfinite M σ U ν hν0 P (ω, θ)
          ∂D.π ∂offsetLaw U) ≤
          ∫ _θ : GridOffset U, B + Real.sqrt (4 * C) * s * Real.sqrt 2 *
            (r / R) ^ (E.beta / 2) ∂offsetLaw U := by
        apply integral_mono (hqN.sub hqM).integral_prod_right (integrable_const _)
        intro θ
        exact hcBound' θ
      _ = B + Real.sqrt (4 * C) * s * Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by
        simp
  rw [integral_sub hqN hqM, hold'] at hjoint
  refine ⟨C, hC, ?_⟩
  dsimp only [B, P, s, U] at hjoint ⊢
  linarith

/-- The explicit unit-dyadic client of the joint new-cutoff response bound. -/
theorem exists_celstart_jointResponse_unitDyadic
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (M : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 2 ≤ ν) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : Ncell ≤ ⌊r⌋₊) (hnr : Ncell ≤ ⌊r⌋₊)
    (hmR : Ncell ≤ ⌊R⌋₊) (hnR : Ncell ≤ ⌊R⌋₊)
    (hcircuit : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1)) :
    ∃ C : ℝ, 0 < C ∧
      (∫ a, cumulativeCelstartJointResponse D (actualOddFiniteField D E hradius)
          (M + 1) σ (squareRect Ncell hNcell) ν (by linarith)
          (cumulativeCelstartDatum D (actualOddFiniteField D E hradius) M σ
            hNcell ν (by linarith) p) a
        ∂D.π.prod (offsetLaw (squareRect Ncell hNcell))) ≤
        2 + meanCellDefect (cumulativeNormalizedMeanCellMatrix D
          (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)) / 2 +
        (4 * ν⁻¹ * (cumulativeCelstartScale D (actualOddFiniteField D E hradius)
          M σ hNcell ν (by linarith))⁻¹ *
          ((ComponentSigns.oddDF 1 : ℝ) * Cs * (3 + (Real.log 2)⁻¹) *
            (1 + Real.log (cumulativeCelstartScale D
              (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)))) +
        Real.sqrt (4 * C) * (cumulativeCelstartScale D
          (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)) *
          Real.sqrt 2 * (r / R) ^ (E.beta / 2)) := by
  let hfinite := actualOddFiniteField D E hradius
  let s := cumulativeCelstartScale D hfinite M σ hNcell ν (by linarith)
  have hν0 : 0 < ν := by linarith
  have hmat := cumulativeNormalizedMeanCellMatrix_celiso_fixedPhase
    D hfinite hreflect htrans hrev M σ hNcell ν hν0
  have hνs : ν ≤ s := hmat.2.2.1
  have hs1 : 1 ≤ s := (by linarith : 1 ≤ ν).trans hνs
  have hs2 : 2 ≤ s := hν.trans hνs
  have hspow : 1 ≤ s ^ 2 := one_le_pow₀ hs1
  have hbound : (M : ℝ) + 2 ≤ ((M : ℝ) + 2) * s ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hspow
      (show 0 ≤ (M : ℝ) + 2 by positivity)
    nlinarith
  have hcutM : (M + 1 : ℝ) ≤ ((M : ℝ) + 2) * s ^ 2 := by
    linarith
  have hcutN : ((M + 1 : ℕ) + 1 : ℝ) ≤ ((M : ℝ) + 2) * s ^ 2 := by
    push_cast
    nlinarith [hbound]
  have hwidth : Real.log ((2 : ℝ) ^ (M + 1) / (2 : ℝ) ^ M) ≤
      1 * Real.log s := log_unitDyadicRatio_le_log hs2 M
  obtain ⟨C, hC, h⟩ := exists_celstart_jointResponse_logWidth
    D E hradius hK hcross S hreflect htrans hrev ((M : ℝ) + 2) (by positivity)
    (N := M + 1) (Nat.lt_succ_self M) σ hNcell ν (by linarith) p hp
    (by simpa only [s] using hcutM) (by simpa only [s] using hcutN)
    1 (by norm_num) (by simpa only [s] using hwidth) Cs hCs hsource hr hrR
    hmr hnr hmR hnR hcircuit
  refine ⟨C, hC, ?_⟩
  simpa only [one_mul, s] using h

end

end SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart
