/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.O3ActualInitialEnergyCelstart
import SquareIce.Analysis.O3ScaleSelection

/-!
# An explicit admissible logarithmic-width scale for `celstart`

The recovered fixed-offset `celstart` estimate has separate cutoff and
logarithmic-width hypotheses.  This module exposes the elementary power-to-log
comparison behind the latter and selects a nonempty dyadic band immediately
below an admissible real power `s^κ`.  The selected band has a two-sided power
bracket with loss exactly two, hence logarithmic width `κ * log s + O(1)`.
Both the selected-band and unit-band clients use the actual old-cell scale `s`
and prove their cutoff and width hypotheses.  The strict signed-circuit
correction is unchanged.

These finite-band clients are not the full `celshort` scale jump, `celall`, or
`qrate`.  The large-scale threshold, geometric, source, strict-circuit, and
reflection hypotheses remain explicit; no analytic model estimate is inferred
from the scale arithmetic.
-/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter Set Classical

namespace SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CumulativeFixedPhaseCeliso
open SquareIce.ComponentBandBridge.CumulativeSameField
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellCircuitTransport
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open SquareIce.Analysis.CutoffComparison
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

set_option maxHeartbeats 800000
set_option warningAsError true
set_option autoImplicit false

noncomputable section

/-- Exact logarithm of a ratio of two real dyadic scales. -/
theorem log_two_pow_div_two_pow (M N : ℕ) :
    Real.log ((2 : ℝ) ^ N / (2 : ℝ) ^ M) =
      ((N : ℝ) - (M : ℝ)) * Real.log 2 := by
  rw [Real.log_div (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
    Real.log_pow, Real.log_pow]
  ring

/-- The power comparison which implies a logarithmic-width comparison.
The right-hand power is `Real.rpow`, since `κ` is real. -/
theorem log_two_pow_div_two_pow_le_of_rpow_le {M N : ℕ} (hMN : M ≤ N)
    {s κ : ℝ} (hs : 0 < s) (hscale : (2 : ℝ) ^ (N - M) ≤ s ^ κ) :
    Real.log ((2 : ℝ) ^ N / (2 : ℝ) ^ M) ≤ κ * Real.log s := by
  have hratio : (2 : ℝ) ^ N / (2 : ℝ) ^ M = (2 : ℝ) ^ (N - M) := by
    calc
      (2 : ℝ) ^ N / (2 : ℝ) ^ M =
          ((2 : ℝ) ^ M * (2 : ℝ) ^ (N - M)) / (2 : ℝ) ^ M := by
        rw [← pow_add, Nat.add_sub_of_le hMN]
      _ = (2 : ℝ) ^ (N - M) := by
        field_simp
  rw [hratio]
  exact (Real.log_le_log (by positivity) hscale).trans_eq (Real.log_rpow hs κ)

/-- The reverse half of the selected-band bracket loses exactly one `log 2`. -/
theorem rpow_log_sub_log_two_le_log_two_pow_div {M N : ℕ} (hMN : M ≤ N)
    {s κ : ℝ} (hs : 0 < s) (hscale : s ^ κ ≤ 2 * (2 : ℝ) ^ (N - M)) :
    κ * Real.log s - Real.log 2 ≤ Real.log ((2 : ℝ) ^ N / (2 : ℝ) ^ M) := by
  have hratio : (2 : ℝ) ^ N / (2 : ℝ) ^ M = (2 : ℝ) ^ (N - M) := by
    calc
      (2 : ℝ) ^ N / (2 : ℝ) ^ M =
          ((2 : ℝ) ^ M * (2 : ℝ) ^ (N - M)) / (2 : ℝ) ^ M := by
        rw [← pow_add, Nat.add_sub_of_le hMN]
      _ = (2 : ℝ) ^ (N - M) := by
        field_simp
  rw [hratio, Real.log_pow]
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hs κ) hscale
  rw [Real.log_rpow hs κ, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
    (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), Real.log_pow] at hlog
  linarith

/-- The unit dyadic ratio has logarithm exactly `log 2`. -/
theorem log_unitDyadicRatio (M : ℕ) :
    Real.log ((2 : ℝ) ^ (M + 1) / (2 : ℝ) ^ M) = Real.log 2 := by
  rw [log_two_pow_div_two_pow]
  push_cast
  ring

/-- At actual old scale at least two, a unit dyadic band has logarithmic
width at most `log s`, with width constant one. -/
theorem log_unitDyadicRatio_le_log {s : ℝ} (hs : 2 ≤ s) (M : ℕ) :
    Real.log ((2 : ℝ) ^ (M + 1) / (2 : ℝ) ^ M) ≤ 1 * Real.log s := by
  rw [log_unitDyadicRatio, one_mul]
  exact Real.log_le_log (by norm_num) hs

/-- Exact dyadic rounding immediately below a real power, with a nonempty
exponent.  The normalization is the natural one for logarithmic-width bands:
the chosen power is strictly below `s^κ` and at least half of it. -/
theorem exists_pos_dyadic_rpow_band {s κ : ℝ}
    (hlarge : 2 < s ^ κ) :
    ∃ n : ℕ, 0 < n ∧ (2 : ℝ) ^ n < s ^ κ ∧ s ^ κ ≤ 2 * (2 : ℝ) ^ n := by
  have hx : 1 ≤ s ^ κ / 2 := by linarith
  obtain ⟨n, hn, hn'⟩ := exists_power_rounding (b := (2 : ℝ))
    (x := s ^ κ / 2) (by norm_num) hx
  have hn0 : n ≠ 0 := by
    intro hzero
    subst n
    simp only [pow_zero] at hn
    linarith
  refine ⟨n, Nat.pos_of_ne_zero hn0, ?_, ?_⟩
  · linarith
  · linarith

/-- **A realizable, nonempty fixed-offset `celstart` band.**  Set
`N = M + 1`, `L = M + 2`, and `κ = 1`.  The assumption `2 ≤ ν` and the proved
bound `ν ≤ cumulativeCelstartScale` give both the logarithmic-width condition
and `1 ≤ s`; the latter proves the two cutoff inequalities from the explicit
choice of `L`.  Thus neither condition is retained as a premise.  The strict
circuit error and all of its inputs are exactly those of the recovered
`exists_celstart_fixedOffset_logWidth` theorem. -/
theorem exists_celstart_fixedOffset_logWidth_qrateCompatible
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
    (θ : GridOffset (squareRect Ncell hNcell)) (x : Lattice)
    (ν : ℝ) (hν : 2 ≤ ν) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : Ncell ≤ ⌊r⌋₊) (hnr : Ncell ≤ ⌊r⌋₊)
    (hmR : Ncell ≤ ⌊R⌋₊) (hnR : Ncell ≤ ⌊R⌋₊)
    (hcircuit : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1)) :
    ∃ C : ℝ, 0 < C ∧
      (∫ ω, cumulativeNativeCoarseResponse D (actualOddFiniteField D E hradius)
          (M + 1) σ (squareRect Ncell hNcell) θ x ν (by linarith)
          (cumulativeCelstartDatum D (actualOddFiniteField D E hradius) M σ
            hNcell ν (by linarith) p) ω -
        cumulativeNativeCoarseResponse D (actualOddFiniteField D E hradius)
          M σ (squareRect Ncell hNcell) θ x ν (by linarith)
          (cumulativeCelstartDatum D (actualOddFiniteField D E hradius) M σ
            hNcell ν (by linarith) p) ω ∂D.π) ≤
        4 * ν⁻¹ * (cumulativeCelstartScale D (actualOddFiniteField D E hradius)
          M σ hNcell ν (by linarith))⁻¹ *
          ((ComponentSigns.oddDF 1 : ℝ) * Cs * (3 + (Real.log 2)⁻¹) *
            (1 + Real.log (cumulativeCelstartScale D
              (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)))) +
        Real.sqrt (4 * C) * (cumulativeCelstartScale D
          (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)) *
          Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by
  classical
  let hfinite := actualOddFiniteField D E hradius
  let s := cumulativeCelstartScale D hfinite M σ hNcell ν (by linarith)
  have hmat := cumulativeNormalizedMeanCellMatrix_celiso_fixedPhase
    D hfinite hreflect htrans hrev M σ hNcell ν (by linarith)
  have hνs : ν ≤ s := hmat.2.2.1
  have hs1 : 1 ≤ s := (by linarith : 1 ≤ ν).trans hνs
  have hs2 : 2 ≤ s := hν.trans hνs
  have hspow : 1 ≤ s ^ 2 := one_le_pow₀ hs1
  have hL : (0 : ℝ) ≤ (M : ℝ) + 2 := by positivity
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
  obtain ⟨C, hC, h⟩ := exists_celstart_fixedOffset_logWidth
    D E hradius hK hcross S hreflect htrans hrev ((M : ℝ) + 2) hL
    (M := M) (N := M + 1) (Nat.lt_succ_self M) σ hNcell θ x ν
    (by linarith) p hp
    (by simpa only [s] using hcutM) (by simpa only [s] using hcutN)
    1 (by norm_num) (by simpa only [s] using hwidth)
    Cs hCs hsource hr hrR hmr hnr hmR hnR hcircuit
  refine ⟨C, hC, ?_⟩
  simpa only [one_mul, s] using h

/-- **A selected full logarithmic-width changing-cell increment.**  Given only
the large-scale condition `2 < s^κ`, this selects a nonempty dyadic band whose
power is strictly below `s^κ` and at least half of it.  It discharges both
cutoff hypotheses and the logarithmic-width hypothesis of the recovered
`celstart` theorem.  The selected ratio is part of the conclusion; no band is
empty and no desired logarithmic estimate is a premise. -/
theorem exists_celstart_fixedOffset_logarithmicBand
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
    (θ : GridOffset (squareRect Ncell hNcell)) (x : Lattice)
    (ν : ℝ) (hν : 1 ≤ ν) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hlarge : 2 < (cumulativeCelstartScale D (actualOddFiniteField D E hradius)
      M σ hNcell ν (by linarith)) ^ κ)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : Ncell ≤ ⌊r⌋₊) (hnr : Ncell ≤ ⌊r⌋₊)
    (hmR : Ncell ≤ ⌊R⌋₊) (hnR : Ncell ≤ ⌊R⌋₊)
    (hcircuit : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1)) :
    ∃ N : ℕ, M < N ∧
      (2 : ℝ) ^ (N - M) < (cumulativeCelstartScale D
        (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)) ^ κ ∧
      (cumulativeCelstartScale D (actualOddFiniteField D E hradius)
        M σ hNcell ν (by linarith)) ^ κ ≤ 2 * (2 : ℝ) ^ (N - M) ∧
      ∃ C : ℝ, 0 < C ∧
        (∫ ω, cumulativeNativeCoarseResponse D (actualOddFiniteField D E hradius)
            N σ (squareRect Ncell hNcell) θ x ν (by linarith)
            (cumulativeCelstartDatum D (actualOddFiniteField D E hradius) M σ
              hNcell ν (by linarith) p) ω -
          cumulativeNativeCoarseResponse D (actualOddFiniteField D E hradius)
            M σ (squareRect Ncell hNcell) θ x ν (by linarith)
            (cumulativeCelstartDatum D (actualOddFiniteField D E hradius) M σ
              hNcell ν (by linarith) p) ω ∂D.π) ≤
          4 * ν⁻¹ * (cumulativeCelstartScale D (actualOddFiniteField D E hradius)
            M σ hNcell ν (by linarith))⁻¹ *
            ((ComponentSigns.oddDF 1 : ℝ) * Cs * (3 + (Real.log 2)⁻¹) *
              (1 + κ * Real.log (cumulativeCelstartScale D
                (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)))) +
          Real.sqrt (4 * C) * (cumulativeCelstartScale D
            (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)) *
            Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by
  classical
  let hfinite := actualOddFiniteField D E hradius
  let s := cumulativeCelstartScale D hfinite M σ hNcell ν (by linarith)
  have hmat := cumulativeNormalizedMeanCellMatrix_celiso_fixedPhase
    D hfinite hreflect htrans hrev M σ hNcell ν (by linarith)
  have hνs : ν ≤ s := hmat.2.2.1
  have hs0 : 0 < s := (by linarith : 0 < ν).trans_le hνs
  have hs1 : 1 ≤ s := hν.trans hνs
  have hspow : 1 ≤ s ^ 2 := one_le_pow₀ hs1
  obtain ⟨n, hnpos, hnlow, hnhigh⟩ := exists_pos_dyadic_rpow_band
    (by simpa only [s] using hlarge)
  let N := M + n
  have hMN : M < N := by
    dsimp only [N]
    omega
  have hsub : N - M = n := by
    dsimp only [N]
    omega
  have hlow : (2 : ℝ) ^ (N - M) < s ^ κ := by
    simpa only [hsub] using hnlow
  have hhigh : s ^ κ ≤ 2 * (2 : ℝ) ^ (N - M) := by
    simpa only [hsub] using hnhigh
  have hL : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hbound : (N : ℝ) + 1 ≤ ((N : ℝ) + 1) * s ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hspow
      (show 0 ≤ (N : ℝ) + 1 by positivity)
    nlinarith
  have hMNreal : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN.le
  have hcutM : (M + 1 : ℝ) ≤ ((N : ℝ) + 1) * s ^ 2 := by
    linarith
  have hcutN : (N + 1 : ℝ) ≤ ((N : ℝ) + 1) * s ^ 2 := hbound
  have hwidth : Real.log ((2 : ℝ) ^ N / (2 : ℝ) ^ M) ≤ κ * Real.log s :=
    log_two_pow_div_two_pow_le_of_rpow_le hMN.le hs0 hlow.le
  obtain ⟨C, hC, h⟩ := exists_celstart_fixedOffset_logWidth
    D E hradius hK hcross S hreflect htrans hrev ((N : ℝ) + 1) hL
    (M := M) (N := N) hMN σ hNcell θ x ν hν p hp
    (by simpa only [s] using hcutM) (by simpa only [s] using hcutN)
    κ hκ (by simpa only [s] using hwidth)
    Cs hCs hsource hr hrR hmr hnr hmR hnR hcircuit
  exact ⟨N, hMN, by simpa only [s] using hlow, by simpa only [s] using hhigh,
    C, hC, by simpa only [s] using h⟩

end

end SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart
