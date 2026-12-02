/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.O3CelstartJointResponse

/-!
# A finite changing-datum iteration of the joint `celstart` response

The unit-dyadic joint response estimate is iterated over a nonempty finite
initial segment.  At step `k`, the response has cutoff `M + k + 1` and is
paired with the exact old datum at `M + k`.  Thus the old scale, normalized
mean-cell defect, logarithmic source budget and strict-circuit term all change
with the step.  One positive strict-circuit constant is chosen uniformly for
the whole finite iteration by summing the stepwise constants.

This is an aggregate of successive new-cutoff responses at their respective
old data.  It does not compare two different data at one cutoff, telescope the
responses themselves, or assert smallness of the summed budgets.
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

/-- The old-cell scale used at step `k` of the unit-dyadic iteration. -/
def cumulativeCelstartStepScale
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) (k : ℕ) : ℝ :=
  cumulativeCelstartScale D hfinite (M + k) σ hNcell ν hν

/-- The actual new-cutoff response at step `k`, evaluated at the exact old
aligned datum from cutoff `M + k`. -/
def cumulativeCelstartStepResponse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) (p : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    Environment × GridOffset (squareRect Ncell hNcell) → ℝ :=
  cumulativeCelstartJointResponse D hfinite (M + k + 1) σ
    (squareRect Ncell hNcell) ν hν
    (cumulativeCelstartDatum D hfinite (M + k) σ hNcell ν hν p)

/-- The exact old normalized-cell response at step `k`. -/
def cumulativeCelstartStepOldResponse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) (k : ℕ) : ℝ :=
  2 + meanCellDefect (cumulativeNormalizedMeanCellMatrix D hfinite
    (M + k) σ hNcell ν hν) / 2

/-- The logarithmic source budget at step `k`. -/
def cumulativeCelstartStepSourceBudget
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) (Cs : ℝ) (k : ℕ) : ℝ :=
  4 * ν⁻¹ * (cumulativeCelstartStepScale D hfinite M σ hNcell ν hν k)⁻¹ *
    ((ComponentSigns.oddDF 1 : ℝ) * Cs * (3 + (Real.log 2)⁻¹) *
      (1 + Real.log (cumulativeCelstartStepScale D hfinite M σ hNcell ν hν k)))

/-- **Nonempty finite iteration of the joint unit-dyadic response.**

For every `k < K`, the left side contains the actual response at cutoff
`M + k + 1` and old datum at `M + k`.  Its upper bound contains the exact old
response, old scale and old logarithmic width at that same step.  The single
constant `C` in all strict-circuit terms is produced by the proof. -/
theorem exists_celstart_jointResponse_unitDyadic_multiStep
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (M K : ℕ) (hsteps : 0 < K) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 2 ≤ ν) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : Ncell ≤ ⌊r⌋₊) (hnr : Ncell ≤ ⌊r⌋₊)
    (hmR : Ncell ≤ ⌊R⌋₊) (hnR : Ncell ≤ ⌊R⌋₊)
    (hcircuit : ∀ k ∈ Finset.range K,
      1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + k + 1)) :
    ∃ C : ℝ, 0 < C ∧
      (∑ k ∈ Finset.range K,
        (∫ a, cumulativeCelstartStepResponse D (actualOddFiniteField D E hradius)
          M σ hNcell ν (by linarith) p k a
          ∂D.π.prod (offsetLaw (squareRect Ncell hNcell)))) ≤
      ∑ k ∈ Finset.range K,
        (cumulativeCelstartStepOldResponse D (actualOddFiniteField D E hradius)
            M σ hNcell ν (by linarith) k +
          cumulativeCelstartStepSourceBudget D (actualOddFiniteField D E hradius)
            M σ hNcell ν (by linarith) Cs k +
          Real.sqrt (4 * C) * cumulativeCelstartStepScale D
            (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith) k *
            Real.sqrt 2 * (r / R) ^ (E.beta / 2)) := by
  classical
  let hfinite := actualOddFiniteField D E hradius
  have hν0 : 0 < ν := by linarith
  let q : ℕ → ℝ := fun k =>
    ∫ a, cumulativeCelstartStepResponse D hfinite M σ hNcell ν hν0 p k a
      ∂D.π.prod (offsetLaw (squareRect Ncell hNcell))
  let b : ℕ → ℝ := fun k =>
    cumulativeCelstartStepOldResponse D hfinite M σ hNcell ν hν0 k +
      cumulativeCelstartStepSourceBudget D hfinite M σ hNcell ν hν0 Cs k
  let t : ℕ → ℝ → ℝ := fun k C =>
    Real.sqrt (4 * C) * cumulativeCelstartStepScale D hfinite M σ hNcell ν hν0 k *
      Real.sqrt 2 * (r / R) ^ (E.beta / 2)
  have hstep (k : ℕ) (hk : k < K) : ∃ C : ℝ, 0 < C ∧ q k ≤ b k + t k C := by
    obtain ⟨C, hC, h⟩ := exists_celstart_jointResponse_unitDyadic
      D E hradius hK hcross S hreflect htrans hrev (M + k) σ hNcell ν hν p hp
      Cs hCs hsource hr hrR hmr hnr hmR hnR
      (hcircuit k (Finset.mem_range.mpr hk))
    refine ⟨C, hC, ?_⟩
    simpa only [q, b, t, cumulativeCelstartStepResponse,
      cumulativeCelstartStepOldResponse, cumulativeCelstartStepSourceBudget,
      cumulativeCelstartStepScale, hfinite, add_assoc] using h
  have hex (k : ℕ) : ∃ C : ℝ, 0 < C ∧ (k < K → q k ≤ b k + t k C) := by
    by_cases hk : k < K
    · obtain ⟨C, hC, h⟩ := hstep k hk
      exact ⟨C, hC, fun _ => h⟩
    · exact ⟨1, by norm_num, fun hk' => (hk hk').elim⟩
  let c : ℕ → ℝ := fun k => Classical.choose (hex k)
  have hc (k : ℕ) : 0 < c k := (Classical.choose_spec (hex k)).1
  have hcBound (k : ℕ) (hk : k < K) : q k ≤ b k + t k (c k) :=
    (Classical.choose_spec (hex k)).2 hk
  let C : ℝ := ∑ k ∈ Finset.range K, c k
  have hcC (k : ℕ) (hk : k ∈ Finset.range K) : c k ≤ C := by
    dsimp only [C]
    exact Finset.single_le_sum (fun i _hi => (hc i).le) hk
  have hC : 0 < C :=
    (hc 0).trans_le (hcC 0 (Finset.mem_range.mpr hsteps))
  have hs (k : ℕ) :
      0 < cumulativeCelstartStepScale D hfinite M σ hNcell ν hν0 k := by
    have hmat := cumulativeNormalizedMeanCellMatrix_celiso_fixedPhase
      D hfinite hreflect htrans hrev (M + k) σ hNcell ν hν0
    have hνs : ν ≤ cumulativeCelstartScale D hfinite (M + k) σ hNcell ν hν0 :=
      hmat.2.2.1
    exact hν0.trans_le (by simpa only [cumulativeCelstartStepScale] using hνs)
  have hr0 : 0 ≤ r := by linarith
  have hR0 : 0 < R := by linarith
  have hrR0 : 0 ≤ r / R := div_nonneg hr0 hR0.le
  have hpow : 0 ≤ (r / R) ^ (E.beta / 2) := Real.rpow_nonneg hrR0 _
  have htail (k : ℕ) (hk : k ∈ Finset.range K) : t k (c k) ≤ t k C := by
    have hsquare : Real.sqrt (4 * c k) ≤ Real.sqrt (4 * C) :=
      Real.sqrt_le_sqrt (by linarith [hcC k hk])
    have hfactor : 0 ≤ cumulativeCelstartStepScale D hfinite M σ hNcell ν hν0 k *
        Real.sqrt 2 * (r / R) ^ (E.beta / 2) :=
      mul_nonneg (mul_nonneg (hs k).le (Real.sqrt_nonneg 2)) hpow
    simpa only [t, mul_assoc] using mul_le_mul_of_nonneg_right hsquare hfactor
  have hcBound' (k : ℕ) (hk : k ∈ Finset.range K) : q k ≤ b k + t k C :=
    (hcBound k (Finset.mem_range.mp hk)).trans
      (add_le_add_right (htail k hk) (b k))
  refine ⟨C, hC, ?_⟩
  change (∑ k ∈ Finset.range K, q k) ≤ ∑ k ∈ Finset.range K, (b k + t k C)
  exact Finset.sum_le_sum fun k hk => hcBound' k hk

end

end SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart
