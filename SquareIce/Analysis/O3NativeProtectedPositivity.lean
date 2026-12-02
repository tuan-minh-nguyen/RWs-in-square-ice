/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3NativeProtectedContraction

/-!
# A scale-uniform positive lower bound for the protected event

The explicit circuit-plus-Chebyshev failure estimate also gives a positive
lower bound. Choosing the cap from its Chebyshev numerator makes the second
term exactly `1/4`. If the strict-circuit term is at most `1/2`, the literal
protected event has mass at least `1/4`; no protected-positivity hypothesis is
introduced.
-/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter Set

namespace SquareIce.ComponentBandBridge.O3NativeProtectedProbability

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.O1O3CoherentBatch
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellCircuitTransport
open SquareIce.ComponentBandBridge.O3ChangingCellRecursion
open SquareIce.ComponentBandBridge.O3ActualCellContractionClient
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open CellGrid FiniteCell FiniteCell.Grid
open CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The cap which normalizes the Chebyshev contribution to exactly `1/4`. -/
noncomputable def protectedPositiveCap (Cs : ℝ) (Ncut₀ Ncut₁ : ℕ) : ℝ :=
  Real.sqrt (4 * ((ComponentSigns.oddDF 1 : ℝ) * Cs *
    (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut₁))))

lemma oddDF_one_pos_real : 0 < (ComponentSigns.oddDF 1 : ℝ) := by
  exact_mod_cast ComponentSigns.oddDF_pos 1

lemma bandJ_pos_real (Ncut₀ Ncut₁ : ℕ) :
    0 < (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut₁) : ℝ) := by
  exact_mod_cast (show 0 < BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut₁) by
    unfold BandMoments.bandJ
    omega)

lemma protectedPositiveCap_chebyshevNumerator_pos {Cs : ℝ} (hCs : 0 < Cs)
    (Ncut₀ Ncut₁ : ℕ) :
    0 < (ComponentSigns.oddDF 1 : ℝ) * Cs *
      (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut₁)) := by
  exact mul_pos (mul_pos oddDF_one_pos_real hCs) (bandJ_pos_real Ncut₀ Ncut₁)

lemma protectedPositiveCap_pos {Cs : ℝ} (hCs : 0 < Cs) (Ncut₀ Ncut₁ : ℕ) :
    0 < protectedPositiveCap Cs Ncut₀ Ncut₁ := by
  unfold protectedPositiveCap
  exact Real.sqrt_pos.2 (by
    have h := protectedPositiveCap_chebyshevNumerator_pos hCs Ncut₀ Ncut₁
    linarith)

lemma protectedPositiveCap_sq {Cs : ℝ} (hCs : 0 < Cs) (Ncut₀ Ncut₁ : ℕ) :
    protectedPositiveCap Cs Ncut₀ Ncut₁ ^ 2 =
      4 * ((ComponentSigns.oddDF 1 : ℝ) * Cs *
        (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut₁))) := by
  unfold protectedPositiveCap
  rw [Real.sq_sqrt]
  have h := (protectedPositiveCap_chebyshevNumerator_pos hCs Ncut₀ Ncut₁).le
  linarith

lemma protectedPositiveCap_div_sq {Cs : ℝ} (hCs : 0 < Cs) (Ncut₀ Ncut₁ : ℕ) :
    ((ComponentSigns.oddDF 1 : ℝ) * Cs *
      (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut₁))) /
        protectedPositiveCap Cs Ncut₀ Ncut₁ ^ 2 = 1 / 4 := by
  rw [protectedPositiveCap_sq hCs]
  have hC := protectedPositiveCap_chebyshevNumerator_pos hCs Ncut₀ Ncut₁
  calc
    _ = (((ComponentSigns.oddDF 1 : ℝ) * Cs *
      (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut₁))) /
        ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut₁)))) / 4 := by
      field_simp [hC.ne']
    _ = 1 / 4 := by rw [div_self hC.ne']

/-- With the normalized cap, a strict-circuit error at most `1/2` gives a
`1/4` lower bound for the actual fair-phase protected event. -/
theorem one_quarter_le_measureReal_cumulativeOuterConstantCapEvent_positiveCap
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CompatibleO1.CoherentConsumer.CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {Ncut₀ Ncut₁ : ℕ} (hcut : Ncut₀ ≤ Ncut₁)
    (U : Rect) (Cs : ℝ) (hCs : 0 < Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hmR : U.m ≤ ⌊R⌋₊) (hnR : U.n ≤ ⌊R⌋₊)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (Ncut₀ + 1))
    (hgeom : 2 * (r / R) ^ E.beta ≤ 1 / 2) :
    1 / 4 ≤ (law D).real (cumulativeOuterConstantCapEvent D hfinite Ncut₀ Ncut₁ U
      (protectedPositiveCap Cs Ncut₀ Ncut₁)) := by
  let C : ℝ := (ComponentSigns.oddDF 1 : ℝ) * Cs *
    (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut₁))
  let κ := protectedPositiveCap Cs Ncut₀ Ncut₁
  let good := cumulativeOuterConstantCapEvent D hfinite Ncut₀ Ncut₁ U κ
  have hκ : 0 < κ := protectedPositiveCap_pos hCs Ncut₀ Ncut₁
  have hprob := measureReal_cumulativeOuterConstantCapEvent_compl_le
    D E hK hcross S hfinite hcut U Cs hCs.le hsource hr hrR hmr hnr hmR hnR hscale hκ
  change (law D).real goodᶜ ≤ 2 * (r / R) ^ E.beta + C / κ ^ 2 at hprob
  have hcap : C / κ ^ 2 = 1 / 4 := by
    exact protectedPositiveCap_div_sq hCs Ncut₀ Ncut₁
  have hmass : (law D).real good = 1 - (law D).real goodᶜ := by
    rw [measureReal_compl (measurableSet_cumulativeOuterConstantCapEvent
      D hfinite Ncut₀ Ncut₁ U κ), probReal_univ]
    ring
  change 1 / 4 ≤ (law D).real good
  rw [hmass]
  linarith

/-- The physical source-moment theorem supplies the cap constant, leaving only
the explicit strict-circuit scale condition for protected positivity. -/
theorem exists_one_quarter_le_measureReal_cumulativeOuterConstantCapEvent
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CompatibleO1.CoherentConsumer.CoherentE3Input D)
    {Ncut₀ Ncut₁ : ℕ} (hcut : Ncut₀ ≤ Ncut₁)
    (U : Rect)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hmR : U.m ≤ ⌊R⌋₊) (hnR : U.n ≤ ⌊R⌋₊)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (Ncut₀ + 1))
    (hgeom : 2 * (r / R) ^ E.beta ≤ 1 / 2) :
    ∃ Cs : ℝ, 0 < Cs ∧
      1 / 4 ≤ (law D).real (cumulativeOuterConstantCapEvent D
        (actualOddFiniteField D E hradius) Ncut₀ Ncut₁ U
        (protectedPositiveCap Cs Ncut₀ Ncut₁)) := by
  obtain ⟨Cs, hCs, hsource⟩ := exists_uniform_sourceDyadicEnergy_momentBound
    D E hcross 1
  refine ⟨Cs, hCs, ?_⟩
  exact one_quarter_le_measureReal_cumulativeOuterConstantCapEvent_positiveCap
    D E hK hcross S (actualOddFiniteField D E hradius) hcut U Cs hCs
    (by simpa only [pow_one] using hsource) hr hrR hmr hnr hmR hnR hscale hgeom

/-- In particular the protected event has strictly positive native mass. -/
theorem exists_measureReal_cumulativeOuterConstantCapEvent_pos
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CompatibleO1.CoherentConsumer.CoherentE3Input D)
    {Ncut₀ Ncut₁ : ℕ} (hcut : Ncut₀ ≤ Ncut₁)
    (U : Rect)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hmR : U.m ≤ ⌊R⌋₊) (hnR : U.n ≤ ⌊R⌋₊)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (Ncut₀ + 1))
    (hgeom : 2 * (r / R) ^ E.beta ≤ 1 / 2) :
    ∃ Cs : ℝ, 0 < Cs ∧
      0 < (law D).real (cumulativeOuterConstantCapEvent D
        (actualOddFiniteField D E hradius) Ncut₀ Ncut₁ U
        (protectedPositiveCap Cs Ncut₀ Ncut₁)) := by
  obtain ⟨Cs, hCs, hlower⟩ :=
    exists_one_quarter_le_measureReal_cumulativeOuterConstantCapEvent
      D E hK hradius hcross S hcut U hr hrR hmr hnr hmR hnR hscale hgeom
  exact ⟨Cs, hCs, by linarith⟩

end
end SquareIce.ComponentBandBridge.O3NativeProtectedProbability
