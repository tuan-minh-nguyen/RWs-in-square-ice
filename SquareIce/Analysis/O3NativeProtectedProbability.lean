/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ChangingCellRecursion
import SquareIce.Components.CumulativeChangingCellCircuitTransport

/-!
# Native probability of the protected changing-cutoff event

The fixed-phase strict-circuit estimate and the corrected coherent interval
second moment are combined on the actual environment/checkerboard-phase law.
The resulting estimate concerns the literal outer-cell constant-and-cap event
used by `actualCumulative_nestedDualEnergy_contraction_protected`.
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
open CellGrid FiniteCell FiniteCell.Grid
open CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Real mass on the two-point phase law is one half at either singleton. -/
lemma phaseLaw_real_singleton (σ : Phase) : phaseLaw.real {σ} = 1 / 2 := by
  rw [Measure.real, phaseLaw, PMF.toMeasure_apply_singleton _ _
    (MeasurableSet.singleton σ)]
  simp

/-- The real mass of a set on the native augmented law is the average of its
two environment sections. -/
lemma measureReal_law_eq_two_average (D : StationaryModel) (A : Set Ω)
    (hmeas : MeasurableSet A) :
    (law D).real A =
      (D.π.real {ω | (ω, (0 : Phase)) ∈ A} +
        D.π.real {ω | (ω, (1 : Phase)) ∈ A}) / 2 := by
  let A₀ : Set Environment := {ω | (ω, (0 : Phase)) ∈ A}
  let A₁ : Set Environment := {ω | (ω, (1 : Phase)) ∈ A}
  have hA : A = (A₀ ×ˢ ({0} : Set Phase)) ∪ (A₁ ×ˢ ({1} : Set Phase)) := by
    ext ⟨ω, σ⟩
    constructor
    · intro h
      fin_cases σ
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
    · rintro (⟨h, hσ⟩ | ⟨h, hσ⟩)
      · change σ = 0 at hσ
        subst σ
        exact h
      · change σ = 1 at hσ
        subst σ
        exact h
  have hdis : Disjoint (A₀ ×ˢ ({0} : Set Phase)) (A₁ ×ˢ ({1} : Set Phase)) := by
    rw [Set.disjoint_left]
    rintro ⟨ω, σ⟩ ⟨_, h0⟩ ⟨_, h1⟩
    change σ = 0 at h0
    change σ = 1 at h1
    exact zero_ne_one (h0.symm.trans h1)
  have hmeas₀ : MeasurableSet A₀ := hmeas.preimage measurable_prodMk_right
  have hmeas₁ : MeasurableSet A₁ := hmeas.preimage measurable_prodMk_right
  conv_lhs => rw [hA]
  rw [measureReal_union hdis (hmeas₁.prod MeasurableSet.of_discrete),
    measureReal_prod_prod, measureReal_prod_prod,
    phaseLaw_real_singleton, phaseLaw_real_singleton]
  ring

/-- If both fixed-phase exceptional probabilities are at most `q`, then the
native fair-phase exceptional probability is at most `q` as well. -/
lemma measureReal_law_compl_le_of_forall_phase {D : StationaryModel}
    (A : Phase → Set Environment) (q : ℝ)
    (hset : MeasurableSet {a : Ω | a.1 ∈ A a.2})
    (hA : ∀ σ, D.π.real (A σ)ᶜ ≤ q) :
    (law D).real {a : Ω | a.1 ∈ A a.2}ᶜ ≤ q := by
  rw [measureReal_law_eq_two_average _ _ hset.compl]
  have h0 : D.π.real {ω | (ω, (0 : Phase)) ∈ {a | a.1 ∈ A a.2}ᶜ} ≤ q := by
    have heq : {ω | (ω, (0 : Phase)) ∈ {a | a.1 ∈ A a.2}ᶜ} = (A 0)ᶜ := by
      ext ω
      rfl
    rw [heq]
    exact hA 0
  have h1 : D.π.real {ω | (ω, (1 : Phase)) ∈ {a | a.1 ∈ A a.2}ᶜ} ≤ q := by
    have heq : {ω | (ω, (1 : Phase)) ∈ {a | a.1 ∈ A a.2}ᶜ} = (A 1)ᶜ := by
      ext ω
      rfl
    rw [heq]
    exact hA 1
  linarith

/-- Chebyshev's inequality in the strict-threshold, real-measure form used for
the native interval cap. -/
lemma measureReal_abs_gt_le_integral_sq_div_sq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (hf : Integrable (fun z => f z ^ 2) μ) {x : ℝ} (hx : 0 < x) :
    μ.real {z | x < |f z|} ≤ (∫ z, f z ^ 2 ∂μ) / x ^ 2 := by
  have hsubset : {z | x < |f z|} ⊆ {z | x ^ 2 ≤ f z ^ 2} := by
    intro z hz
    change x < |f z| at hz
    change x ^ 2 ≤ f z ^ 2
    nlinarith [sq_abs (f z), abs_nonneg (f z)]
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun z => f z ^ 2)
    (ae_of_all _ fun z => sq_nonneg (f z)) hf (x ^ 2)
  have hmain : x ^ 2 * μ.real {z | x < |f z|} ≤ ∫ z, f z ^ 2 ∂μ :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsubset) (sq_nonneg x)).trans hmark
  apply (le_div_iff₀ (sq_pos_of_pos hx)).2
  nlinarith

end
end SquareIce.ComponentBandBridge.O3NativeProtectedProbability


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
open CellGrid FiniteCell FiniteCell.Grid
open CellGrid.Rect

noncomputable section

/-- On one phase, the native constant-and-cap event fails either by losing the
strict circuit or by exceeding the interval cap. -/
theorem measureReal_cumulativeCellConstantCapBetween_compl_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CompatibleO1.CoherentConsumer.CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hmR : U.m ≤ ⌊R⌋₊) (hnR : U.n ≤ ⌊R⌋₊)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1))
    {κ : ℝ} (hκ : 0 < κ) :
    D.π.real {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω ∧
      |cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω| ≤ κ}ᶜ ≤
      2 * (r / R) ^ E.beta +
        ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) / κ ^ 2 := by
  let A : Set Environment := {ω | CumulativeCellConstantBetween
    D hfinite M N σ U θ x ω}
  let B : Set Environment := {ω |
    |cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω| ≤ κ}
  let C : ℝ := (ComponentSigns.oddDF 1 : ℝ) * Cs *
    (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))
  have hgeom : D.π.real Aᶜ ≤ 2 * (r / R) ^ E.beta :=
    measureReal_cumulativeCellConstantBetween_compl_le
      D E hK hfinite M N σ U θ x hr hrR hmr hnr hmR hnR hscale
  have hmom := integrable_and_integral_cumulativeIntervalPhaseValue_sq_le_of_source_bound_coherent
    D E hcross S hfinite hMN σ (cellAnchor U θ x) Cs hCs hsource
  have hcheb := measureReal_abs_gt_le_integral_sq_div_sq D.π
    (fun ω => cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω)
    hmom.1 hκ
  have hcap : D.π.real Bᶜ ≤ C / κ ^ 2 := by
    have heq : Bᶜ = {ω | κ < |cumulativeIntervalPhaseValue
        D hfinite M N σ (cellAnchor U θ x) ω|} := by
      ext ω
      change (¬ |cumulativeIntervalPhaseValue D hfinite M N σ
        (cellAnchor U θ x) ω| ≤ κ) ↔
        κ < |cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω|
      exact not_le
    rw [heq]
    exact hcheb.trans (div_le_div_of_nonneg_right hmom.2.2 (sq_nonneg κ))
  have heq : {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω ∧
      |cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω| ≤ κ}ᶜ =
      Aᶜ ∪ Bᶜ := by
    ext ω
    change (¬ (CumulativeCellConstantBetween D hfinite M N σ U θ x ω ∧
      |cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω| ≤ κ)) ↔
      (¬ CumulativeCellConstantBetween D hfinite M N σ U θ x ω) ∨
        (¬ |cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω| ≤ κ)
    exact not_and_or
  rw [heq]
  exact (measureReal_union_le _ _).trans (add_le_add hgeom hcap)

/-- The literal outer-cell protected event on the fair native law has an
explicit circuit-plus-Chebyshev failure bound. -/
theorem measureReal_cumulativeOuterConstantCapEvent_compl_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CompatibleO1.CoherentConsumer.CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {Ncut₀ Ncut₁ : ℕ} (hcut : Ncut₀ ≤ Ncut₁)
    (U : Rect) (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hmR : U.m ≤ ⌊R⌋₊) (hnR : U.n ≤ ⌊R⌋₊)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (Ncut₀ + 1))
    {κ : ℝ} (hκ : 0 < κ) :
    (law D).real (cumulativeOuterConstantCapEvent
      D hfinite Ncut₀ Ncut₁ U κ)ᶜ ≤
      2 * (r / R) ^ E.beta +
        ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut₁))) / κ ^ 2 := by
  let A : Phase → Set Environment := fun σ =>
    {ω | CumulativeCellConstantBetween D hfinite Ncut₀ Ncut₁ σ U 0 0 ω ∧
      |cumulativeIntervalPhaseValue D hfinite Ncut₀ Ncut₁ σ
        (cellAnchor U 0 0) ω| ≤ κ}
  have hset : MeasurableSet {a : Ω | a.1 ∈ A a.2} := by
    have heq : {a : Ω | a.1 ∈ A a.2} =
        cumulativeOuterConstantCapEvent D hfinite Ncut₀ Ncut₁ U κ := by
      rfl
    rw [heq]
    exact measurableSet_cumulativeOuterConstantCapEvent D hfinite Ncut₀ Ncut₁ U κ
  have hphase : ∀ σ, D.π.real (A σ)ᶜ ≤
      2 * (r / R) ^ E.beta +
        ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut₁))) / κ ^ 2 := by
    intro σ
    exact measureReal_cumulativeCellConstantCapBetween_compl_le
      D E hK hcross S hfinite hcut σ U 0 0 Cs hCs hsource
      hr hrR hmr hnr hmR hnR hscale hκ
  have h := measureReal_law_compl_le_of_forall_phase A _ hset hphase
  have heq : {a : Ω | a.1 ∈ A a.2} =
      cumulativeOuterConstantCapEvent D hfinite Ncut₀ Ncut₁ U κ := by
    rfl
  rw [heq] at h
  exact h

end
end SquareIce.ComponentBandBridge.O3NativeProtectedProbability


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
open CellGrid FiniteCell FiniteCell.Grid
open CellGrid.Rect

noncomputable section

/-- The uniform physical source-moment theorem supplies the constant used by
Chebyshev; no source-smallness or protected-positivity premise is exposed. -/
theorem exists_cumulativeOuterConstantCapEvent_compl_bound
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
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ Cs : ℝ, 0 < Cs ∧
      (law D).real (cumulativeOuterConstantCapEvent D
        (actualOddFiniteField D E hradius) Ncut₀ Ncut₁ U κ)ᶜ ≤
      2 * (r / R) ^ E.beta +
        ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut₁))) / κ ^ 2 := by
  obtain ⟨Cs, hCs, hsource⟩ := exists_uniform_sourceDyadicEnergy_momentBound
    D E hcross 1
  refine ⟨Cs, hCs, ?_⟩
  apply measureReal_cumulativeOuterConstantCapEvent_compl_le
    D E hK hcross S (actualOddFiniteField D E hradius) hcut U Cs hCs.le
  · simpa only [pow_one] using hsource
  · exact hr
  · exact hrR
  · exact hmr
  · exact hnr
  · exact hmR
  · exact hnR
  · exact hscale
  · exact hκ

/-- Square-root form used directly by the protected contraction remainder. -/
lemma protectedExceptionalTerm_le_of_compl_bound {D : StationaryModel}
    {good : Set Ω} {q Mn : ℝ}
    (hprob : (law D).real goodᶜ ≤ q) (hMn : 0 ≤ Mn)
    (p : EuclideanSpace ℝ (Fin 2)) :
    32 * Mn * ‖p‖ ^ 2 * Real.sqrt ((law D).real goodᶜ) ≤
      32 * Mn * ‖p‖ ^ 2 * Real.sqrt q := by
  have hfactor : 0 ≤ 32 * Mn * ‖p‖ ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprob) hfactor

end
end SquareIce.ComponentBandBridge.O3NativeProtectedProbability
