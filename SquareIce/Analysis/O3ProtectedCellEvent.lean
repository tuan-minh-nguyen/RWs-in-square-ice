/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeChangingCellProtection
import SquareIce.Components.BandMoments

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! # The protected changing-cell event under the fair phase law -/

open scoped ENNReal ProbabilityTheory
open MeasureTheory Set

namespace SquareIce.ComponentBandBridge

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CumulativeChangingCellGauge CumulativeChangingCellGaugeStatistics
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid

noncomputable section

namespace O3ChangingCellRecursion

/-- Measurability of an environment event indexed by the two-point phase. -/
lemma measurableSet_phase_indexed_environment_event
    (S : Phase → Set Environment) (hS : ∀ σ, MeasurableSet (S σ)) :
    MeasurableSet {a : Ω | a.1 ∈ S a.2} := by
  have heq : {a : Ω | a.1 ∈ S a.2} =
      ⋃ σ : Phase, {a : Ω | a.1 ∈ S σ ∧ a.2 = σ} := by
    ext a
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun σ =>
    ((hS σ).preimage measurable_fst).inter
      ((measurableSet_singleton σ).preimage measurable_snd)

/-- The literal interval value at an outer-cell anchor. -/
noncomputable def cumulativeOuterIntervalCenter
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut₀ Ncut₁ : ℕ) (U : Rect) (a : Ω) : ℝ :=
  cumulativeIntervalPhaseValue D hfinite Ncut₀ Ncut₁ a.2
    (cellAnchor U 0 0) a.1

/-- The native outer-cell protective event, with one common cap on its
actual added interval value. -/
def cumulativeOuterConstantCapEvent
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut₀ Ncut₁ : ℕ) (U : Rect) (κ : ℝ) : Set Ω :=
  {a | CumulativeCellConstantBetween D hfinite Ncut₀ Ncut₁ a.2 U 0 0 a.1 ∧
    |cumulativeOuterIntervalCenter D hfinite Ncut₀ Ncut₁ U a| ≤ κ}

lemma measurableSet_cumulativeOuterConstantCapEvent
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut₀ Ncut₁ : ℕ) (U : Rect) (κ : ℝ) :
    MeasurableSet (cumulativeOuterConstantCapEvent D hfinite Ncut₀ Ncut₁ U κ) := by
  apply MeasurableSet.inter
  · exact measurableSet_phase_indexed_environment_event
      (fun σ => {ω | CumulativeCellConstantBetween D hfinite Ncut₀ Ncut₁ σ U 0 0 ω})
      (fun σ => measurableSet_cumulativeCellConstantBetween D hfinite Ncut₀ Ncut₁ σ U 0 0)
  · exact measurableSet_phase_indexed_environment_event
      (fun σ => {ω | |cumulativeIntervalPhaseValue D hfinite Ncut₀ Ncut₁ σ
        (cellAnchor U 0 0) ω| ≤ κ})
      (fun σ => measurableSet_le
        (measurable_cumulativeIntervalPhaseValue D hfinite Ncut₀ Ncut₁ σ
          (cellAnchor U 0 0)).abs measurable_const)

end O3ChangingCellRecursion

namespace O3NativeProtectedProbability

open O3ChangingCellRecursion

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


/-- We combine the failure probability of an event with the second-moment
bound for an interval value at its anchor. -/
lemma measureReal_compl_inter_abs_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (A : Set α) (f : α → ℝ) {q C κ : ℝ}
    (hA : μ.real Aᶜ ≤ q) (hf : Integrable (fun z => f z ^ 2) μ)
    (hmom : (∫ z, f z ^ 2 ∂μ) ≤ C) (hκ : 0 < κ) :
    μ.real (A ∩ {z | |f z| ≤ κ})ᶜ ≤ q + C / κ ^ 2 := by
  have hcap := (measureReal_abs_gt_le_integral_sq_div_sq μ f hf hκ).trans
    (div_le_div_of_nonneg_right hmom (sq_nonneg κ))
  have heq : {z | |f z| ≤ κ}ᶜ = {z | κ < |f z|} := by
    ext z
    change (¬ |f z| ≤ κ) ↔ κ < |f z|
    exact not_le
  rw [Set.compl_inter, heq]
  exact (measureReal_union_le _ _).trans (add_le_add hA hcap)

/-- We average the two fixed-phase bounds on the actual protected event. -/
lemma measureReal_cumulativeOuterConstantCapEvent_compl_le_of_phase
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (U : Rect) (κ q : ℝ)
    (hphase : ∀ σ, D.π.real {ω | CumulativeCellConstantBetween D hfinite M N σ U 0 0 ω ∧
      |cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U 0 0) ω| ≤ κ}ᶜ ≤ q) :
    (law D).real (cumulativeOuterConstantCapEvent D hfinite M N U κ)ᶜ ≤ q := by
  let A : Phase → Set Environment := fun σ =>
    {ω | CumulativeCellConstantBetween D hfinite M N σ U 0 0 ω ∧
      |cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U 0 0) ω| ≤ κ}
  change (law D).real {a : Ω | a.1 ∈ A a.2}ᶜ ≤ q
  exact measureReal_law_compl_le_of_forall_phase A q
    (measurableSet_cumulativeOuterConstantCapEvent D hfinite M N U κ) hphase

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

end O3NativeProtectedProbability

end
end SquareIce.ComponentBandBridge
