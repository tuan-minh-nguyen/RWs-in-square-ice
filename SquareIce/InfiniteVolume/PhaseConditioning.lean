import SquareIce.InfiniteVolume.PhaseAugmented
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # Conditional probabilities at a fixed checkerboard phase -/

set_option autoImplicit false
set_option warningAsError true

open Filter MeasureTheory Set
open scoped ENNReal

namespace SquareIce.UnpinnedDKKLM

open InfiniteVolume PhaseAugmented

noncomputable section

/-- Every fair-phase atom has exactly mass one half. -/
theorem phaseLaw_singleton (σ : Phase) :
    phaseLaw {σ} = (2 : ℝ≥0∞)⁻¹ := by
  rw [phaseLaw, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton σ)]
  simp

/-- A fibrewise estimate is a conditional estimate for the explicit product
 law.  The numerator intersects the failure with the requested phase sector;
 the denominator is exactly that sector's mass. -/
theorem measure_prod_phase_compl_div_le_of_fiber
    (D : StationaryModel) (A : Set PhaseAugmented.Ω) (hA : MeasurableSet A)
    (c : ℝ≥0∞) (σ : Phase)
    (hfiber : D.π ((fun ω : Environment => (ω, σ)) ⁻¹' Aᶜ) ≤ c) :
    (law D) (Aᶜ ∩ (Set.univ ×ˢ {σ})) / (law D) (Set.univ ×ˢ {σ}) ≤ c := by
  classical
  have hsector : MeasurableSet (Set.univ ×ˢ {σ} : Set PhaseAugmented.Ω) :=
    MeasurableSet.univ.prod (MeasurableSet.singleton σ)
  have hnum : (law D) (Aᶜ ∩ (Set.univ ×ˢ {σ})) =
      D.π ((fun ω : Environment => (ω, σ)) ⁻¹' Aᶜ) * phaseLaw {σ} := by
    rw [Measure.prod_apply_symm (hA.compl.inter hsector), lintegral_fintype]
    have hs (τ : Phase) :
        (fun ω : Environment => (ω, τ)) ⁻¹' (Aᶜ ∩ (Set.univ ×ˢ {σ})) =
          if τ = σ then (fun ω : Environment => (ω, σ)) ⁻¹' Aᶜ else ∅ := by
      ext ω
      by_cases h : τ = σ
      · subst τ
        simp
      · simp [h]
    simp_rw [hs]
    simp only [apply_ite, measure_empty]
    rw [Finset.sum_eq_single σ]
    · simp
    · intro τ _ hτ
      simp [hτ]
    · simp
  have hden : (law D) (Set.univ ×ˢ {σ}) = phaseLaw {σ} := by
    rw [Measure.prod_prod, measure_univ, one_mul]
  rw [hnum, hden, phaseLaw_singleton, ENNReal.mul_div_cancel_right] <;> simp
  exact hfiber

end

end SquareIce.UnpinnedDKKLM

namespace SquareIce.InfiniteVolume.PhaseAugmented

open SquareIce.UnpinnedDKKLM

/-- Each checkerboard phase has positive mass. -/
theorem ae_phaseLaw_iff (p : Phase → Prop) :
    (∀ᵐ σ ∂phaseLaw, p σ) ↔ ∀ σ, p σ := by
  rw [ae_iff_of_countable]
  simp [phaseLaw_singleton]

/-- Conditioning on the checkerboard phase alone. -/
abbrev phaseSigma : MeasurableSpace Ω :=
  MeasurableSpace.comap (Prod.snd : Ω → Phase) inferInstance

theorem phaseSigma_le : phaseSigma ≤ (inferInstance : MeasurableSpace Ω) :=
  measurable_snd.comap_le

/-- On the independent product law, conditional expectation on the phase
is integration of the section at the observed phase. -/
theorem condExp_phase_eq (D : StationaryModel) {f : Ω → ℝ} (hf : Integrable f (law D)) :
    (law D)[f | phaseSigma] =ᵐ[law D] fun ω => ∫ η, f (η, ω.2) ∂D.π := by
  let g : Phase → ℝ := fun s => ∫ η, f (η, s) ∂D.π
  have hg : Integrable g phaseLaw := hf.integral_prod_right
  have hcomp : Integrable (g ∘ Prod.snd) (law D) :=
    measurePreserving_snd.integrable_comp_of_integrable hg
  have hm : Measurable[phaseSigma] (g ∘ (Prod.snd : Ω → Phase)) :=
    (Measurable.of_discrete : Measurable g).comp (comap_measurable Prod.snd)
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq phaseSigma_le hf
    (fun _ _ _ => hcomp.integrableOn) ?_ hm.stronglyMeasurable.aestronglyMeasurable
  intro A hA _
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  rw [← integral_indicator (measurable_snd hB), ← integral_indicator (measurable_snd hB)]
  rw [integral_prod_symm _ (hcomp.indicator (measurable_snd hB)),
    integral_prod_symm _ (hf.indicator (measurable_snd hB))]
  apply integral_congr_ae
  filter_upwards [] with s
  by_cases hs : s ∈ B
  · simp [Set.indicator_of_mem, hs, g]
  · simp [Set.indicator_of_notMem, hs]

theorem memLp_phase_section (D : StationaryModel) {p : ℝ≥0∞} {f : Ω → ℝ}
    (hf : MemLp f p (law D)) (s : Phase) : MemLp (fun ω => f (ω, s)) p D.π := by
  have hres : (law D).restrict (Set.univ ×ˢ {s}) =
      (2 : ℝ≥0∞)⁻¹ • Measure.map (fun ω : Environment => (ω, s)) D.π := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_singleton,
      Measure.prod_smul_right, Measure.prod_dirac, phaseLaw_singleton]
  have hmap : Measure.map (fun ω : Environment => (ω, s)) D.π ≤ (2 : ℝ≥0∞) • law D := by
    calc
      _ = (2 : ℝ≥0∞) • (law D).restrict (Set.univ ×ˢ {s}) := by
        rw [hres, smul_smul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_smul]
      _ ≤ _ := smul_le_smul_left _ Measure.restrict_le_self
  have h := hf.of_measure_le_smul (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hmap
  exact (memLp_map_measure_iff h.1 measurable_prodMk_right.aemeasurable).mp h

end SquareIce.InfiniteVolume.PhaseAugmented

namespace SquareIce.ComponentBandBridge

open InfiniteVolume PhaseAugmented

/-- The fixed odd anchor used to switch checkerboard classes. -/
def phaseOneAnchor : Lattice := (1, 0)

/-- Phase zero is evaluated in place; phase one is evaluated after the fixed
odd translation. -/
def phaseAnchor (σ : Phase) : Lattice := if σ = 0 then 0 else phaseOneAnchor

@[simp] lemma phaseAnchor_zero : phaseAnchor 0 = 0 := by simp [phaseAnchor]
@[simp] lemma phaseAnchor_one : phaseAnchor 1 = phaseOneAnchor := by
  simp [phaseAnchor]

lemma phase_anchor_eq_zero_or_one (σ : Phase) : σ = 0 ∨ σ = 1 := by
  fin_cases σ
  · exact Or.inl rfl
  · exact Or.inr rfl

end SquareIce.ComponentBandBridge
