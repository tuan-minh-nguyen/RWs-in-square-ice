import SquareIce.InfiniteVolume.PhaseAugmented

/-! # Conditional probabilities at a fixed checkerboard phase -/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set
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
