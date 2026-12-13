import SquareIce.Analysis.Contraction.RadiusCutoffCellMixing

/-! # Spatial decorrelation for bounded local observables in Proposition 6.13 -/

set_option autoImplicit false
set_option maxHeartbeats 850000

open scoped ENNReal
open MeasureTheory Set
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.ComponentBandBridge.O3LocalDependence
open SquareIce.ComponentBandBridge.RealRadiusCutoff (measurable_of_phase_box exists_abs_covariance_phase_le)
open SquareIce.RaySpinka NativeCellCovariance NativeColoringCoupling

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem bounded_power_average {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ}
    {K q : ℝ} (hK : 0 ≤ K) (hq : 0 < q) (hb : ∀ x, |f x| ≤ K) :
    (∫ x, |f x| ^ q ∂μ) ^ (1 / q) ≤ K := by
  have h : (∫ x, |f x| ^ q ∂μ) ≤ K ^ q := by
    simpa using integral_mono_of_nonneg
      (μ := μ) (f := fun x => |f x| ^ q) (ae_of_all _ fun x => by positivity)
      (integrable_const (K ^ q)) (ae_of_all _ fun x => Real.rpow_le_rpow (abs_nonneg _) (hb x) hq.le)
  refine (Real.rpow_le_rpow (integral_nonneg (fun x => by positivity)) h (by positivity : 0 ≤ 1/q)).trans_eq ?_
  rw [← Real.rpow_mul hK, mul_one_div_cancel hq.ne', Real.rpow_one]

/-- At fixed auxiliary variables, we obtain any exponent below that of
the conditional mixing bound. Both observables may depend on the offset. -/
theorem exists_occupation_covariance_bound (D : StationaryModel) (hmix : ConditionalLocalMixing D)
    {γ : ℝ} (hγ : 0 < γ) (hαγ : γ < hmix.choose) :
    ∃ C > (0 : ℝ), ∀ (L t : ℕ), 1 ≤ L → 2 * L ≤ t → ∀ (z w : Lattice),
      (↑(colorCube w L) : Set Lattice) ⊆ outsideColorCube z t →
      ∀ (F G : Environment → ℝ) (K : ℝ), 0 ≤ K → Measurable F → Measurable G →
      (∀ ω, |F ω| ≤ K) → (∀ ω, |G ω| ≤ K) →
      (∀ ω η, BoxArrowAgreement L (translate z ω) (translate z η) → F ω = F η) →
      (∀ ω η, BoxArrowAgreement L (translate w ω) (translate w η) → G ω = G η) →
      |(∫ ω, F ω * G ω ∂D.π) - (∫ ω, F ω ∂D.π) * (∫ ω, G ω ∂D.π)| ≤
        C * K ^ 2 * ((L : ℝ) / t) ^ γ := by
  let α := hmix.choose
  let q := 2 * α / (α - γ)
  have ha : 0 < α := hmix.choose_spec.1
  have hdiff : 0 < α - γ := sub_pos.mpr hαγ
  have hq : 2 < q := (lt_div_iff₀ hdiff).2 (by linarith)
  have hq' : 0 < q := by linarith
  have he : α * (1 - 2 / q) = γ := by
    dsimp only [q]
    field_simp
    ring
  obtain ⟨C, hC, hcov⟩ := exists_abs_covariance_phase_le D hmix hq
  refine ⟨C, hC, ?_⟩
  intro L t hL ht z w hsep F G K hK hF hG hb hc hFl hGl
  let X (a : Ω) := F a.1
  let Y (a : Ω) := G a.1
  have hX : MemLp X (ENNReal.ofReal q) (law D) :=
    MemLp.of_bound (hF.comp measurable_fst).aestronglyMeasurable K
      (ae_of_all _ fun a => hb a.1)
  have hY : MemLp Y (ENNReal.ofReal q) (law D) :=
    MemLp.of_bound (hG.comp measurable_fst).aestronglyMeasurable K
      (ae_of_all _ fun a => hc a.1)
  have hab := hcov z hL ht X Y
    (measurable_of_phase_box X z L (fun ω η _ => hFl ω η) (subset_refl _))
    (measurable_of_phase_box Y w L (fun ω η _ => hGl ω η) hsep) hX hY 0
  rw [show hmix.choose * (1 - 2 / q) = γ from he] at hab
  refine hab.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [sq, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (bounded_power_average D.π (f := F) hK hq' hb) hC.le)
    (bounded_power_average D.π (f := G) hK hq' hc) (Real.rpow_nonneg
      (integral_nonneg (fun _ => by positivity)) _) (by positivity)

end
end SquareIce.FiniteCell.ShortInterval
