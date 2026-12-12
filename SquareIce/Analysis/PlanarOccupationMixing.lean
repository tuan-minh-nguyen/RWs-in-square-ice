import SquareIce.Analysis.RadiusCutoffCellMixing

/-! # Spatial decorrelation for bounded local observables in Proposition 6.13 -/

set_option autoImplicit false
set_option maxHeartbeats 850000

open scoped ENNReal
open MeasureTheory Set
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.ComponentBandBridge.O3LocalDependence
open SquareIce.RaySpinka NativeCellCovariance NativeColoringCoupling

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- We can restrict any observation to a smaller finite box. -/
private theorem local_arrow_measurable (F : Environment → ℝ) (z : Lattice) (L : ℕ)
    (hloc : ∀ ω η, BoxArrowAgreement L (translate z ω) (translate z η) → F ω = F η)
    {V : Set Lattice} (hV : ↑(colorCube z L) ⊆ V) :
    Measurable[MeasurableSpace.comap (phaseArrowObservation V) inferInstance]
      (fun a : Ω => F a.1) := by
  let s := colorCube z L
  let J := {j : Axis × Lattice // j.2 ∈ s}
  let e (j : J) : Axis × ↥s := (j.1.1, ⟨j.1.2, j.2⟩)
  let _ : Finite J := Finite.of_injective e (by
    intro a b h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun x => x.1) h) (congrArg (fun x => x.2.val) h))
  let X (a : Ω) := F a.1
  have hX : X.FactorsThrough (phaseArrowObservation (↑s : Set Lattice)) := by
    intro a b hab
    apply hloc
    intro x hx hy
    have hxz : x + z ∈ s := by
      apply mem_colorCube.mpr
      simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right]
      exact ⟨hx, hy⟩
    have hobs (i : Axis) : arrow i a.1 (x + z) = arrow i b.1 (x + z) :=
      congrArg (fun o => o.2 ⟨(i, x + z), hxz⟩) hab
    exact ⟨by simpa only [← arrow_translate, arrow_zero] using hobs 0,
      by simpa only [← arrow_translate, arrow_one] using hobs 1⟩
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff X).mp hX
  let project (a : Phase × (↥{j : Axis × Lattice | j.2 ∈ V} → ℤ)) :
      Phase × (J → ℤ) := (a.1, fun j => a.2 ⟨j.1, hV j.2⟩)
  have hp : Measurable project :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun j =>
      (measurable_pi_apply (⟨j.1, hV j.2⟩ : {i : Axis × Lattice // i.2 ∈ V})).comp
        measurable_snd)
  change Measurable[MeasurableSpace.comap (phaseArrowObservation V) inferInstance] X
  rw [hg]
  exact (measurable_of_countable (show Phase × (J → ℤ) → ℝ from g)).comp
    (hp.comp (comap_measurable _))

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
  obtain ⟨C, hC, hcov⟩ := hmix.choose_spec.2 q hq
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
  have hq₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_le_ofReal hq.le
  have hXY : Integrable (X * Y) (law D) :=
    (hX.mono_exponent hq₂).integrable_mul (hY.mono_exponent hq₂)
  have hXp : Integrable (fun a => |X a| ^ q) (law D) :=
    Integrable.of_bound ((hF.comp measurable_fst).abs.pow_const q).aestronglyMeasurable
      (K ^ q) (ae_of_all _ fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hb _) hq'.le)
  have hYp : Integrable (fun a => |Y a| ^ q) (law D) :=
    Integrable.of_bound ((hG.comp measurable_fst).abs.pow_const q).aestronglyMeasurable
      (K ^ q) (ae_of_all _ fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hc _) hq'.le)
  have h := hcov z (L : ℝ) t (by exact_mod_cast hL) (by exact_mod_cast ht) X Y
    (by rw [Nat.floor_natCast]; exact local_arrow_measurable F z L hFl (subset_refl _))
    (by rw [Nat.floor_natCast]; exact local_arrow_measurable G w L hGl hsep) hX hY
  obtain ⟨a, hab, hxy, hx, hy, hxp, hyp⟩ :=
    (h.and ((condExp_phase_eq D hXY).and ((condExp_phase_eq D
      (hX.integrable (by exact le_trans (by norm_num) hq₂))).and ((condExp_phase_eq D
      (hY.integrable (by exact le_trans (by norm_num) hq₂))).and
      ((condExp_phase_eq D hXp).and (condExp_phase_eq D hYp)))))).exists
  rw [hxy, hx, hy, hxp, hyp, he] at hab
  refine hab.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [sq, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (bounded_power_average D.π (f := F) hK hq' hb) hC.le)
    (bounded_power_average D.π (f := G) hK hq' hc) (Real.rpow_nonneg
      (integral_nonneg (fun _ => by positivity)) _) (by positivity)

end
end SquareIce.FiniteCell.ShortInterval
