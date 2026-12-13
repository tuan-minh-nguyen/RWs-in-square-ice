import SquareIce.Analysis.Drift.DriftAverages
import SquareIce.Analysis.Occupation.ActualJointOccupation

/-! # A maximal eighth moment for a divergence plus a scalar

In Lemma 6.14 we control the divergence by the forward and reversed
martingales. The scalar part only requires stationarity. We realize the
phase as the parity of a uniform offset on the square of side two.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SquareIce.FiniteCell.ShortInterval

open SquareIce.InfiniteVolume StationaryModel PhaseAugmented StationaryCellTrial
open SquareIce.FullPlaneWalk
open SquareIce.Analysis.O2ActualJointOccupation
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
open SquareIce.Analysis.O2ActualScalarOccupation SquareIce.Analysis.O2DiscreteEighthMoment
open CellGrid

noncomputable section

private theorem add_eighth {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : ℝ}
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable (fun a => f a ^ 8) μ) (hgi : Integrable (fun a => g a ^ 8) μ)
    (hF : (∫ a, f a ^ 8 ∂μ) ≤ X) (hG : (∫ a, g a ^ 8 ∂μ) ≤ X) :
    Integrable (fun a => (f a + g a) ^ 8) μ ∧
    (∫ a, (f a + g a) ^ 8 ∂μ) ≤ 256 * X := by
  have h (a : α) : (f a + g a) ^ 8 ≤ 128 * (f a ^ 8 + g a ^ 8) := by
    have hpow := (show Even (8 : ℕ) from ⟨4, rfl⟩).add_pow_le (a := f a) (b := g a)
    norm_num at hpow
    exact hpow
  have hsum := (hfi.add hgi).const_mul (128 : ℝ)
  have hi : Integrable (fun a => (f a + g a) ^ 8) μ := by
    refine hsum.mono' (((hf.add hg).pow_const 8).aestronglyMeasurable) ?_
    filter_upwards with a
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (f a + g a) ^ 8 by positivity)]
    exact h a
  refine ⟨hi, (integral_mono hi hsum h).trans ?_⟩
  simp only [Pi.add_apply, integral_const_mul, integral_add hfi hgi]
  linarith only [hF, hG]

private theorem transport_eighth {D : StationaryModel} {X : ℝ} {f : Ω → ℝ}
    {π : Environment × GridOffset phaseRect → Ω}
    (hπ : MeasurePreserving π (jointLaw D phaseRect) (law D))
    (hf : Measurable f) (hi : Integrable (fun b => f b ^ 8) (law D))
    (hb : (∫ b, f b ^ 8 ∂law D) ≤ X) :
    Integrable (fun a => f (π a) ^ 8) (jointLaw D phaseRect) ∧
    (∫ a, f (π a) ^ 8 ∂jointLaw D phaseRect) ≤ X := by
  refine ⟨hπ.integrable_comp_of_integrable hi, ?_⟩
  have he := integral_map (μ := jointLaw D phaseRect) hπ.measurable.aemeasurable
    (f := fun b => f b ^ 8) (hf.pow_const 8).aestronglyMeasurable
  rw [hπ.map_eq] at he
  exact he.symm.trans_le hb

private theorem lifted_current_eighth {D : StationaryModel} {X : ℝ}
    {V : Axis → Ω → ℝ} (hv : ∀ i, Measurable (V i))
    (hi : ∀ i, Integrable (fun b => V i b ^ 8) (law D))
    (hb : ∀ i, (∫ b, V i b ^ 8 ∂law D) ≤ X) :
    Integrable (fun a => currentBudget (liftPhaseCurrent V) a ^ 8) (jointLaw D phaseRect) ∧
      (∫ a, currentBudget (liftPhaseCurrent V) a ^ 8 ∂jointLaw D phaseRect) ≤
        256 * (256 * X) := by
  let π := phaseStateOfOffset
  let f (i : Axis) (a : Environment × GridOffset phaseRect) :=
    ‖V i (π a)‖ + ‖V i (augTranslate (-step i) (π a))‖
  have hπ := measurePreserving_phaseStateOfOffset D
  have hm (i : Axis) : Measurable (f i) :=
    ((hv i).comp hπ.measurable).norm.add
      (((hv i).comp ((measurable_augTranslate (-step i)).comp hπ.measurable)).norm)
  have h (i : Axis) :
      Integrable (fun a => f i a ^ 8) (jointLaw D phaseRect) ∧
        (∫ a, f i a ^ 8 ∂jointLaw D phaseRect) ≤ 256 * X := by
    have hτ := (measurePreserving_augTranslate D (-step i)).comp hπ
    obtain ⟨hi₀, hb₀⟩ := transport_eighth hπ (hv i) (hi i) (hb i)
    obtain ⟨hi₁, hb₁⟩ := transport_eighth hτ (hv i) (hi i) (hb i)
    refine add_eighth ((hv i).comp hπ.measurable).norm
      ((hv i).comp hτ.measurable).norm ?_ ?_ ?_ ?_
    · simpa only [Real.norm_eq_abs, abs_pow_eight, Function.comp_apply] using hi₀
    · simpa only [Real.norm_eq_abs, abs_pow_eight, Function.comp_apply] using hi₁
    · simpa only [Real.norm_eq_abs, abs_pow_eight, Function.comp_apply] using hb₀
    · simpa only [Real.norm_eq_abs, abs_pow_eight, Function.comp_apply] using hb₁
  simp only [currentBudget, Fin.sum_univ_two, liftPhaseCurrent_translate]
  exact add_eighth (hm 0) (hm 1) (h 0).1 (h 1).1 (h 0).2 (h 1).2

/-- We estimate the entire time integral on $[0,mT]$ under the phase law.
The constant depends on $m$ and the common bound $C$ for the two
stationary eighth moments. -/
theorem exists_phase_occupation_eighth (D : StationaryModel)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {C m : ℝ} (hC : 0 < C) (hm : 0 < m) :
    ∃ B > (0 : ℝ), ∀ {T s : ℝ}, 1 ≤ T →
      ∀ (v : Ω → ℝ) (V : Axis → Ω → ℝ) (h : Ω → ℝ),
      (∀ i, Measurable (V i)) → Measurable h →
      (∀ b, v b = (∑ i, (V i (augTranslate (-step i) b) - V i b)) + h b) →
      (∀ i, Integrable (fun b => V i b ^ 8) (law D)) →
      Integrable (fun b => h b ^ 8) (law D) →
      (∀ i, (∫ b, V i b ^ 8 ∂law D) ≤ C * Real.log (2 + s) ^ 8) →
      (∫ b, h b ^ 8 ∂law D) ≤ C * T⁻¹ ^ 4 * Real.log (2 + s) ^ 8 →
      ∀ start : Lattice,
        (∫⁻ q, ⨆ t : Set.Icc (0 : ℝ) (m * T), ENNReal.ofReal
          (qfbCurrentOccupation phaseRect (v ∘ phaseStateOfOffset) q.1 start t.val q.2 ^ 8)
          ∂tiledAugmentedQuenchedLaw D phaseRect start) ≤
        ENNReal.ofReal (B * T ^ 4 * Real.log (2 + s) ^ 8) := by
  obtain ⟨A, hA, hdiv⟩ := exists_divergence_occupation_eighth_moment_le D phaseRect hrev
  let M := max 1 m
  have hM : 1 ≤ M := le_max_left _ _
  have hM₀ := hm.trans_le (show m ≤ M from le_max_right _ _)
  refine ⟨128 * (A * M ^ 4 * (256 * (256 * C)) + M ^ 8 * C), by positivity, ?_⟩
  intro T s hT v V h hV hh he hVi hhi hVb hhb start
  have hT₀ := zero_lt_one.trans_le hT
  have hMT : 1 ≤ M * T := one_le_mul_of_one_le_of_one_le hM hT
  let Φ := qfbCurrentDivergence phaseRect (liftPhaseCurrent V)
  let Ψ := h ∘ phaseStateOfOffset
  have hπ := measurePreserving_phaseStateOfOffset D
  have hW (i : Axis) : Measurable (liftPhaseCurrent V i) := (hV i).comp hπ.measurable
  have hΦ : Measurable Φ := by
    apply Finset.measurable_sum
    intro i _
    exact ((hW i).comp (measurePreserving_jointTranslate D phaseRect _).measurable).sub (hW i)
  have hΨ : Measurable Ψ := hh.comp hπ.measurable
  have heq : v ∘ phaseStateOfOffset = fun a => Φ a + Ψ a := by
    funext a
    simp only [Function.comp_apply, he, Φ, Ψ, qfbCurrentDivergence, liftPhaseCurrent_translate]
    rfl
  obtain ⟨hWI, hWB⟩ := lifted_current_eighth hV hVi hVb
  obtain ⟨hΨI, hΨB⟩ := transport_eighth hπ hh hhi hhb
  have hF := hdiv _ hW hWI start _ hMT
  have hG := lintegral_iSup_qfbCurrentOccupation_pow_eight_le_of_integrable D phaseRect
    Ψ hΨ hΨI start (zero_le_one.trans hMT)
  have hFG := lintegral_iSup_qfbCurrentOccupation_add_pow_eight_le D phaseRect
    Φ Ψ hΦ hΨ start (T := M * T)
  rw [heq]
  refine le_trans ?_ (hFG.trans ((mul_le_mul_right (add_le_add hF hG) 128).trans ?_))
  · apply lintegral_mono
    intro q
    apply iSup_le
    intro t
    have hle := mul_le_mul_of_nonneg_right (show m ≤ M from le_max_right _ _) hT₀.le
    let u : Set.Icc (0 : ℝ) (M * T) := ⟨t.val, t.property.1, t.property.2.trans hle⟩
    exact le_iSup (fun u : Set.Icc (0 : ℝ) (M * T) => ENNReal.ofReal
      (qfbCurrentOccupation phaseRect (fun a => Φ a + Ψ a) q.1 start u.val q.2 ^ 8)) u
  · have h₁ : 0 ≤ ∫ a, currentBudget (liftPhaseCurrent V) a ^ 8 ∂jointLaw D phaseRect :=
      integral_nonneg (fun a => by positivity)
    have h₂ : 0 ≤ ∫ a, Ψ a ^ 8 ∂jointLaw D phaseRect :=
      integral_nonneg (fun a => by positivity)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 128)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hWB (by positivity : 0 ≤ A * (M * T) ^ 4))
      (mul_le_mul_of_nonneg_left hΨB (by positivity : 0 ≤ (M * T) ^ 8)))
      (by norm_num : (0 : ℝ) ≤ 128)).trans_eq ?_
    field_simp

open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

private def planarOmittedForcingMap (R : ℝ) (p : Axis → ℝ) : FiniteRangeMap Ω ℝ :=
  let H := omittedHeightMap R
  (((H (-step 1)).pair (H (-step 0))).pair ((H (-step 0 - step 1)).pair (H 0))).map
    (fun v => (p 0 + p 1) * (v.1.1 - v.1.2) + (p 0 - p 1) * (v.2.1 - v.2.2))

theorem measurable_planarOmittedForcing (R : ℝ) (p : Axis → ℝ) :
    Measurable (planarOmittedForcing R p) :=
  (planarOmittedForcingMap R p).measurable_toFun

theorem planarOmittedForcing_memLp (D : StationaryModel) (R : ℝ) (p : Axis → ℝ) (q : ℝ≥0∞) :
    MemLp (planarOmittedForcing R p) q (law D) :=
  (planarOmittedForcingMap R p).memLp_comp _ id

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height) (hS : CoherentE3Input D)

include S hS

/-- The maximal estimate of Lemma 6.14 for the omitted forcing. We take
the supremum over the full interval of physical time. -/
theorem exists_planarOmittedForcing_eighth
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {K m : ℝ} (hK : 0 < K) (hm : 0 < m) :
    ∃ B > (0 : ℝ), ∀ {R T s : ℝ}, 1 ≤ R → 1 ≤ T → 1 ≤ s →
      1 + Real.log (2 + R) ≤ K * s ^ 2 →
      |Real.log (Real.sqrt T / R)| ≤ K * Real.log (2 + s) →
      ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ^ 2 = 1 →
      ∀ start : Lattice,
        (∫⁻ q, ⨆ t : Set.Icc (0 : ℝ) (m * T), ENNReal.ofReal
          (qfbCurrentOccupation phaseRect (planarOmittedForcing R p.ofLp ∘ phaseStateOfOffset)
            q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start) ≤
        ENNReal.ofReal (B * T ^ 4 * Real.log (2 + s) ^ 8) := by
  obtain ⟨C, hC, hdecomp⟩ := exists_planarOmittedForcing_decomposition S hS hK
  obtain ⟨B, hB, hbound⟩ := exists_phase_occupation_eighth D hrev hC hm
  refine ⟨B, hB, ?_⟩
  intro R T s hR hT hs hl h p hp
  obtain ⟨V, g, hV, hg, he, hVi, hgi, hVb, hgb⟩ := hdecomp hR hT hs hl h p hp
  exact hbound hT _ V g hV hg he hVi hgi hVb hgb


end
end SquareIce.FiniteCell.ShortInterval
