import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Conditional
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import SquareIce.Analysis.Comparison.CellShortInterval

/-!
# Expected energy across a protected change of cutoff

On the protected event the streams differ by a constant. The linear term
in the corresponding shear is centred. The quadratic term uses the flux
block, and Cauchy--Schwarz controls the contribution of the complement.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace SquareIce.FiniteCell.ShortInterval

open Perturbation

theorem integral_mul_eq_zero_of_condIndepFun
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [_hΩ : @StandardBorelSpace Ω m₀] {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : @Measure Ω m₀} [IsFiniteMeasure μ] {c f : Ω → ℝ}
    (hc : @Measurable Ω ℝ m₀ _ c) (hf : @Measurable Ω ℝ m₀ _ f)
    (hci : Integrable c μ)
    (hi : Integrable (fun ω => c ω * f ω) μ)
    (hind : CondIndepFun m hm c f μ) (hcentre : μ[c | m] =ᵐ[μ] 0) :
    (∫ ω, c ω * f ω ∂μ) = 0 := by
  let _ : MeasurableSpace Ω := m₀
  have hmap := (condIndepFun_iff_map_prod_eq_prod_map_map (mΩ := m₀) (hm' := hm) (μ := μ) hc hf).mp hind
  have hmean : μ[c | m] =ᵐ[μ.trim hm] 0 :=
    StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm stronglyMeasurable_condExp
      stronglyMeasurable_const hcentre
  have hzero : μ[(fun ω => c ω * f ω) | m] =ᵐ[μ.trim hm] 0 := by
    filter_upwards [hmap, hmean, condExp_ae_eq_trim_integral_condExpKernel hm hci,
      condExp_ae_eq_trim_integral_condExpKernel hm hi] with ω hindω hcω hciω hiω
    let κ := condExpKernel μ m
    rw [Kernel.prod_apply, Kernel.map_apply _ (hc.prodMk hf), Kernel.map_apply _ hc,
      Kernel.map_apply _ hf] at hindω
    rw [hiω]
    calc
      _ = ∫ v : ℝ × ℝ, v.1 * v.2 ∂(κ ω).map (fun u => (c u, f u)) := by
        exact (integral_map_of_stronglyMeasurable (μ := κ ω) (hc.prodMk hf)
          (f := fun v : ℝ × ℝ => v.1 * v.2)
          (measurable_fst.mul measurable_snd).stronglyMeasurable).symm
      _ = (∫ u, c u ∂κ ω) * (∫ u, f u ∂κ ω) := by
        change (∫ v : ℝ × ℝ, v.1 * v.2 ∂(condExpKernel μ m ω).map (fun u => (c u, f u))) = _
        rw [hindω]
        calc
          _ = (∫ u : ℝ, u ∂(κ ω).map c) * (∫ u : ℝ, u ∂(κ ω).map f) :=
            integral_prod_mul id id
          _ = _ := congrArg₂ (· * ·)
            (integral_map_of_stronglyMeasurable (μ := κ ω) hc stronglyMeasurable_id)
            (integral_map_of_stronglyMeasurable (μ := κ ω) hf stronglyMeasurable_id)
      _ = 0 := by
        have h := hciω.symm.trans hcω
        change (∫ u, c u ∂κ ω) = 0 at h
        rw [h, zero_mul]
  calc
    _ = ∫ ω, μ[(fun u => c u * f u) | m] ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, μ[(fun u => c u * f u) | m] ω ∂μ.trim hm :=
      integral_trim hm stronglyMeasurable_condExp
    _ = 0 := by rw [integral_congr_ae hzero, Pi.zero_def, integral_zero]

private theorem integral_restrict_le_l2_mul_sqrt_measure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f 2 μ) {G : Set Ω} (hG : MeasurableSet G) :
    (∫ ω in G, f ω ∂μ) ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (μ.real G) := by
  let g : Ω → ℝ := G.indicator (fun _ => 1)
  have hg : MemLp g 2 μ := (memLp_const (1 : ℝ)).indicator hG
  have hpos : 0 ≤ᵐ[μ] g := ae_of_all _ fun ω => by
    by_cases hω : ω ∈ G <;> simp [g, hω]
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (f := fun ω => ‖f ω‖) (g := g) (ae_of_all _ fun ω => norm_nonneg (f ω)) hpos
    (by simpa only [ENNReal.ofReal_ofNat] using hf.norm)
    (by simpa only [ENNReal.ofReal_ofNat] using hg)
  have hprod : (fun ω => ‖f ω‖ * g ω) = G.indicator (fun ω => ‖f ω‖) := by
    funext ω
    by_cases hω : ω ∈ G <;> simp [g, hω]
  have hgpow : (fun ω => g ω ^ (2 : ℝ)) = g := by
    funext ω
    by_cases hω : ω ∈ G <;> simp [g, hω]
  have hgi : (∫ ω, g ω ∂μ) = μ.real G := integral_indicator_one hG
  rw [hprod, integral_indicator hG, hgpow, hgi, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow] at hcs
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hcs
  change (∫ ω in G, ‖f ω‖ ∂μ) ≤ _ at hcs
  exact (setIntegral_mono_ae (hf.integrable (by norm_num)).restrict
    (hf.norm.integrable (by norm_num)).restrict (ae_of_all _ fun ω => le_abs_self (f ω))).trans hcs

/-- The expected energy increment at the old normalization. The first term
is the quadratic contribution on the protected event, and the second term
uses the second moment of the full energy increment. -/
theorem integral_normalized_cutoff_quadratic_change_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (A A' : Ω → Mat) (c : Ω → ℝ) {G : Set Ω} (hG : MeasurableSet G)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (p q : Plane) :
    let x := datumCoord (normalizedDatum s p q)
    let L := fun ω => c ω * (star x ⬝ᵥ
      ((shearGeneratorᴴ * A ω + A ω * shearGenerator) *ᵥ x))
    let Δ := fun ω => star x ⬝ᵥ (A' ω *ᵥ x) - star x ⬝ᵥ (A ω *ᵥ x)
    (∀ ω ∈ G, A' ω = (shearMatrix (c ω))ᴴ * A ω * shearMatrix (c ω)) →
    (∀ ω ∈ G, ∀ v : Plane, star (fluxCoord v) ⬝ᵥ (A ω *ᵥ fluxCoord v) ≤
      ν⁻¹ * planeNormSq v) →
    Integrable L (μ.restrict G) → (∫ ω in G, L ω ∂μ) = 0 →
    MemLp c 2 μ → MemLp Δ 2 μ →
    (∫ ω, Δ ω ∂μ) ≤ (4 * ν⁻¹ / s) * planeNormSq p * (∫ ω, c ω ^ 2 ∂μ) +
      Real.sqrt (∫ ω, Δ ω ^ 2 ∂μ) * Real.sqrt (μ.real Gᶜ) := by
  intro x L Δ hA hqq hLi hL hc hΔ
  let K := (4 * ν⁻¹ / s) * planeNormSq p
  have hK : 0 ≤ K := mul_nonneg (by positivity) (planeNormSq_nonneg p)
  have hc2 := hc.integrable_sq
  have hΔi := hΔ.integrable (by norm_num)
  have hgood : (∫ ω in G, Δ ω ∂μ) ≤ K * (∫ ω, c ω ^ 2 ∂μ) := by
    calc
      _ ≤ ∫ ω in G, (L ω + K * c ω ^ 2) ∂μ := by
        apply setIntegral_mono_on hΔi.restrict (hLi.add (hc2.const_mul K).restrict) hG
        intro ω hω
        change star x ⬝ᵥ (A' ω *ᵥ x) - star x ⬝ᵥ (A ω *ᵥ x) ≤ L ω + K * c ω ^ 2
        rw [hA ω hω, gauged_dotProduct_expand, add_assoc, add_sub_cancel_left]
        have hQ := secondOrder_normalized_le hs (A ω) p q (hqq ω hω)
        have hmul := mul_le_mul_of_nonneg_left hQ (sq_nonneg (c ω))
        change c ω ^ 2 * (star x ⬝ᵥ ((shearGeneratorᴴ * A ω * shearGenerator) *ᵥ x)) ≤
          c ω ^ 2 * K at hmul
        exact add_le_add (le_refl (L ω)) (hmul.trans_eq (mul_comm _ _))
      _ = K * (∫ ω in G, c ω ^ 2 ∂μ) := by
        rw [integral_add hLi (hc2.const_mul K).restrict, hL, zero_add, integral_const_mul]
      _ ≤ K * (∫ ω, c ω ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hc2
          (ae_of_all _ fun ω => sq_nonneg (c ω))) hK
  rw [← integral_add_compl hG hΔi]
  exact add_le_add hgood (integral_restrict_le_l2_mul_sqrt_measure hΔ hG.compl)

/-- The initial expected-energy comparison with the oscillation error
integrated over the whole law. Conditional centering removes the linear
term in the constant-height comparison. -/
theorem integral_normalized_cutoff_quadratic_change_le_of_oscillation
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [_hΩ : @StandardBorelSpace Ω m₀]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) {μ : @Measure Ω m₀} [IsFiniteMeasure μ]
    (A A' : Ω → Mat) (c e : Ω → ℝ) {ν s : ℝ} (_hν : 0 < ν) (hs : 0 < s)
    (p q : Plane) :
    let x := datumCoord (normalizedDatum s p q)
    let f (ω : Ω) := star x ⬝ᵥ ((shearGeneratorᴴ * A ω + A ω * shearGenerator) *ᵥ x)
    let Δ (ω : Ω) := star x ⬝ᵥ (A' ω *ᵥ x) - star x ⬝ᵥ (A ω *ᵥ x)
    (∀ ω, star x ⬝ᵥ (A' ω *ᵥ x) ≤
      star x ⬝ᵥ (((shearMatrix (c ω))ᴴ * A ω * shearMatrix (c ω)) *ᵥ x) + e ω) →
    (∀ ω v, star (fluxCoord v) ⬝ᵥ (A ω *ᵥ fluxCoord v) ≤ ν⁻¹ * planeNormSq v) →
    @Measurable Ω ℝ m₀ _ c → @Measurable Ω ℝ m₀ _ f →
    CondIndepFun m hm c f μ → μ[c | m] =ᵐ[μ] 0 →
    MemLp c 2 μ → Integrable (fun ω => c ω * f ω) μ → Integrable e μ → Integrable Δ μ →
    (∫ ω, Δ ω ∂μ) ≤ (4 * ν⁻¹ / s) * planeNormSq p * (∫ ω, c ω ^ 2 ∂μ) + ∫ ω, e ω ∂μ := by
  intro x f Δ hA hqq hcm hfm hind hmean hc hL he hΔ
  let _ : MeasurableSpace Ω := m₀
  let K := (4 * ν⁻¹ / s) * planeNormSq p
  have hcentre := integral_mul_eq_zero_of_condIndepFun hm hcm hfm
    (hc.integrable (by norm_num)) hL hind hmean
  have hc₂ := hc.integrable_sq.const_mul K
  calc
    _ ≤ ∫ ω, (c ω * f ω + K * c ω ^ 2) + e ω ∂μ := by
      apply integral_mono hΔ ((hL.add hc₂).add he)
      intro ω
      have h := sub_le_sub_right (hA ω) (star x ⬝ᵥ (A ω *ᵥ x))
      rw [gauged_dotProduct_expand] at h
      have hquad := mul_le_mul_of_nonneg_left
        (secondOrder_normalized_le hs (A ω) p q (hqq ω)) (sq_nonneg (c ω))
      change c ω ^ 2 * (star x ⬝ᵥ ((shearGeneratorᴴ * A ω * shearGenerator) *ᵥ x)) ≤
        c ω ^ 2 * K at hquad
      calc
        Δ ω ≤ c ω * f ω +
            c ω ^ 2 * (star x ⬝ᵥ ((shearGeneratorᴴ * A ω * shearGenerator) *ᵥ x)) + e ω := by
          refine h.trans_eq ?_
          dsimp only [f]
          ring
        _ ≤ _ := by
          change _ ≤ c ω * f ω + K * c ω ^ 2 + e ω
          exact add_le_add (add_le_add le_rfl (hquad.trans_eq (mul_comm _ _))) le_rfl
    _ = (∫ ω, c ω * f ω + K * c ω ^ 2 ∂μ) + ∫ ω, e ω ∂μ := integral_add (hL.add hc₂) he
    _ = ((∫ ω, c ω * f ω ∂μ) + ∫ ω, K * c ω ^ 2 ∂μ) + ∫ ω, e ω ∂μ :=
      congrArg (fun a : ℝ => a + ∫ ω, e ω ∂μ) (integral_add hL hc₂)
    _ = _ := by rw [hcentre, zero_add, integral_const_mul]

/-- The protected shear term cancels when the increment is centred given
the event, the old matrix and the datum. -/
theorem setIntegral_mul_eq_zero_of_condExp_eq_zero
    {Ω : Type*} {m₀ m : MeasurableSpace Ω} {μ : @Measure Ω m₀} [IsFiniteMeasure μ]
    (hm : m ≤ m₀) {G : Set Ω} (hG : MeasurableSet[m] G)
    {c L : Ω → ℝ} (hL : StronglyMeasurable[m] L) (hc : Integrable c μ)
    (hcL : IntegrableOn (fun ω => c ω * L ω) G μ)
    (hcenter : μ[c | m] =ᵐ[μ] 0) :
    (∫ ω in G, c ω * L ω ∂μ) = 0 := by
  let B := G.indicator L
  have hB : StronglyMeasurable[m] B := hL.indicator hG
  have heq : (fun ω => c ω * B ω) = G.indicator (fun ω => c ω * L ω) := by
    funext ω
    by_cases hω : ω ∈ G <;> simp [B, hω]
  have hi : Integrable (c * B) μ := by
    change Integrable (fun ω => c ω * B ω) μ
    rw [heq]
    exact hcL.integrable_indicator (hm G hG)
  have hce := condExp_mul_of_stronglyMeasurable_right hB hi hc
  have hz : μ[(c * B) | m] =ᵐ[μ] (0 : Ω → ℝ) := by
    filter_upwards [hce, hcenter] with ω h₁ h₂
    simpa only [Pi.mul_apply, h₂, Pi.zero_apply, zero_mul] using h₁
  calc
    _ = ∫ ω, (c * B) ω ∂μ := by
      change _ = ∫ ω, c ω * B ω ∂μ
      rw [heq, integral_indicator (hm G hG)]
    _ = ∫ ω, (μ[(c * B) | m]) ω ∂μ := (integral_condExp hm).symm
    _ = 0 := by rw [integral_congr_ae hz]; simp

/-- The expected change of the normalized cell energy when the integrated
linear term vanishes on the event of constant cutoff increment. -/
theorem abs_integral_normalized_cutoff_quadratic_change_le_of_setIntegral_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : Set Ω} (hG₀ : MeasurableSet G)
    (A A' : Ω → Mat) (c : Ω → ℝ) {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s)
    (p q : Ω → Plane) :
    let x ω := datumCoord (normalizedDatum s (p ω) (q ω))
    let L ω := star (x ω) ⬝ᵥ ((shearGeneratorᴴ * A ω + A ω * shearGenerator) *ᵥ x ω)
    let Δ ω := star (x ω) ⬝ᵥ (A' ω *ᵥ x ω) - star (x ω) ⬝ᵥ (A ω *ᵥ x ω)
    (∀ ω ∈ G, A' ω = (shearMatrix (c ω))ᴴ * A ω * shearMatrix (c ω)) →
    (∀ ω ∈ G, ∀ v : Plane, let E := star (fluxCoord v) ⬝ᵥ (A ω *ᵥ fluxCoord v)
      0 ≤ E ∧ E ≤ ν⁻¹ * planeNormSq v) →
    IntegrableOn (fun ω => c ω * L ω) G μ →
    (∫ ω in G, c ω * L ω ∂μ) = 0 →
    Integrable (fun ω => c ω ^ 2 * planeNormSq (p ω)) μ →
    MemLp Δ 2 μ →
    |∫ ω, Δ ω ∂μ| ≤ (4 * ν⁻¹ / s) * (∫ ω, c ω ^ 2 * planeNormSq (p ω) ∂μ) +
      Real.sqrt (∫ ω, Δ ω ^ 2 ∂μ) * Real.sqrt (μ.real Gᶜ) := by
  intro x L Δ hA hqq hLi hLzero hmoment hΔ
  let k := 4 * ν⁻¹ / s
  let f ω := c ω ^ 2 * planeNormSq (p ω)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hΔi := hΔ.integrable (by norm_num)
  have hfx (ω : Ω) : 0 ≤ f ω := mul_nonneg (sq_nonneg _) (planeNormSq_nonneg _)
  have hbounds (ω : Ω) (hω : ω ∈ G) :
      c ω * L ω ≤ Δ ω ∧ Δ ω ≤ c ω * L ω + k * f ω := by
    let Q := star (x ω) ⬝ᵥ ((shearGeneratorᴴ * A ω * shearGenerator) *ᵥ x ω)
    have hQnon : 0 ≤ Q := by
      dsimp only [Q, x]
      rw [secondOrder_datumCoord]
      exact (hqq ω hω _).1
    have hQle : Q ≤ k * planeNormSq (p ω) :=
      secondOrder_normalized_le hs (A ω) (p ω) (q ω) fun v => (hqq ω hω v).2
    have hΔeq : Δ ω = c ω * L ω + c ω ^ 2 * Q := by
      dsimp only [Δ, L, Q]
      rw [hA ω hω, gauged_dotProduct_expand, add_assoc, add_sub_cancel_left]
    have hquad := mul_le_mul_of_nonneg_left hQle (sq_nonneg (c ω))
    have hquad' : c ω ^ 2 * Q ≤ k * f ω := by
      exact hquad.trans_eq (by dsimp only [f]; ring)
    rw [hΔeq]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hQnon),
      add_le_add (le_refl _) hquad'⟩
  have hGnon : 0 ≤ ∫ ω in G, Δ ω ∂μ := by
    rw [← hLzero]
    exact setIntegral_mono_on hLi hΔi.restrict hG₀ fun ω hω => (hbounds ω hω).1
  have hGle : (∫ ω in G, Δ ω ∂μ) ≤ k * ∫ ω, f ω ∂μ := by
    calc
      _ ≤ ∫ ω in G, (c ω * L ω + k * f ω) ∂μ :=
        setIntegral_mono_on hΔi.restrict (hLi.add (hmoment.const_mul k).restrict) hG₀
          fun ω hω => (hbounds ω hω).2
      _ = k * ∫ ω in G, f ω ∂μ := by
        rw [integral_add hLi (hmoment.const_mul k).restrict, hLzero, zero_add, integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hmoment (ae_of_all _ hfx)) hk
  have hbad : |∫ ω in Gᶜ, Δ ω ∂μ| ≤ Real.sqrt (∫ ω, Δ ω ^ 2 ∂μ) * Real.sqrt (μ.real Gᶜ) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [Real.norm_eq_abs, sq_abs] using
      @integral_restrict_le_l2_mul_sqrt_measure Ω _ μ _ _ hΔ.norm Gᶜ hG₀.compl
  rw [← integral_add_compl hG₀ hΔi]
  exact (abs_add_le _ _).trans (add_le_add ((abs_of_nonneg hGnon).trans_le hGle) hbad)

/-- Expected change of the old normalized energy evaluated at a random datum.
The conditioning may retain both the old matrix and the datum. -/
theorem abs_integral_normalized_cutoff_quadratic_change_le
    {Ω : Type*} {m₀ m : MeasurableSpace Ω} {μ : @Measure Ω m₀} [IsFiniteMeasure μ]
    (hm : m ≤ m₀) {G : Set Ω} (hG : MeasurableSet[m] G)
    (A A' : Ω → Mat) (c : Ω → ℝ) {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s)
    (p q : Ω → Plane) :
    let x ω := datumCoord (normalizedDatum s (p ω) (q ω))
    let L ω := star (x ω) ⬝ᵥ ((shearGeneratorᴴ * A ω + A ω * shearGenerator) *ᵥ x ω)
    let Δ ω := star (x ω) ⬝ᵥ (A' ω *ᵥ x ω) - star (x ω) ⬝ᵥ (A ω *ᵥ x ω)
    (∀ ω ∈ G, A' ω = (shearMatrix (c ω))ᴴ * A ω * shearMatrix (c ω)) →
    (∀ ω ∈ G, ∀ v : Plane, let E := star (fluxCoord v) ⬝ᵥ (A ω *ᵥ fluxCoord v)
      0 ≤ E ∧ E ≤ ν⁻¹ * planeNormSq v) →
    StronglyMeasurable[m] L → IntegrableOn (fun ω => c ω * L ω) G μ →
    Integrable c μ → μ[c | m] =ᵐ[μ] 0 →
    Integrable (fun ω => c ω ^ 2 * planeNormSq (p ω)) μ →
    MemLp Δ 2 μ →
    |∫ ω, Δ ω ∂μ| ≤ (4 * ν⁻¹ / s) * (∫ ω, c ω ^ 2 * planeNormSq (p ω) ∂μ) +
      Real.sqrt (∫ ω, Δ ω ^ 2 ∂μ) * Real.sqrt (μ.real Gᶜ) := by
  intro x L Δ hA hqq hLm hLi hc hcenter hmoment hΔ
  exact @abs_integral_normalized_cutoff_quadratic_change_le_of_setIntegral_zero
    Ω m₀ μ _ G (hm G hG)
    A A' c ν s hν hs p q hA hqq hLi
    (setIntegral_mul_eq_zero_of_condExp_eq_zero hm hG hLm hc hLi hcenter) hmoment hΔ

end SquareIce.FiniteCell.ShortInterval
