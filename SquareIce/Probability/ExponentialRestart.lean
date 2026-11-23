/-
Fixed-time memorylessness for exponential renewal clocks.

The product-section argument is new to this project. The Erlang-density and
exponential-survival calculations used below are adapted from mechanisms in
facebookresearch/atlas-lean at commit
640a566a380c30f7eaa05a9349e635d32ca710bf (Apache-2.0), re-proved here for
Lean 4.33.1. Nothing from atlas is imported.

This file does not assert `HasIndepIncrements`, a fixed-time Poisson law, or a
square-ice subordination theorem.
-/
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace SquareIce.PoissonRestart

/-- The `n`-th arrival, with the zero-th arrival at time zero. -/
noncomputable def arrival {Ω : Type*} (T : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, T i ω

/-- The event that the next gap after the `k`-th arrival straddles `s`. -/
def straddleEvent {Ω : Type*} (T : ℕ → Ω → ℝ) (s : ℝ) (k : ℕ) : Set Ω :=
  {ω | arrival T k ω ≤ s ∧ s < arrival T (k + 1) ω}

/-- The overshoot beyond `s` of the first arrival after the `k`-th one. -/
noncomputable def overshoot {Ω : Type*} (T : ℕ → Ω → ℝ) (s : ℝ) (k : ℕ)
    (ω : Ω) : ℝ := arrival T (k + 1) ω - s

lemma measurable_arrival {Ω : Type*} [MeasurableSpace Ω] {T : ℕ → Ω → ℝ}
    (hT : ∀ i, Measurable (T i)) (n : ℕ) : Measurable (arrival T n) := by
  unfold arrival
  fun_prop

lemma measurableSet_straddleEvent {Ω : Type*} [MeasurableSpace Ω] {T : ℕ → Ω → ℝ}
    (hT : ∀ i, Measurable (T i)) (s : ℝ) (k : ℕ) :
    MeasurableSet (straddleEvent T s k) := by
  exact (measurableSet_le (measurable_arrival hT k) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_arrival hT (k + 1)))

lemma measurable_overshoot {Ω : Type*} [MeasurableSpace Ω] {T : ℕ → Ω → ℝ}
    (hT : ∀ i, Measurable (T i)) (s : ℝ) (k : ℕ) :
    Measurable (overshoot T s k) := by
  exact (measurable_arrival hT (k + 1)).sub measurable_const

/-- Public exponential survival, expressed directly as a measure of `Ioi`. -/
lemma expMeasure_Ioi {r u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) :
    expMeasure r (Ioi u) = ENNReal.ofReal (Real.exp (-(r * u))) := by
  have := isProbabilityMeasure_expMeasure hr
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  change (expMeasure r).real (Ioi u) = _
  have huniv : (expMeasure r).real univ = 1 := by simp [measureReal_def]
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, huniv,
    ← cdf_eq_real, cdf_expMeasure_eq hr, if_pos hu]
  ring

/-- The elementary shift identity for a real-valued exponential next gap. -/
lemma expMeasure_straddle_section {r s u x : ℝ} (hr : 0 < r) (hu : 0 ≤ u) :
    expMeasure r {y | x ≤ s ∧ s < x + y ∧ u < x + y - s} =
      ENNReal.ofReal (Real.exp (-(r * u))) *
        expMeasure r {y | x ≤ s ∧ s < x + y} := by
  by_cases hx : x ≤ s
  · have h₁ : {y : ℝ | x ≤ s ∧ s < x + y ∧ u < x + y - s} = Ioi (s + u - x) := by
      ext y
      simp only [mem_ofPred_eq, mem_Ioi]
      constructor
      · rintro ⟨-, -, h⟩
        linarith
      · intro h
        exact ⟨hx, by linarith, by linarith⟩
    have h₀ : {y : ℝ | x ≤ s ∧ s < x + y} = Ioi (s - x) := by
      ext y
      simp only [mem_ofPred_eq, mem_Ioi]
      constructor
      · rintro ⟨-, h⟩
        linarith
      · intro h
        exact ⟨hx, by linarith⟩
    rw [h₁, h₀, expMeasure_Ioi hr (by linarith), expMeasure_Ioi hr (by linarith),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  · have h₁ : {y : ℝ | x ≤ s ∧ s < x + y ∧ u < x + y - s} = ∅ := by
      ext y
      simp [hx]
    have h₀ : {y : ℝ | x ≤ s ∧ s < x + y} = ∅ := by
      ext y
      simp [hx]
    simp [h₁, h₀]

/-- **Abstract fixed-time renewal cylinder.** A next exponential gap independent
of the past/`S` pair has memoryless overshoot after deterministic `s`, jointly
with every measurable past cylinder `B`. This is a product-section statement,
not an assertion about unrelated marginal laws. -/
theorem measure_straddle_pastCylinder_Ioi
    {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → 𝓧} {S Y : Ω → ℝ} {r s u : ℝ}
    (hr : 0 < r) (_hs : 0 ≤ s) (hu : 0 ≤ u)
    (hW : Measurable W) (hS : Measurable S) (_hY : Measurable Y)
    (hYlaw : HasLaw Y (expMeasure r) P)
    (hind : IndepFun (fun ω ↦ (W ω, S ω)) Y P)
    (B : Set 𝓧) (hB : MeasurableSet B) :
    P {ω | W ω ∈ B ∧ S ω ≤ s ∧ s < S ω + Y ω ∧ u < S ω + Y ω - s} =
      ENNReal.ofReal (Real.exp (-(r * u))) *
        P {ω | W ω ∈ B ∧ S ω ≤ s ∧ s < S ω + Y ω} := by
  have := isProbabilityMeasure_expMeasure hr
  let X : Ω → 𝓧 × ℝ := fun ω ↦ (W ω, S ω)
  let μ : Measure (𝓧 × ℝ) := P.map X
  let D₀ : Set ((𝓧 × ℝ) × ℝ) :=
    {q | q.1.1 ∈ B ∧ q.1.2 ≤ s ∧ s < q.1.2 + q.2}
  let Dᵤ : Set ((𝓧 × ℝ) × ℝ) :=
    {q | q.1.1 ∈ B ∧ q.1.2 ≤ s ∧ s < q.1.2 + q.2 ∧
      u < q.1.2 + q.2 - s}
  have hX : HasLaw X μ P := ⟨(hW.prodMk hS).aemeasurable, rfl⟩
  have hp : HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod (expMeasure r)) P :=
    hind.hasLaw_prod hX hYlaw
  have hD₀ : MeasurableSet D₀ := by dsimp [D₀]; measurability
  have hDᵤ : MeasurableSet Dᵤ := by dsimp [Dᵤ]; measurability
  have hsection (x : 𝓧 × ℝ) :
      (expMeasure r) {y | (x, y) ∈ Dᵤ} =
        ENNReal.ofReal (Real.exp (-(r * u))) *
          (expMeasure r) {y | (x, y) ∈ D₀} := by
    by_cases hx : x.1 ∈ B
    · simpa only [Dᵤ, D₀, mem_ofPred_eq, hx, true_and] using
        (expMeasure_straddle_section (s := s) (x := x.2) hr hu)
    · have h₁ : {y : ℝ | (x, y) ∈ Dᵤ} = ∅ := by ext y; simp [Dᵤ, hx]
      have h₀ : {y : ℝ | (x, y) ∈ D₀} = ∅ := by ext y; simp [D₀, hx]
      simp [h₁, h₀]
  calc
    P {ω | W ω ∈ B ∧ S ω ≤ s ∧ s < S ω + Y ω ∧ u < S ω + Y ω - s} =
        (μ.prod (expMeasure r)) Dᵤ := hp.measure_eq hDᵤ
    _ = ∫⁻ x, (expMeasure r) {y | (x, y) ∈ Dᵤ} ∂μ := Measure.prod_apply hDᵤ
    _ = ∫⁻ x, ENNReal.ofReal (Real.exp (-(r * u))) *
          (expMeasure r) {y | (x, y) ∈ D₀} ∂μ := by simp_rw [hsection]
    _ = ENNReal.ofReal (Real.exp (-(r * u))) *
          (μ.prod (expMeasure r)) D₀ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      exact (Measure.prod_apply hD₀).symm
    _ = ENNReal.ofReal (Real.exp (-(r * u))) *
        P {ω | W ω ∈ B ∧ S ω ≤ s ∧ s < S ω + Y ω} := by
      rw [hp.measure_eq hD₀]

/-- All gaps strictly before the `k`-th arrival, indexed by the actual finite
subset `range k` rather than by a reindexed arbitrary sample. -/
def gapPrefix {Ω : Type*} (T : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ↥(Finset.range k) → ℝ := fun i ↦ T i ω

lemma measurable_gapPrefix {Ω : Type*} [MeasurableSpace Ω] {T : ℕ → Ω → ℝ}
    (hT : ∀ i, Measurable (T i)) (k : ℕ) : Measurable (gapPrefix T k) := by
  exact measurable_pi_lambda _ fun i ↦ hT i

lemma arrival_succ {Ω : Type*} (T : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    arrival T (k + 1) ω = arrival T k ω + T k ω := by
  simp [arrival, Finset.sum_range_succ]

/-- The complete prefix and current arrival are independent of the next gap. -/
lemma indepFun_gapPrefix_arrival_next
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}
    (hT : ∀ i, Measurable (T i)) (hind : iIndepFun T P) (k : ℕ) :
    IndepFun (fun ω ↦ (gapPrefix T k ω, arrival T k ω)) (T k) P := by
  unfold gapPrefix
  let V : Ω → (↥(Finset.range k) → ℝ) := fun ω i ↦ T i ω
  let Q : Ω → (({k} : Finset ℕ) → ℝ) := fun ω i ↦ T i ω
  have hi : IndepFun V Q P := by
    exact hind.indepFun_finset (Finset.range k) {k} (by simp) hT
  have hleft : Measurable (fun v : (↥(Finset.range k) → ℝ) ↦ (v, ∑ i, v i)) := by
    fun_prop
  have hright : Measurable (fun v : (({k} : Finset ℕ) → ℝ) ↦
      v ⟨k, Finset.mem_singleton_self k⟩) := by fun_prop
  have hc := hi.comp hleft hright
  have hsum (ω : Ω) : (∑ i : ↥(Finset.range k), T i ω) = arrival T k ω := by
    simpa [arrival] using (Finset.sum_coe_sort (Finset.range k) (fun i ↦ T i ω))
  simpa only [Function.comp_def, V, Q, gapPrefix, hsum] using hc

/-- The abstract renewal-cylinder theorem specialized to the entire genuine
prefix of an independent exponential arrival sequence. -/
theorem measure_arrival_straddle_prefix_Ioi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s u : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ)
    (B : Set (↥(Finset.range k) → ℝ)) (hB : MeasurableSet B) :
    P {ω | gapPrefix T k ω ∈ B ∧ arrival T k ω ≤ s ∧
        s < arrival T (k + 1) ω ∧ u < overshoot T s k ω} =
      ENNReal.ofReal (Real.exp (-(r * u))) *
        P {ω | gapPrefix T k ω ∈ B ∧ arrival T k ω ≤ s ∧
          s < arrival T (k + 1) ω} := by
  have h := measure_straddle_pastCylinder_Ioi
    (W := gapPrefix T k) (S := arrival T k) (Y := T k)
    hr hs hu (measurable_gapPrefix hTm k) (measurable_arrival hTm k) (hTm k)
    (hTlaw k) (indepFun_gapPrefix_arrival_next hTm hind k) B hB
  simpa only [arrival_succ, overshoot] using h

/-- Unconditional probability of the straddling event together with an
 overshoot tail, with the prefix cylinder suppressed. -/
lemma measure_straddle_overshoot_Ioi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s u : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ) :
    P (straddleEvent T s k ∩ (overshoot T s k) ⁻¹' Ioi u) =
      ENNReal.ofReal (Real.exp (-(r * u))) * P (straddleEvent T s k) := by
  have h := measure_arrival_straddle_prefix_Ioi hr hs hu hTm hTlaw hind k Set.univ
    MeasurableSet.univ
  have h₁ : {ω | gapPrefix T k ω ∈ (Set.univ : Set (↥(Finset.range k) → ℝ)) ∧
      arrival T k ω ≤ s ∧ s < arrival T (k + 1) ω ∧ u < overshoot T s k ω} =
      straddleEvent T s k ∩ (overshoot T s k) ⁻¹' Ioi u := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ, true_and, mem_inter_iff, mem_preimage, mem_Ioi,
      straddleEvent]
    tauto
  have h₀ : {ω | gapPrefix T k ω ∈ (Set.univ : Set (↥(Finset.range k) → ℝ)) ∧
      arrival T k ω ≤ s ∧ s < arrival T (k + 1) ω} = straddleEvent T s k := by
    ext ω
    simp [straddleEvent]
  rwa [h₁, h₀] at h

/-- Conditional overshoot tail on an explicitly measured, nonnull straddling
event. -/
lemma cond_overshoot_Ioi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s u : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ)
    (hE : P (straddleEvent T s k) ≠ 0) :
    P[|straddleEvent T s k] ((overshoot T s k) ⁻¹' Ioi u) =
      ENNReal.ofReal (Real.exp (-(r * u))) := by
  rw [ProbabilityTheory.cond_apply (measurableSet_straddleEvent hTm s k),
    measure_straddle_overshoot_Ioi hr hs hu hTm hTlaw hind]
  calc
    (P (straddleEvent T s k))⁻¹ *
        (ENNReal.ofReal (Real.exp (-(r * u))) * P (straddleEvent T s k)) =
      ENNReal.ofReal (Real.exp (-(r * u))) *
        ((P (straddleEvent T s k))⁻¹ * P (straddleEvent T s k)) := by ac_rfl
    _ = ENNReal.ofReal (Real.exp (-(r * u))) := by
      rw [ENNReal.inv_mul_cancel hE (measure_ne_top _ _), mul_one]

/-- Exponential measure on a closed lower interval. -/
lemma expMeasure_Iic {r : ℝ} (hr : 0 < r) (x : ℝ) :
    expMeasure r (Iic x) =
      ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-(r * x)) else 0) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← ofReal_cdf, cdf_expMeasure_eq hr]

/-- **Fixed-time conditional restart law.** Conditioned on the `k`-th gap being
the one that straddles deterministic `s`, the overshoot is again rate-`r`
exponential.  The nonnull premise is intentionally separate; it is discharged
for i.i.d. exponentials below by the explicit Erlang calculation. -/
theorem hasLaw_overshoot_cond_straddle_of_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ)
    (hE : P (straddleEvent T s k) ≠ 0) :
    HasLaw (overshoot T s k) (expMeasure r) P[|straddleEvent T s k] := by
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) hE
  have := isProbabilityMeasure_expMeasure hr
  have hR : Measurable (overshoot T s k) := measurable_overshoot hTm s k
  have hRc : AEMeasurable (overshoot T s k) P[|straddleEvent T s k] :=
    hR.aemeasurable.mono_ac ProbabilityTheory.cond_absolutelyContinuous
  refine ⟨hRc, ?_⟩
  have := Measure.isProbabilityMeasure_map hRc
  apply Measure.ext_of_Iic _ _ 
  intro u
  rw [Measure.map_apply_of_aemeasurable hRc measurableSet_Iic]
  have hpre : (overshoot T s k) ⁻¹' Iic u = ((overshoot T s k) ⁻¹' Ioi u)ᶜ := by
    ext ω
    simp
  rw [hpre, prob_compl_eq_one_sub (hR measurableSet_Ioi), expMeasure_Iic hr]
  by_cases hu : 0 ≤ u
  · rw [if_pos hu, cond_overshoot_Ioi hr hs hu hTm hTlaw hind k hE]
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_sub 1 (Real.exp_pos (-(r * u))).le).symm
  · have htail : P[|straddleEvent T s k] ((overshoot T s k) ⁻¹' Ioi u) = 1 := by
      rw [ProbabilityTheory.cond_apply (measurableSet_straddleEvent hTm s k)]
      have hset : straddleEvent T s k ∩ (overshoot T s k) ⁻¹' Ioi u =
          straddleEvent T s k := by
        ext ω
        simp only [mem_inter_iff, mem_preimage, mem_Ioi, straddleEvent, overshoot]
        constructor
        · exact fun h ↦ h.1
        · intro h
          exact ⟨h, by have := h.2; simp only [not_le] at hu ⊢; linarith⟩
      rw [hset, ENNReal.inv_mul_cancel hE (measure_ne_top _ _)]
    rw [htail, tsub_self, if_neg hu, ENNReal.ofReal_zero]

/-! ## Positivity of every straddling event -/

private lemma erlang_pdf (n : ℕ) (r x : ℝ) (hx : 0 ≤ x) :
    gammaPDF (n + 1) r x =
      ENNReal.ofReal (r ^ (n + 1) / (n.factorial : ℝ) * x ^ n *
        Real.exp (-(r * x))) := by
  rw [gammaPDF_of_nonneg hx, Real.Gamma_nat_eq_factorial]
  simp only [add_sub_cancel_right]
  rw [← Nat.cast_add_one, Real.rpow_natCast, Real.rpow_natCast]

private lemma erlang_conv_integrand (n : ℕ) (r x y : ℝ) (hr : 0 < r) :
    gammaPDF (n + 1) r y * gammaPDF 1 r (-y + x) =
      (Icc 0 x).indicator (fun y ↦ ENNReal.ofReal
        (r ^ (n + 1) / (n.factorial : ℝ) * r * Real.exp (-(r * x)) * y ^ n)) y := by
  by_cases hy : 0 ≤ y
  · by_cases hxy : y ≤ x
    · rw [erlang_pdf n r y hy]
      change ENNReal.ofReal _ * exponentialPDF r (-y + x) = _
      rw [exponentialPDF_of_nonneg (by linarith),
        indicator_of_mem (show y ∈ Icc 0 x from ⟨hy, hxy⟩)]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have he : Real.exp (-(r * y)) * Real.exp (-(r * (-y + x))) =
          Real.exp (-(r * x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = r ^ (n + 1) / (n.factorial : ℝ) * r *
            (Real.exp (-(r * y)) * Real.exp (-(r * (-y + x)))) * y ^ n := by ring
        _ = _ := by rw [he]
    · rw [gammaPDF_of_neg (show -y + x < 0 by linarith), mul_zero,
        indicator_of_notMem (by simp [hxy])]
  · rw [gammaPDF_of_neg (lt_of_not_ge hy), zero_mul,
      indicator_of_notMem (by simp [hy])]

private lemma erlang_density_conv (n : ℕ) (r x : ℝ) (hr : 0 < r) :
    (∫⁻ y, gammaPDF (n + 1) r y * gammaPDF 1 r (-y + x)) =
      gammaPDF (n + 2) r x := by
  simp_rw [erlang_conv_integrand n r x _ hr]
  rw [lintegral_indicator measurableSet_Icc]
  by_cases hx : 0 ≤ x
  · rw [← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous (fun y : ℝ ↦
        r ^ (n + 1) / (n.factorial : ℝ) * r * Real.exp (-(r * x)) * y ^ n)).integrableOn_Icc)]
    · rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hx, integral_pow]
      rw [show (n : ℝ) + 2 = (n + 1 : ℕ) + 1 by push_cast; ring]
      rw [erlang_pdf (n + 1) r x hx]
      congr 1
      simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact mul_nonneg (by positivity) (pow_nonneg hy.1 n)
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hx), Measure.restrict_empty,
      lintegral_zero_measure, gammaPDF_of_neg (lt_of_not_ge hx)]

private lemma erlang_conv (n : ℕ) (r : ℝ) (hr : 0 < r) :
    gammaMeasure (n + 1) r ∗ expMeasure r = gammaMeasure (n + 2) r := by
  unfold expMeasure gammaMeasure
  rw [conv_withDensity_eq_lconvolution (by unfold gammaPDF; fun_prop)
    (by unfold gammaPDF; fun_prop)]
  apply withDensity_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ erlang_density_conv n r x hr

/-- The positive-index arrival times have their explicit Erlang laws. -/
theorem hasLaw_arrival_gamma
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P) (n : ℕ) :
    HasLaw (arrival T (n + 1)) (gammaMeasure (n + 1) r) P := by
  have := isProbabilityMeasure_expMeasure hr
  induction n with
  | zero =>
    convert hT 0 using 1
    · ext ω
      simp [arrival]
    · simp [expMeasure]
  | succ n ih =>
    have := isProbabilityMeasure_gammaMeasure (show 0 < (n : ℝ) + 1 by positivity) hr
    have hi : IndepFun (arrival T (n + 1)) (T (n + 1)) P := by
      convert hind.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hT i).aemeasurable)
        (s := Finset.range (n + 1)) (i := n + 1) (by simp) using 1
      ext ω
      simp [arrival, Finset.sum_apply]
    have h := hi.hasLaw_add ih (hT (n + 1))
    rw [erlang_conv n r hr] at h
    convert h using 1
    · ext ω
      simp [arrival, Finset.sum_range_succ]
    · congr 1
      push_cast
      ring

private lemma gamma_gap_integrand (n : ℕ) (r s x : ℝ) (hr : 0 < r) :
    gammaPDF (n + 1) r x * (expMeasure r) {y | x ≤ s ∧ s < x + y} =
      (gammaPDF (n + 1) r x * gammaPDF 1 r (-x + s)) * (ENNReal.ofReal r)⁻¹ := by
  by_cases hx : x ≤ s
  · have heq : {y : ℝ | x ≤ s ∧ s < x + y} = Ioi (-x + s) := by
      ext y
      simp only [mem_ofPred_eq, mem_Ioi]
      constructor
      · rintro ⟨-, h⟩
        linarith
      · intro h
        exact ⟨hx, by linarith⟩
    rw [heq, expMeasure_Ioi hr (by linarith)]
    change _ = (gammaPDF (n + 1) r x * exponentialPDF r (-x + s)) * _
    rw [exponentialPDF_of_nonneg (by linarith), ENNReal.ofReal_mul hr.le]
    have hr0 : ENNReal.ofReal r ≠ 0 := by positivity
    calc
      _ = (gammaPDF (n + 1) r x * ENNReal.ofReal (Real.exp (-(r * (-x + s))))) *
          (ENNReal.ofReal r * (ENNReal.ofReal r)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hr0 ENNReal.ofReal_ne_top, mul_one]
      _ = _ := by ac_rfl
  · have heq : {y : ℝ | x ≤ s ∧ s < x + y} = ∅ := by simp [hx]
    rw [heq, measure_empty, mul_zero, gammaPDF_of_neg (x := -x + s) (by linarith),
      mul_zero, zero_mul]

private lemma gamma_gap_measure (n : ℕ) (r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s) :
    ((gammaMeasure (n + 1) r).prod (expMeasure r)) {z | z.1 ≤ s ∧ s < z.1 + z.2} =
      ENNReal.ofReal (Real.exp (-(r * s)) * (r * s) ^ (n + 1) /
        ((n + 1).factorial : ℝ)) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [Measure.prod_apply (by measurability)]
  change (∫⁻ x, (expMeasure r) {y | x ≤ s ∧ s < x + y}
    ∂(volume.withDensity (gammaPDF (n + 1) r))) = _
  have hg : Measurable fun x : ℝ ↦ (expMeasure r) {y | x ≤ s ∧ s < x + y} := by
    convert measurable_measure_prodMk_left (ν := expMeasure r)
      (s := {z : ℝ × ℝ | z.1 ≤ s ∧ s < z.1 + z.2}) (by measurability) using 1
    ext x
    congr 1
  rw [lintegral_withDensity_eq_lintegral_mul volume (by unfold gammaPDF; fun_prop) hg]
  simp only [Pi.mul_apply]
  simp_rw [gamma_gap_integrand n r s _ hr]
  rw [lintegral_mul_const _ (by unfold gammaPDF; fun_prop),
    erlang_density_conv n r s hr]
  rw [show (n : ℝ) + 2 = (n + 1 : ℕ) + 1 by push_cast; ring,
    erlang_pdf (n + 1) r s hs, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hr]
  congr 1
  rw [pow_succ, mul_pow]
  field_simp

/-- Exact probability that the `k`-th interarrival straddles deterministic `s`.
This is only the positivity ingredient for restart, not a `HasLaw` assertion
about a counting process. -/
theorem measure_straddleEvent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P) (k : ℕ) :
    P (straddleEvent T s k) =
      ENNReal.ofReal (Real.exp (-(r * s)) * (r * s) ^ k / (k.factorial : ℝ)) := by
  have := isProbabilityMeasure_expMeasure hr
  cases k with
  | zero =>
    have heq : straddleEvent T s 0 = {ω | s < T 0 ω} := by
      ext ω
      simp [straddleEvent, arrival, hs]
    rw [heq]
    have hl := (hT 0).measure_eq (p := fun x ↦ s < x) measurableSet_Ioi
    convert hl.trans (expMeasure_Ioi hr hs) using 1
    all_goals simp
  | succ n =>
    have hi : IndepFun (arrival T (n + 1)) (T (n + 1)) P := by
      convert hind.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hT i).aemeasurable)
        (s := Finset.range (n + 1)) (i := n + 1) (by simp) using 1
      ext ω
      simp [arrival, Finset.sum_apply]
    have hp := hi.hasLaw_prod (hasLaw_arrival_gamma hr hT hind n) (hT (n + 1))
    have hl := hp.measure_eq (p := fun z : ℝ × ℝ ↦ z.1 ≤ s ∧ s < z.1 + z.2)
      (by measurability)
    convert hl.trans (gamma_gap_measure n r s hr hs) using 1
    · congr 1
      ext ω
      simp [straddleEvent, arrival, Finset.sum_range_succ]

lemma straddleEvent_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P) (k : ℕ) :
    P (straddleEvent T s k) ≠ 0 := by
  rw [measure_straddleEvent hr hs.le hT hind]
  apply ne_of_gt
  rw [ENNReal.ofReal_pos]
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have hrspos : 0 < r * s := mul_pos hr hs
  positivity

/-- Complete fixed-time exponential restart at every arrival index, with no
extra nonnull assumption. -/
theorem hasLaw_overshoot_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ) :
    HasLaw (overshoot T s k) (expMeasure r) P[|straddleEvent T s k] :=
  hasLaw_overshoot_cond_straddle_of_ne_zero hr hs.le hTm hTlaw hind k
    (straddleEvent_ne_zero hr hs hTlaw hind k)

/-- The square-ice source-rate specialization. -/
theorem hasLaw_rateTwo_overshoot_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {s : ℝ}
    (hs : 0 < s) (hTm : ∀ i, Measurable (T i))
    (hTlaw : ∀ i, HasLaw (T i) (expMeasure 2) P) (hind : iIndepFun T P) (k : ℕ) :
    HasLaw (overshoot T s k) (expMeasure 2) P[|straddleEvent T s k] :=
  hasLaw_overshoot_cond_straddle (by norm_num) hs hTm hTlaw hind k

/-! ## Conditional independence from the full prefix -/

/-- The unnormalized residual law of an exponential variable restricted to the
strict tail `Ioi a`, then shifted by `a`. -/
noncomputable def shiftedTailExpMeasure (r a : ℝ) : Measure ℝ :=
  ((expMeasure r).restrict (Ioi a)).map (fun y ↦ y - a)

lemma shiftedTailExpMeasure_apply {r a : ℝ} {A : Set ℝ} (hA : MeasurableSet A) :
    shiftedTailExpMeasure r a A = expMeasure r {y | a < y ∧ y - a ∈ A} := by
  rw [shiftedTailExpMeasure, Measure.map_apply (by fun_prop) hA,
    Measure.restrict_apply ((by fun_prop : Measurable fun y : ℝ ↦ y - a) hA)]
  congr 1
  ext y
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioi]
  tauto

lemma shiftedTailExpMeasure_univ {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    shiftedTailExpMeasure r a univ = expMeasure r (Ioi a) := by
  rw [shiftedTailExpMeasure_apply MeasurableSet.univ]
  have hset : {y : ℝ | a < y ∧ y - a ∈ (univ : Set ℝ)} = Ioi a := by
    ext y
    simp only [mem_ofPred_eq, mem_univ, and_true, mem_Ioi]
  rw [hset, expMeasure_Ioi hr ha]

lemma shiftedTailExpMeasure_Ioi {r a u : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    shiftedTailExpMeasure r a (Ioi u) =
      expMeasure r (Ioi a) * ENNReal.ofReal (Real.exp (-(r * u))) := by
  rw [shiftedTailExpMeasure_apply measurableSet_Ioi]
  have hset : {y : ℝ | a < y ∧ y - a ∈ Ioi u} = Ioi (a + u) := by
    ext y
    simp only [mem_ofPred_eq, mem_Ioi]
    constructor <;> intro h
    · linarith [h.1, h.2]
    · exact ⟨by linarith, by linarith⟩
  rw [hset, expMeasure_Ioi hr (by linarith), expMeasure_Ioi hr ha,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

/-- Exact measure-valued exponential memorylessness on a strict tail. -/
theorem shiftedTailExpMeasure_eq_smul {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    shiftedTailExpMeasure r a = (expMeasure r (Ioi a)) • expMeasure r := by
  have := isProbabilityMeasure_expMeasure hr
  have : IsFiniteMeasure (shiftedTailExpMeasure r a) := by
    unfold shiftedTailExpMeasure
    infer_instance
  apply Measure.ext_of_Iic _ _
  intro u
  rw [Measure.smul_apply, smul_eq_mul]
  have hpre : Iic u = (Ioi u)ᶜ := by ext; simp
  calc
    shiftedTailExpMeasure r a (Iic u) =
        shiftedTailExpMeasure r a univ - shiftedTailExpMeasure r a (Ioi u) := by
      rw [hpre, measure_compl measurableSet_Ioi (measure_ne_top _ _)]
    _ = expMeasure r (Ioi a) * expMeasure r (Iic u) := by
      by_cases hu : 0 ≤ u
      · rw [shiftedTailExpMeasure_univ hr ha, shiftedTailExpMeasure_Ioi hr ha hu,
          expMeasure_Iic hr, if_pos hu]
        have hEa : 0 ≤ Real.exp (-(r * a)) := (Real.exp_pos _).le
        have hEu : 0 ≤ Real.exp (-(r * u)) := (Real.exp_pos _).le
        rw [expMeasure_Ioi hr ha, ← ENNReal.ofReal_mul hEa,
          ← ENNReal.ofReal_sub _ (mul_nonneg hEa hEu),
          ← ENNReal.ofReal_mul hEa]
        congr 2
        ring
      · have htail : shiftedTailExpMeasure r a (Ioi u) = shiftedTailExpMeasure r a univ := by
          rw [shiftedTailExpMeasure_apply measurableSet_Ioi,
            shiftedTailExpMeasure_apply MeasurableSet.univ]
          congr 1
          ext y
          simp only [mem_ofPred_eq, mem_Ioi, mem_univ, and_true]
          constructor
          · exact fun h ↦ h.1
          · intro hy
            have hu' : u < 0 := lt_of_not_ge hu
            exact ⟨hy, by linarith⟩
        rw [htail, tsub_self, expMeasure_Iic hr, if_neg hu,
          ENNReal.ofReal_zero, mul_zero]

lemma expMeasure_straddle_section_apply {r s x : ℝ} {A : Set ℝ}
    (hr : 0 < r) (hA : MeasurableSet A) :
    expMeasure r {y | x ≤ s ∧ s < x + y ∧ x + y - s ∈ A} =
      expMeasure r {y | x ≤ s ∧ s < x + y} * expMeasure r A := by
  by_cases hx : x ≤ s
  · have h₁ : {y : ℝ | x ≤ s ∧ s < x + y ∧ x + y - s ∈ A} =
        {y | s - x < y ∧ y - (s - x) ∈ A} := by
      ext y
      simp only [mem_ofPred_eq]
      have he : x + y - s = y - (s - x) := by ring
      constructor
      · rintro ⟨-, h₁, h₂⟩
        exact ⟨by linarith, by simpa only [he] using h₂⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨hx, by linarith, by simpa only [← he] using h₂⟩
    have h₀ : {y : ℝ | x ≤ s ∧ s < x + y} = Ioi (s - x) := by
      ext y
      simp only [mem_ofPred_eq, mem_Ioi]
      constructor <;> intro h
      · linarith [h.2]
      · exact ⟨hx, by linarith⟩
    rw [h₁, ← shiftedTailExpMeasure_apply hA,
      shiftedTailExpMeasure_eq_smul hr (by linarith), Measure.smul_apply, smul_eq_mul, h₀]
  · have h₁ : {y : ℝ | x ≤ s ∧ s < x + y ∧ x + y - s ∈ A} = ∅ := by
      ext y
      simp [hx]
    have h₀ : {y : ℝ | x ≤ s ∧ s < x + y} = ∅ := by
      ext y
      simp [hx]
    simp [h₁, h₀]

/-- Full abstract joint renewal law: the unnormalized joint law of a past
cylinder and the residual factors into the straddling mass and the original
exponential measure on every Borel residual event. -/
theorem measure_straddle_pastCylinder
    {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → 𝓧} {S Y : Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (_hs : 0 ≤ s)
    (hW : Measurable W) (hS : Measurable S) (_hY : Measurable Y)
    (hYlaw : HasLaw Y (expMeasure r) P)
    (hind : IndepFun (fun ω ↦ (W ω, S ω)) Y P)
    (B : Set 𝓧) (hB : MeasurableSet B) {A : Set ℝ} (hA : MeasurableSet A) :
    P {ω | W ω ∈ B ∧ S ω ≤ s ∧ s < S ω + Y ω ∧ S ω + Y ω - s ∈ A} =
      P {ω | W ω ∈ B ∧ S ω ≤ s ∧ s < S ω + Y ω} * expMeasure r A := by
  have := isProbabilityMeasure_expMeasure hr
  let X : Ω → 𝓧 × ℝ := fun ω ↦ (W ω, S ω)
  let μ : Measure (𝓧 × ℝ) := P.map X
  let D₀ : Set ((𝓧 × ℝ) × ℝ) :=
    {q | q.1.1 ∈ B ∧ q.1.2 ≤ s ∧ s < q.1.2 + q.2}
  let Dₐ : Set ((𝓧 × ℝ) × ℝ) :=
    {q | q.1.1 ∈ B ∧ q.1.2 ≤ s ∧ s < q.1.2 + q.2 ∧
      q.1.2 + q.2 - s ∈ A}
  have hX : HasLaw X μ P := ⟨(hW.prodMk hS).aemeasurable, rfl⟩
  have hp : HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod (expMeasure r)) P :=
    hind.hasLaw_prod hX hYlaw
  have hD₀ : MeasurableSet D₀ := by dsimp [D₀]; measurability
  have hDₐ : MeasurableSet Dₐ := by dsimp [Dₐ]; measurability
  have hsection (x : 𝓧 × ℝ) :
      (expMeasure r) {y | (x, y) ∈ Dₐ} =
        (expMeasure r) {y | (x, y) ∈ D₀} * expMeasure r A := by
    by_cases hx : x.1 ∈ B
    · simpa only [Dₐ, D₀, mem_ofPred_eq, hx, true_and] using
        (expMeasure_straddle_section_apply (s := s) (x := x.2) hr hA)
    · have h₁ : {y : ℝ | (x, y) ∈ Dₐ} = ∅ := by ext y; simp [Dₐ, hx]
      have h₀ : {y : ℝ | (x, y) ∈ D₀} = ∅ := by ext y; simp [D₀, hx]
      simp [h₁, h₀]
  calc
    P {ω | W ω ∈ B ∧ S ω ≤ s ∧ s < S ω + Y ω ∧ S ω + Y ω - s ∈ A} =
        (μ.prod (expMeasure r)) Dₐ := hp.measure_eq hDₐ
    _ = ∫⁻ x, (expMeasure r) {y | (x, y) ∈ Dₐ} ∂μ := Measure.prod_apply hDₐ
    _ = ∫⁻ x, (expMeasure r) {y | (x, y) ∈ D₀} * expMeasure r A ∂μ := by
      simp_rw [hsection]
    _ = (μ.prod (expMeasure r)) D₀ * expMeasure r A := by
      rw [lintegral_mul_const' _ _ (measure_ne_top _ _)]
      congr 1
      exact (Measure.prod_apply hD₀).symm
    _ = P {ω | W ω ∈ B ∧ S ω ≤ s ∧ s < S ω + Y ω} * expMeasure r A := by
      rw [hp.measure_eq hD₀]

/-- Arbitrary Borel residual events specialized to the full arrival prefix. -/
theorem measure_arrival_straddle_prefix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ)
    (B : Set (↥(Finset.range k) → ℝ)) (hB : MeasurableSet B)
    {A : Set ℝ} (hA : MeasurableSet A) :
    P {ω | gapPrefix T k ω ∈ B ∧ arrival T k ω ≤ s ∧
        s < arrival T (k + 1) ω ∧ overshoot T s k ω ∈ A} =
      P {ω | gapPrefix T k ω ∈ B ∧ arrival T k ω ≤ s ∧
        s < arrival T (k + 1) ω} * expMeasure r A := by
  have h := measure_straddle_pastCylinder
    (W := gapPrefix T k) (S := arrival T k) (Y := T k)
    hr hs (measurable_gapPrefix hTm k) (measurable_arrival hTm k) (hTm k)
    (hTlaw k) (indepFun_gapPrefix_arrival_next hTm hind k) B hB hA
  simpa only [arrival_succ, overshoot] using h

/-- **Conditional fixed-time renewal independence.** On the nonnull event that
 the `k`-th gap straddles `s`, the overshoot is independent of the complete
prefix of earlier gaps and has its original exponential law (the latter is
`hasLaw_overshoot_cond_straddle`). -/
theorem indepFun_gapPrefix_overshoot_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ) :
    IndepFun (gapPrefix T k) (overshoot T s k) P[|straddleEvent T s k] := by
  have hRlaw := hasLaw_overshoot_cond_straddle hr hs hTm hTlaw hind k
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro B A hB hA
  have hjoint := measure_arrival_straddle_prefix hr hs.le hTm hTlaw hind k B hB hA
  have hset : straddleEvent T s k ∩
      ((gapPrefix T k) ⁻¹' B ∩ (overshoot T s k) ⁻¹' A) =
      {ω | gapPrefix T k ω ∈ B ∧ arrival T k ω ≤ s ∧
        s < arrival T (k + 1) ω ∧ overshoot T s k ω ∈ A} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, straddleEvent, mem_ofPred_eq]
    tauto
  have hbase : straddleEvent T s k ∩ (gapPrefix T k) ⁻¹' B =
      {ω | gapPrefix T k ω ∈ B ∧ arrival T k ω ≤ s ∧
        s < arrival T (k + 1) ω} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, straddleEvent, mem_ofPred_eq]
    tauto
  have hRA : P[|straddleEvent T s k] ((overshoot T s k) ⁻¹' A) =
      expMeasure r A := hRlaw.measure_eq hA
  calc
    P[|straddleEvent T s k] ((gapPrefix T k) ⁻¹' B ∩ (overshoot T s k) ⁻¹' A) =
        (P (straddleEvent T s k))⁻¹ *
          P (straddleEvent T s k ∩
            ((gapPrefix T k) ⁻¹' B ∩ (overshoot T s k) ⁻¹' A)) :=
      ProbabilityTheory.cond_apply (measurableSet_straddleEvent hTm s k) _ _
    _ = (P (straddleEvent T s k))⁻¹ *
        (P {ω | gapPrefix T k ω ∈ B ∧ arrival T k ω ≤ s ∧
          s < arrival T (k + 1) ω} * expMeasure r A) := by rw [hset, hjoint]
    _ = ((P (straddleEvent T s k))⁻¹ *
        P {ω | gapPrefix T k ω ∈ B ∧ arrival T k ω ≤ s ∧
          s < arrival T (k + 1) ω}) * expMeasure r A := by ac_rfl
    _ = P[|straddleEvent T s k] ((gapPrefix T k) ⁻¹' B) *
        P[|straddleEvent T s k] ((overshoot T s k) ⁻¹' A) := by
      rw [ProbabilityTheory.cond_apply (measurableSet_straddleEvent hTm s k), hbase, hRA]

/-- Rate-two conditional prefix independence for the square-ice clock. -/
theorem indepFun_rateTwo_gapPrefix_overshoot_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {s : ℝ}
    (hs : 0 < s) (hTm : ∀ i, Measurable (T i))
    (hTlaw : ∀ i, HasLaw (T i) (expMeasure 2) P) (hind : iIndepFun T P) (k : ℕ) :
    IndepFun (gapPrefix T k) (overshoot T s k) P[|straddleEvent T s k] :=
  indepFun_gapPrefix_overshoot_cond_straddle (by norm_num) hs hTm hTlaw hind k

/-! ## Concrete rate-two product realization -/

/-- The genuine infinite-product clock sample space. -/
abbrev RestartClockSpace := ℕ → ℝ

/-- A coordinate interarrival gap on the concrete clock space. -/
def restartGap (i : ℕ) (ω : RestartClockSpace) : ℝ := ω i

/-- The actual infinite product of rate-two exponential gap laws. -/
noncomputable def restartGapLaw : Measure RestartClockSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ expMeasure (2 : ℝ))

local instance : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

instance : IsProbabilityMeasure restartGapLaw := by
  unfold restartGapLaw
  infer_instance

lemma measurable_restartGap (i : ℕ) : Measurable (restartGap i) :=
  measurable_pi_apply i

theorem hasLaw_restartGap (i : ℕ) :
    HasLaw (restartGap i) (expMeasure (2 : ℝ)) restartGapLaw := by
  exact (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ expMeasure (2 : ℝ)) i).hasLaw

theorem iIndepFun_restartGap : iIndepFun restartGap restartGapLaw := by
  unfold restartGapLaw restartGap
  exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)

/-- Concrete rate-two fixed-time restart law on `Measure.infinitePi`. -/
theorem hasLaw_concrete_rateTwo_overshoot_cond_straddle {s : ℝ} (hs : 0 < s) (k : ℕ) :
    HasLaw (overshoot restartGap s k) (expMeasure 2)
      restartGapLaw[|straddleEvent restartGap s k] :=
  hasLaw_rateTwo_overshoot_cond_straddle hs measurable_restartGap hasLaw_restartGap
    iIndepFun_restartGap k

/-- Concrete rate-two conditional independence of the whole prefix and the
residual on the actual infinite-product probability measure. -/
theorem indepFun_concrete_rateTwo_gapPrefix_overshoot_cond_straddle
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    IndepFun (gapPrefix restartGap k) (overshoot restartGap s k)
      restartGapLaw[|straddleEvent restartGap s k] :=
  indepFun_rateTwo_gapPrefix_overshoot_cond_straddle hs measurable_restartGap
    hasLaw_restartGap iIndepFun_restartGap k

end SquareIce.PoissonRestart
