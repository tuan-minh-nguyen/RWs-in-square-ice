import SquareIce.Probability.Whitt.Planar.Monotone
import SquareIce.Probability.Whitt.Planar.Bracket
import SquareIce.Probability.Whitt.PartialSums
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # Predictable variances of the two projections and their sum

We use the compensators of both mixed products. We do not require the
two versions of the mixed covariation to be pointwise equal. -/

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

namespace SquareIce.Whitt.Planar
noncomputable section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : ℕ → Filtration ℝ≥0 m}

def scaledFiltration (T : ℝ≥0) (F : ℕ → Filtration ℝ≥0 m) (n : ℕ) : Filtration ℝ≥0 m :=
  ⟨fun t => F n (T * t), fun _ _ h => (F n).mono (mul_le_mul_of_nonneg_left h (show 0 ≤ T from bot_le)), fun _ => (F n).le _⟩

def scaled (T : ℝ≥0) (M : ℕ → ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (√(T : ℝ))⁻¹ * M n (T * t) ω

def scaledVariance (T : ℝ≥0) (B : ℕ → ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (√(T : ℝ))⁻¹ ^ 2 * B n (T * t) ω

variable {M N B C D G : ℕ → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private lemma timeChange (T : ℝ≥0) (n : ℕ) {X : ℝ≥0 → Ω → ℝ}
    (h : Martingale X (F n) P) : Martingale (fun t => X (T * t)) (scaledFiltration T F n) P :=
  ⟨fun t => h.stronglyMeasurable (T * t), fun _ _ hst => h.condExp_ae_eq (mul_le_mul_of_nonneg_left hst (show 0 ≤ T from bot_le))⟩

omit [IsProbabilityMeasure P] in
lemma martingale_scaled (T : ℝ≥0) (hM : ∀ n, Martingale (M n) (F n) P) (n : ℕ) :
    Martingale (scaled T M n) (scaledFiltration T F n) P :=
  (timeChange T n (hM n)).smul (√(T : ℝ))⁻¹

omit [IsProbabilityMeasure P] in
lemma memLp_scaled (T : ℝ≥0) (hM : ∀ n t, MemLp (M n t) 2 P) (n : ℕ) (t : ℝ≥0) :
    MemLp (scaled T M n t) 2 P :=
  (hM n (T*t)).const_smul (√(T : ℝ))⁻¹

lemma bracket_scaled {T : ℝ≥0} (hT : 0 < T) {v : ℝ}
    (hB : ∀ n, Martingale (fun t ω => M n t ω ^ 2 - B n t ω) (F n) P)
    (hc : ∀ n ω, Continuous (B n · ω))
    (hm : ∀ n, ∀ᵐ ω ∂P, Monotone (B n · ω))
    (h0 : ∀ n ω, B n 0 ω = 0)
    (hV : ∀ t : ℝ≥0, 0 < t → TendstoInMeasure P (fun n => B n t) atTop (fun _ => v * (t : ℝ))) :
    Bracket P (scaledFiltration T F) (scaled T M) (scaledVariance T B) v where
  compensated n := by
    have he : (fun t ω => scaled T M n t ω ^ 2 - scaledVariance T B n t ω) =
        ((√(T : ℝ))⁻¹ ^ 2) • (fun t ω => M n (T * t) ω ^ 2 - B n (T * t) ω) := by
      funext t ω
      simp only [scaled, scaledVariance, mul_pow, Pi.smul_apply, smul_eq_mul, mul_sub]
    rw [he]
    exact (timeChange T n (hB n)).smul _
  continuous n := ae_of_all _ fun ω =>
    continuous_const.mul ((hc n ω).comp (continuous_const.mul continuous_id))
  mono n := by
    filter_upwards [hm n] with ω h
    exact fun _ _ hst => mul_le_mul_of_nonneg_left (h (mul_le_mul_of_nonneg_left hst (show 0 ≤ T from bot_le))) (sq_nonneg _)
  zero n := ae_of_all _ fun ω => by simp [scaledVariance, h0]
  limit t _ := by
    rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht|ht
    · subst t
      rw [tendstoInMeasure_iff_measureReal_dist]
      intro ε hε
      simp [scaledVariance, h0, not_le.mpr hε]
    have h := tendstoInMeasure_scale (hV _ (mul_pos hT ht)) ((√(T : ℝ))⁻¹ ^ 2)
    rw [inv_pow, Real.sq_sqrt (by positivity), NNReal.coe_mul,
      show (T : ℝ)⁻¹ * (v * ((T : ℝ) * t)) = v * t by
        have hT' : 0 < (T : ℝ) := hT
        field_simp] at h
    change TendstoInMeasure P (fun n ω => (√(T : ℝ))⁻¹ ^ 2 * B n (T * t) ω) atTop _
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    exact h

lemma variance_add {f g : ℝ≥0 → ℝ}
    (hf : LocallyBoundedVariationOn f univ) (hg : LocallyBoundedVariationOn g univ) :
    LocallyBoundedVariationOn (fun t => f t + g t) univ := by
  intro a b ha hb
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf a b ha hb, hg a b ha hb⟩) ?_
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hs⟩⟩
  refine le_trans ?_ (add_le_add (eVariationOn.sum_le (n := n) hu hs)
    (eVariationOn.sum_le (n := n) hu hs))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => edist_add_add_le _ _ _ _

omit [IsProbabilityMeasure P] in
lemma martingale_sum_compensated
    (hB : ∀ n, Martingale (fun t ω => M n t ω * M n t ω - B n t ω) (F n) P)
    (hC : ∀ n, Martingale (fun t ω => N n t ω * N n t ω - C n t ω) (F n) P)
    (hD : ∀ n, Martingale (fun t ω => M n t ω * N n t ω - D n t ω) (F n) P)
    (hG : ∀ n, Martingale (fun t ω => N n t ω * M n t ω - G n t ω) (F n) P) (n : ℕ) :
    Martingale (fun t ω => (M + N) n t ω ^ 2 - (B + C + D + G) n t ω) (F n) P := by
  convert ((hB n).add (hC n) |>.add (hD n)).add (hG n) using 1
  funext t ω
  simp only [Pi.add_apply]
  ring

lemma scaled_add (T : ℝ≥0) (M N : ℕ → ℝ≥0 → Ω → ℝ) :
    scaled T (M + N) = scaled T M + scaled T N := by
  funext n t ω
  simp only [scaled, Pi.add_apply, mul_add]

/-- The four compensated products provide the three predictable variance
limits on a common clock. Monotonicity follows from the martingale and
finite variation assumptions, also for the sum. -/
theorem brackets_of_products {T : ℝ≥0} (hT : 0 < T)
    (X : Fin 2 → ℕ → ℝ≥0 → Ω → ℝ)
    (V : Fin 2 → Fin 2 → ℕ → ℝ≥0 → Ω → ℝ)
    (hM : ∀ n i, Martingale (X i n) (F n) P)
    (h2 : ∀ n i s, MemLp (X i n s) 2 P)
    (hB : ∀ n i j, Martingale
      (fun t ω => X i n t ω * X j n t ω - V i j n t ω) (F n) P)
    (hc : ∀ n i j ω, Continuous (V i j n · ω))
    (hv : ∀ n i j ω, LocallyBoundedVariationOn (V i j n · ω) univ)
    (h0 : ∀ n i j ω, V i j n 0 ω = 0)
    (hV : ∀ i j (t : ℝ≥0), 0 < t → TendstoInMeasure P
      (fun n => V i j n t) atTop (fun _ => if i = j then (t : ℝ) else 0)) :
    Bracket P (scaledFiltration T F) (scaled T (X 0)) (scaledVariance T (V 0 0)) 1 ∧
    Bracket P (scaledFiltration T F) (scaled T (X 1)) (scaledVariance T (V 1 1)) 1 ∧
    Bracket P (scaledFiltration T F) (scaled T (X 0) + scaled T (X 1))
      (scaledVariance T (V 0 0 + V 1 1 + V 0 1 + V 1 0)) 2 := by
  have hd (i) : Bracket P (scaledFiltration T F) (scaled T (X i))
      (scaledVariance T (V i i)) 1 := by
    have hm n : Martingale (fun t ω => X i n t ω ^ 2 - V i i n t ω) (F n) P := by
      simpa only [sq] using hB n i i
    refine bracket_scaled hT hm (fun n => hc n i i) (fun n =>
      monotone_compensator (hM n i) (h2 n i) (hm n) (hc n i i) (hv n i i))
      (fun n => h0 n i i) ?_
    intro t ht
    simpa using hV i i t ht
  refine ⟨hd 0, hd 1, ?_⟩
  rw [← scaled_add]
  have hsum := martingale_sum_compensated (M := X 0) (N := X 1)
    (B := V 0 0) (C := V 1 1) (D := V 0 1) (G := V 1 0)
    (fun n => hB n 0 0) (fun n => hB n 1 1) (fun n => hB n 0 1) (fun n => hB n 1 0)
  have hcs n ω := (((hc n 0 0 ω).add (hc n 1 1 ω)).add (hc n 0 1 ω)).add (hc n 1 0 ω)
  have hvs n ω := variance_add (variance_add (variance_add
    (hv n 0 0 ω) (hv n 1 1 ω)) (hv n 0 1 ω)) (hv n 1 0 ω)
  refine bracket_scaled hT hsum hcs (fun n => monotone_compensator
    ((hM n 0).add (hM n 1)) (fun t => (h2 n 0 t).add (h2 n 1 t)) (hsum n)
    (hcs n) (hvs n)) (by intros; simp [h0]) ?_
  intro t ht
  have h := tendstoInMeasure_add_const (tendstoInMeasure_add_const
    (tendstoInMeasure_add_const (hV 0 0 t ht) (hV 1 1 t ht)) (hV 0 1 t ht)) (hV 1 0 t ht)
  simpa [two_mul] using! h

end
end SquareIce.Whitt.Planar
