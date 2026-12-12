import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # First crossing for an exponential process

We stop at the first strict crossing and bound the stopped value from
below by the indicator of a crossing. Only the one-step conditional
exponential estimate is required.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace SquareIce.Probability

noncomputable section

open Classical in
/-- Before a crossing we keep the normalized exponential.
After a crossing we keep one. -/
def stoppedExponential (h : ℝ) (s : ℕ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  if ∀ j < n, s j ≤ h then ENNReal.ofReal (Real.exp (s n - h)) else 1

private theorem stoppedExponential_ge_one {h : ℝ} {s : ℕ → ℝ} {n : ℕ}
    (hc : ∃ j ≤ n, h < s j) : 1 ≤ stoppedExponential h s n := by
  unfold stoppedExponential
  split
  · next ha =>
      obtain ⟨j, hj, hx⟩ := hc
      rcases hj.eq_or_lt with rfl | hlt
      · exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hx.le))
      · exact (hx.not_ge (ha j hlt)).elim
  · exact le_rfl

private theorem measurable_no_crossing {A : Type*} [MeasurableSpace A]
    (h : ℝ) (n : ℕ) {s : A → ℕ → ℝ} (hs : ∀ j, Measurable (fun x => s x j)) :
    MeasurableSet {x | ∀ j < n, s x j ≤ h} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (hs j) measurable_const

/-- Conditional integration of one more factor while the level has not been crossed. -/
theorem stoppedExponential_step {Ω A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → A} {Y : Ω → B} {κ : Kernel A B} [IsMarkovKernel κ]
    (hX : Measurable X) (hY : Measurable Y)
    (hxy : μ.map (fun z => (X z, Y z)) = μ.map X ⊗ₘ κ)
    (h : ℝ) (n : ℕ) (S : Ω → ℕ → ℝ) (s : A → ℕ → ℝ) (L : A × B → ℝ)
    (hs : ∀ j, Measurable (fun x => s x j)) (hL : Measurable L)
    (hp : ∀ z j, j ≤ n → S z j = s (X z) j)
    (hn : ∀ z, S z (n+1) = s (X z) n + L (X z, Y z))
    (he : ∀ x, (∫⁻ y, ENNReal.ofReal (Real.exp (L (x,y))) ∂κ x) ≤ 1) :
    (∫⁻ z, stoppedExponential h (S z) (n+1) ∂μ) ≤
      ∫⁻ z, stoppedExponential h (S z) n ∂μ := by
  classical
  let f (p : A × B) := if ∀ j < n+1, s p.1 j ≤ h then
    ENNReal.ofReal (Real.exp (s p.1 n - h)) * ENNReal.ofReal (Real.exp (L p)) else 1
  have hf : Measurable f := by
    apply Measurable.ite (measurable_no_crossing h (n+1) (s := fun p : A × B => s p.1)
      (fun j => (hs j).comp measurable_fst))
    · exact (((hs n).comp measurable_fst |>.sub measurable_const).exp.ennreal_ofReal).mul
        hL.exp.ennreal_ofReal
    · exact measurable_const
  have hf' (z : Ω) : stoppedExponential h (S z) (n+1) = f (X z,Y z) := by
    have iff' : (∀ j < n+1, S z j ≤ h) ↔ ∀ j < n+1, s (X z) j ≤ h :=
      forall_congr' fun j => forall_congr' fun hj => by rw [hp z j (Nat.le_of_lt_succ hj)]
    simp only [stoppedExponential, f, iff', hn, add_sub_right_comm, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [hf']
  rw [← lintegral_map hf (hX.prodMk hY), hxy, Measure.lintegral_compProd hf,
    lintegral_map (Measurable.lintegral_kernel_prod_right hf) hX]
  apply lintegral_mono
  intro z
  dsimp only
  by_cases ha : ∀ j < n+1, s (X z) j ≤ h
  · have ha' : ∀ j < n, S z j ≤ h := fun j hj =>
      (hp z j hj.le).trans_le (ha j (Nat.lt_succ_of_lt hj))
    simp only [f, if_pos ha, stoppedExponential, if_pos ha', hp z n le_rfl]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_of_le_one_right' (he (X z))
  · simp only [f, if_neg ha, lintegral_const, measure_univ, mul_one]
    push Not at ha
    obtain ⟨j, hj, hx⟩ := ha
    exact stoppedExponential_ge_one ⟨j, Nat.le_of_lt_succ hj,
      by rw [hp z j (Nat.le_of_lt_succ hj)]; exact hx⟩

/-- Maximal inequality from the initial exponential moment and contraction
of the stopped expectations. -/
theorem exponential_crossing_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (S : Ω → ℕ → ℝ)
    (hs : ∀ n, Measurable (fun z => S z n)) (hz : ∀ z, S z 0 = 0)
    (h₁ : (∫⁻ z, ENNReal.ofReal (Real.exp (S z 1)) ∂μ) ≤ 1)
    (h : ℝ) (hstep : ∀ k : ℕ,
      (∫⁻ z, stoppedExponential h (S z) (k+2) ∂μ) ≤
        ∫⁻ z, stoppedExponential h (S z) (k+1) ∂μ) :
    μ.real {z | ∃ n, h < S z n} ≤ Real.exp (-h) := by
  rcases le_total h 0 with hn | hn
  · exact measureReal_le_one.trans (Real.one_le_exp_iff.mpr (neg_nonneg.mpr hn))
  have hb (k : ℕ) : (∫⁻ z, stoppedExponential h (S z) (k+1) ∂μ) ≤
      ENNReal.ofReal (Real.exp (-h)) := by
    induction k with
    | zero =>
      have he (z : Ω) : stoppedExponential h (S z) 1 =
          ENNReal.ofReal (Real.exp (-h)) * ENNReal.ofReal (Real.exp (S z 1)) := by
        have ha : ∀ j < 1, S z j ≤ h := fun j hj => by
          rw [Nat.lt_one_iff.mp hj, hz]
          exact hn
        rw [stoppedExponential, if_pos ha, sub_eq_neg_add, Real.exp_add,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
      simp_rw [he]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_of_le_one_right' h₁
    | succ k ih => exact (hstep k).trans ih
  let E (k : ℕ) := {z | ∃ j ≤ k+1, h < S z j}
  have hm : Monotone E := fun _ _ hij _ ⟨j, hj, hx⟩ => ⟨j, hj.trans (Nat.succ_le_succ hij), hx⟩
  have he : μ {z | ∃ n, h < S z n} ≤ ENNReal.ofReal (Real.exp (-h)) := by
    apply le_trans (measure_mono (s := {z | ∃ n, h < S z n}) (t := ⋃ k, E k) (fun z ⟨j, hx⟩ =>
      mem_iUnion.mpr ⟨j, j, Nat.le_succ _, hx⟩))
    rw [hm.measure_iUnion]
    refine iSup_le fun k => ?_
    have hmeas : MeasurableSet (E k) := by
      unfold E
      simp only [ofPred_exists]
      apply MeasurableSet.iUnion
      intro j
      rw [ofPred_and]
      exact (measurableSet_setOfPred.mpr measurable_const).inter
        (measurableSet_lt measurable_const (hs j))
    rw [← lintegral_indicator_one hmeas]
    apply le_trans _ (hb k)
    exact lintegral_mono (Set.indicator_le fun _ hz' => stoppedExponential_ge_one hz')
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

end
end SquareIce.Probability
