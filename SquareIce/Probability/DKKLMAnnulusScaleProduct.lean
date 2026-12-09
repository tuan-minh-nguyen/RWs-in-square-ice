import SquareIce.Probability.DKKLMAnnulusSpinSupport
import SquareIce.Probability.DKKLMAnnulusCircuitBlocking
import SquareIce.Probability.DKKLMAnnulusLocalArmCount

set_option autoImplicit false
set_option warningAsError true

/-!
# Annular tail bounds over separated scales

We multiply conditional bounds in order from the innermost annulus outwards.
At each application, the events from larger radii are measurable in the
exterior field of the annulus whose bound is applied.
-/

open scoped ENNReal
open MeasureTheory Set

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior

theorem measure_inter_finset_signedK_thresholds_le
    (μ : Measure PlaneSpinState)
    (x : ℝ × ℝ)
    (a b : ℕ → ℝ) (hshift : ∀ i, a i + 1 ≤ b i - 1)
    (s t : ℤ) (m : ℕ) (q : ℝ≥0∞) (I : Finset ℕ) {E : Set PlaneSpinState}
    {R : ℝ} (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E)
    (hbR : ∀ i ∈ I, b i ≤ R)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → b i < a j)
    (hlocal : ∀ i ∈ I, ∀ F : Set PlaneSpinState,
      MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (b i))] F →
      μ (F ∩ {ω | m ≤ continuousSignedK (planeHeight ω) x (a i) (b i) (hshift i) s t}) ≤
        q * μ F) :
    μ (E ∩ {ω | ∀ i ∈ I, m ≤ continuousSignedK (planeHeight ω) x (a i) (b i) (hshift i) s t}) ≤
      q ^ I.card * μ E := by
  let A (i : ℕ) : Set PlaneSpinState :=
    {ω | m ≤ continuousSignedK (planeHeight ω) x (a i) (b i) (hshift i) s t}
  change μ (E ∩ {ω | ∀ i ∈ I, ω ∈ A i}) ≤ q ^ I.card * μ E
  induction I using Finset.induction_on_min with
  | empty => simp
  | insert i J hi ih =>
    have hi' : i ∉ J := fun h => (lt_irrefl i) (hi i h)
    have hiI : i ∈ insert i J := Finset.mem_insert_self i J
    let F := E ∩ {ω | ∀ j ∈ J, ω ∈ A j}
    have hE' : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (b i))] E := by
      refine annulusExteriorSigma_antitone ?_ E hE
      intro z hz
      rw [mem_annulusEvenFaces] at hz ⊢
      exact ⟨hz.1, hz.2.1, hz.2.2.trans (hbR i hiI)⟩
    have hF : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (b i))] F := by
      refine hE'.inter ?_
      have hEq : {ω | ∀ j ∈ J, ω ∈ A j} = ⋂ j : J, A j.1 := by
        ext ω
        simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun h j => h j.1 j.2, fun h j hj => h ⟨j, hj⟩⟩
      rw [hEq]
      apply MeasurableSet.iInter
      intro j
      apply measurableSet_continuousSignedK_threshold_of_disjoint
      refine Finset.disjoint_left.mpr (fun z hza hzb => ?_)
      rw [mem_annulusEvenFaces] at hza hzb
      exact (not_lt_of_ge (hza.2.1.trans hzb.2.2))
        (hsep i hiI j.1 (Finset.mem_insert_of_mem j.2) (hi j.1 j.2))
    have hbound : μ F ≤ q ^ J.card * μ E :=
      ih (fun j hj => hbR j (Finset.mem_insert_of_mem hj))
        (fun j hj k hk => hsep j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
        (fun j hj => hlocal j (Finset.mem_insert_of_mem hj))
    have heq : E ∩ {ω | ∀ j ∈ insert i J, ω ∈ A j} = F ∩ A i := by
      ext ω
      simp only [F, mem_inter_iff, mem_ofPred_eq, Finset.forall_mem_insert]
      tauto
    rw [heq, Finset.card_insert_of_notMem hi', pow_succ', mul_assoc]
    apply (hlocal i hiI F hF).trans
    gcongr

private theorem exists_pow_scale {r R a : ℝ} (hr : 0 < r) (ha : 1 < a)
    (hR : (2 * a) * r ≤ R) :
    ∃ n : ℕ, 0 < n ∧ r * a ^ n ≤ R / 2 ∧ R / r ≤ (2 * a ^ 2) ^ n := by
  have h := pow_unbounded_of_one_lt (R / (2 * r)) ha
  let k := Nat.find h
  have hk : R / (2 * r) < a ^ k := Nat.find_spec h
  have hk₂ : 2 ≤ k := by
    have hscale : a ≤ R / (2 * r) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    by_contra! hk₂
    have hle : a ^ k ≤ a := by
      simpa only [pow_one] using pow_le_pow_right₀ ha.le (show k ≤ 1 by omega)
    exact (not_lt_of_ge (hle.trans hscale)) hk
  let n := k - 1
  have hn : 0 < n := by dsimp [n]; omega
  have hn' : n < k := by omega
  have hk' : n + 1 = k := by omega
  have hlow : a ^ n ≤ R / (2 * r) := le_of_not_gt (Nat.find_min h hn')
  refine ⟨n, hn, ?_, ?_⟩
  · have hlow' := (le_div_iff₀ (by positivity : 0 < 2 * r)).mp hlow
    linarith
  · have hhigh := (div_lt_iff₀ (by positivity : 0 < 2 * r)).mp hk
    rw [← hk', pow_succ] at hhigh
    have hhigh' : R / r < (2 * a) * a ^ n := (div_lt_iff₀ hr).mpr (by linarith)
    apply hhigh'.le.trans
    calc
      _ ≤ (2 * a) ^ n * a ^ n := by
        gcongr
        simpa only [pow_one] using
          pow_le_pow_right₀ (by linarith : 1 ≤ 2 * a) (show 1 ≤ n by omega)
      _ = _ := by rw [← mul_pow]; ring

private theorem decay_after_pow_scale {r R q c : ℝ} (hc : 1 < c) (hr : 0 < r) (hR : 0 < R)
    (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} (hn : R / r ≤ c ^ n) :
    q ^ n ≤ (r / R) ^ (-Real.log q / Real.log c) := by
  let β := -Real.log q / Real.log c
  have hβ : 0 < β := div_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) (Real.log_pos hc)
  have hβlog : β * Real.log c = -Real.log q :=
    div_mul_cancel₀ _ (Real.log_pos hc).ne'
  have hbase : (1 / (c : ℝ)) ^ n ≤ r / R := by
    rw [one_div_pow]
    exact (div_le_div_iff₀ (by positivity) hR).2 (by simpa [mul_comm] using (div_le_iff₀ hr).1 hn)
  have hq : (1 / (c : ℝ)) ^ β = q := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_div (by norm_num) (by linarith),
      Real.log_one, zero_sub, neg_mul, mul_comm (Real.log c) β, hβlog, neg_neg,
      Real.exp_log hq0]
  calc
    q ^ n = ((1 / (c : ℝ)) ^ n) ^ β := by
      rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 1 / c),
        mul_comm, Real.rpow_mul_natCast (by positivity : 0 ≤ 1 / c), hq]
    _ ≤ (r / R) ^ β := Real.rpow_le_rpow (by positivity) hbase hβ.le

/-- Conditional bounds on annuli of a fixed ratio multiply across
concentric annuli with disjoint spin supports. -/
theorem measure_signedK_le_of_fixed_ratio_of_large_ratio
    (μ : Measure PlaneSpinState) (x : ℝ × ℝ) {r R q ratio : ℝ}
    (hratio : 2 ≤ ratio) (hr : 4 ≤ r) (hR : (4 * ratio) * r ≤ R) (hq0 : 0 < q) (hq1 : q < 1)
    (hshift : r + 1 ≤ R - 1) (s t : ℤ) (k : ℕ) {E : Set PlaneSpinState}
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E)
    (hlocal : ∀ (a : ℝ), 4 ≤ a → ∀ (ha : a + 1 ≤ ratio * a - 1) (F : Set PlaneSpinState),
      MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (ratio * a))] F →
      μ (F ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x a (ratio * a) ha s t}) ≤
        ENNReal.ofReal q * μ F) :
    μ (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r R hshift s t}) ≤
      ENNReal.ofReal ((r / R) ^ (-Real.log q / Real.log (8 * ratio ^ 2))) * μ E := by
  have hr0 : 0 < r := by linarith
  let c := 2 * ratio
  have hc : 1 < c := by dsimp [c]; linarith
  have hR' : (2 * c) * r ≤ R := by
    rw [show 2 * c = 4 * ratio by dsimp [c]; ring]
    exact hR
  obtain ⟨n, _, hlow, hhigh⟩ := exists_pow_scale hr0 hc hR'
  have hR0 : 0 < R := (by positivity : 0 < (2 * c) * r).trans_le hR'
  let a (i : ℕ) := 2 * r * c ^ i
  let b (i : ℕ) := ratio * a i
  have ha (i : ℕ) : 2 * r ≤ a i := by
    have hpow : 1 ≤ c ^ i := one_le_pow₀ hc.le
    simpa only [a, mul_one] using mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2 * r)
  have hsh (i : ℕ) : a i + 1 < b i - 1 := by
    change a i + 1 < ratio * a i - 1
    have hratioa := mul_le_mul_of_nonneg_right hratio (by linarith [ha i] : 0 ≤ a i)
    linarith [ha i]
  let hshift' (i : ℕ) := (hsh i).le
  have hbform (i : ℕ) : b i = r * c ^ (i + 1) := by
    simp only [a, b, pow_succ, c]
    ring
  have hb (i : ℕ) (hi : i ∈ Finset.range n) : b i ≤ R / 2 := by
    have hi' : i + 1 ≤ n := Finset.mem_range.mp hi
    rw [hbform]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hc.le hi') hr0.le).trans hlow
  have hsep (i : ℕ) (_ : i ∈ Finset.range n) (j : ℕ) (_ : j ∈ Finset.range n)
      (hij : i < j) : b i < a j := by
    rw [hbform]
    change r * c ^ (i + 1) < 2 * r * c ^ j
    have hmono : r * c ^ (i + 1) ≤ r * c ^ j :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hc.le hij) hr0.le
    have hpos : 0 < r * c ^ j := mul_pos hr0 (pow_pos (zero_lt_one.trans hc) _)
    linarith
  have hsub : (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r R hshift s t}) ⊆
      E ∩ {ω | ∀ i ∈ Finset.range n,
        k ≤ continuousSignedK (planeHeight ω) x (a i) (b i) (hshift' i) s t} := by
    rintro ω ⟨hω, hcount⟩
    refine ⟨hω, fun i hi => ?_⟩
    change k ≤ continuousSignedK (planeHeight ω) x r R hshift s t at hcount
    exact hcount.trans (continuousSignedK_le_of_concentric_subannulus (planeHeight ω) x
      hr0.le hshift (show r ≤ a i by linarith [ha i])
      (show b i < R by linarith [hb i hi]) (hsh i) s t)
  calc
    _ ≤ μ (E ∩ {ω | ∀ i ∈ Finset.range n,
        k ≤ continuousSignedK (planeHeight ω) x (a i) (b i) (hshift' i) s t}) := measure_mono hsub
    _ ≤ ENNReal.ofReal q ^ n * μ E := by
      simpa only [Finset.card_range] using measure_inter_finset_signedK_thresholds_le μ x a b hshift'
        s t k (ENNReal.ofReal q) (Finset.range n) hE
        (fun i hi => (hb i hi).trans (by linarith)) hsep
        (fun i _ F hF => hlocal (a i) (by linarith [ha i]) (hshift' i) F hF)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_pow hq0.le]
      gcongr
      have heq : 2 * c ^ 2 = 8 * ratio ^ 2 := by dsimp [c]; ring
      rw [heq] at hhigh
      exact decay_after_pow_scale (by nlinarith : 1 < 8 * ratio ^ 2) hr0 hR0 hq0 hq1 hhigh

private theorem measure_signedK_le_of_doubling_of_large_ratio
    (μ : Measure PlaneSpinState) (x : ℝ × ℝ) {r R q : ℝ}
    (hr : 4 ≤ r) (hR : 8 * r ≤ R) (hq0 : 0 < q) (hq1 : q < 1)
    (hshift : r + 1 ≤ R - 1) (s t : ℤ) (k : ℕ) {E : Set PlaneSpinState}
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E)
    (hlocal : ∀ (a : ℝ), 4 ≤ a → ∀ (ha : a + 1 ≤ 2 * a - 1) (F : Set PlaneSpinState),
      MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * a))] F →
      μ (F ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x a (2 * a) ha s t}) ≤
        ENNReal.ofReal q * μ F) :
    μ (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r R hshift s t}) ≤
      ENNReal.ofReal ((r / R) ^ (-Real.log q / Real.log 32)) * μ E := by
  simpa only [show (8 : ℝ) * 2 ^ 2 = 32 by norm_num] using
    measure_signedK_le_of_fixed_ratio_of_large_ratio μ x (ratio := 2) (by norm_num) hr
      (by simpa only [show (4 : ℝ) * 2 = 8 by norm_num] using hR) hq0 hq1 hshift s t k hE hlocal

/-- A uniform conditional bound on a fixed threshold at doubling scales
gives power-law decay in the ratio of the radii. -/
theorem measure_signedK_le_of_doubling
    (μ : Measure PlaneSpinState) (x : ℝ × ℝ) {r R q : ℝ}
    (hr : 4 ≤ r) (hR : 2 * r ≤ R) (hq0 : 0 < q) (hq1 : q < 1)
    (hshift : r + 1 ≤ R - 1) (s t : ℤ) (k : ℕ) {E : Set PlaneSpinState}
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E)
    (hlocal : ∀ (a : ℝ), 4 ≤ a → ∀ (ha : a + 1 ≤ 2 * a - 1) (F : Set PlaneSpinState),
      MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * a))] F →
      μ (F ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x a (2 * a) ha s t}) ≤
        ENNReal.ofReal q * μ F) :
    μ (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r R hshift s t}) ≤
      ENNReal.ofReal ((r / R) ^ (-Real.log q / Real.log 32)) * μ E := by
  by_cases hlarge : 8 * r ≤ R
  · exact measure_signedK_le_of_doubling_of_large_ratio μ x hr hlarge hq0 hq1 hshift s t k hE hlocal
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hρ : R / r ≤ (32 : ℝ) ^ (1 : ℕ) :=
    (div_le_iff₀ hr0).mpr (by simp only [pow_one]; linarith)
  have hdecay : q ≤ (r / R) ^ (-Real.log q / Real.log 32) := by
    simpa only [pow_one] using decay_after_pow_scale (by norm_num : (1 : ℝ) < 32) hr0 hR0 hq0 hq1 hρ
  have hshr : r + 1 < 2 * r - 1 := by linarith
  have hE' : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E := by
    refine annulusExteriorSigma_antitone ?_ E hE
    intro z hz
    rw [mem_annulusEvenFaces] at hz ⊢
    exact ⟨hz.1, hz.2.1, hz.2.2.trans hR⟩
  have hsub : (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r R hshift s t}) ⊆
      E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshr.le s t} := by
    rintro ω ⟨hω, hcount⟩
    refine ⟨hω, ?_⟩
    rcases hR.eq_or_lt with hEq | hlt
    · subst R
      exact hcount
    · exact hcount.trans (continuousSignedK_le_of_concentric_subannulus (planeHeight ω) x
        hr0.le hshift le_rfl hlt hshr s t)
  apply (measure_mono hsub).trans ((hlocal r hr hshr.le E hE').trans ?_)
  gcongr

/-- The first-defect bound across separated doubled annuli. -/
theorem measure_first_signedK_le_of_doubling
    (μ : Measure PlaneSpinState) (x : ℝ × ℝ) {r R q : ℝ}
    (hr : 4 ≤ r) (hR : 8 * r ≤ R) (hq0 : 0 < q) (hq1 : q < 1)
    (hshift : r + 1 ≤ R - 1) {E : Set PlaneSpinState}
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E)
    (hlocal : ∀ (a : ℝ), 4 ≤ a → ∀ (ha : a + 1 ≤ 2 * a - 1) (F : Set PlaneSpinState),
      MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * a))] F →
      μ (F ∩ {ω | 1 ≤ continuousSignedK (planeHeight ω) x a (2 * a) ha 1 (-1)}) ≤
        ENNReal.ofReal q * μ F) :
    μ (E ∩ {ω | 1 ≤ continuousSignedK (planeHeight ω) x r R hshift 1 (-1)}) ≤
      ENNReal.ofReal ((r / R) ^ (-Real.log q / Real.log 32)) * μ E :=
  measure_signedK_le_of_doubling_of_large_ratio μ x hr hR hq0 hq1 hshift 1 (-1) 1 hE hlocal

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
