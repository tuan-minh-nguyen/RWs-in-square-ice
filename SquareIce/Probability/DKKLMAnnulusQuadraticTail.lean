import SquareIce.Probability.DKKLMAnnulusLocalArmCount
import SquareIce.Probability.DKKLMAnnulusArmCapacity
import SquareIce.Probability.DKKLMAnnulusScaleProduct
import SquareIce.TorusLimit.DKKLMPlaneSpinLimit
import SquareIce.Components.O1SpinFlipSourceInput
import SquareIce.Components.ContinuousArmSourceProbability

set_option autoImplicit false
set_option warningAsError true

/-!
# Quadratic tail at a doubling scale

Using the deterministic grid inclusion, we apply the separated-box
estimate with the exterior spins as the conditioning field. The linear
capacity bound ensures that every grid radius to which we apply the local
estimate is at least four. This is the step from (343) and (344) in DKKLM,
arXiv:2603.06268v1, to the quadratic bound from a local geometric tail.
-/

open Filter MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior

open SeparatedAnnulusGrid

/-- Apply the grid estimate after discarding `cutoff` arms from
each local count. The global threshold pays for all discarded arms. -/
theorem measure_doubling_continuousSignedK_grid_threshold_le_of_sub
    (μ : Measure PlaneSpinState) (x : ℝ × ℝ)
    {r : ℝ} (hr : 4 ≤ r) (hshift : r + 1 ≤ 2 * r - 1)
    {m K : ℕ} (hm : 4 ≤ m) (hK : 3 ≤ K) (s t : ℤ) (cutoff : ℕ)
    {q b : ℝ≥0∞} (hqb : q ≤ b ^ 2) (hb : b ≤ 1)
    (E : Set PlaneSpinState)
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E)
    (htail : ∀ (y : ℝ × ℝ) (a : ℝ), 4 ≤ a → ∀ (ha : a + 1 ≤ 2 * a - 1)
      (k : ℕ) (A : Set PlaneSpinState),
      MeasurableSet[annulusExteriorSigma (annulusEvenFaces y 0 (2 * a))] A →
      μ (A ∩ {ω | k ≤ continuousSignedK (planeHeight ω) y a (2 * a) ha s t - cutoff}) ≤ q ^ k * μ A) :
    μ (E ∩ {ω | 100 * (K + cutoff) * m ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift s t}) ≤
      25 * ((b ^ K * ((1 - b)⁻¹) ^ 20) ^ (m ^ 2) * μ E) := by
  let a := r / (4 * (m : ℝ))
  have hm0 : 0 < m := by omega
  by_cases ha : 4 ≤ a
  · have hr' : 4 * (m : ℝ) * a = r := by
      dsimp only [a]
      field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast hm0.ne']
    have hR' : 8 * (m : ℝ) * a = 2 * r := by linarith
    have hshiftA : a + 1 ≤ 2 * a - 1 := by linarith
    have hshiftR : 4 * (m : ℝ) * a + 1 ≤ 8 * (m : ℝ) * a - 1 := by
      simpa only [hr', hR'] using hshift
    have hE' : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (8 * (m : ℝ) * a))] E := by
      exact Eq.mpr (congrArg (fun R : ℝ =>
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E) hR') hE
    have hg := measure_sum_grid_continuousSignedK_sub_ge_le μ (K := K) hm0 x
      (by linarith : 0 < a) hshiftA s t cutoff E hqb hb hE'
      (fun u k A hA => htail (gridCentre x a u.1) a ha hshiftA k A hA)
    apply (measure_mono ?_).trans hg
    rintro ω ⟨hωE, hωK⟩
    refine ⟨hωE, ?_⟩
    change 100 * (K + cutoff) * m ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift s t at hωK
    have hglobal : 100 * (K + cutoff) * m ≤ continuousSignedK (planeHeight ω) x
        (4 * (m : ℝ) * a) (8 * (m : ℝ) * a) hshiftR s t := by
      simpa only [hr', hR'] using hωK
    let X (u : annulusGrid m) :=
      continuousSignedK (planeHeight ω) (gridCentre x a u.1) a (2 * a) hshiftA s t
    have hlocal : 25 * (K + cutoff) * m ^ 2 ≤ ∑ u, X u :=
      sum_grid_continuousSignedK_ge_of_continuousSignedK (planeHeight ω) x ha hm
        (by omega : 1 ≤ K + cutoff) hshiftA hshiftR hglobal
    have hcost : (20 * m ^ 2) * cutoff ≤ (25 * m ^ 2) * cutoff :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    have hsum : (∑ u, X u) ≤ (∑ u, (X u - cutoff)) + (20 * m ^ 2) * cutoff := by
      calc
        _ ≤ ∑ u : annulusGrid m, (X u - cutoff + cutoff) :=
          Finset.sum_le_sum (fun u _ => by omega)
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_coe, card_annulusGrid, nsmul_eq_mul, Nat.cast_id]
    have heq : 25 * (K + cutoff) * m ^ 2 = 25 * (K * m ^ 2) + (25 * m ^ 2) * cutoff := by ring
    rw [heq] at hlocal
    change 25 * (K * m ^ 2) ≤ ∑ u : annulusGrid m, (X u - cutoff)
    omega
  · have hempty :
      (E ∩ {ω | 100 * (K + cutoff) * m ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift s t}) =
        ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨_, hω⟩
      apply ha
      have hle : 280 * m ≤ 100 * (K + cutoff) * m :=
        Nat.mul_le_mul_right m (by omega)
      exact four_le_annulusGridRadius_of_continuousSignedK (by linarith) hshift s t hm0
        (hle.trans hω)
    rw [hempty, measure_empty]
    exact zero_le

/-- Apply the grid estimate at the global threshold `100 * K * m`. -/
theorem measure_doubling_continuousSignedK_grid_threshold_le
    (μ : Measure PlaneSpinState) (x : ℝ × ℝ)
    {r : ℝ} (hr : 4 ≤ r) (hshift : r + 1 ≤ 2 * r - 1)
    {m K : ℕ} (hm : 4 ≤ m) (hK : 3 ≤ K) (s t : ℤ)
    {q b : ℝ≥0∞} (hqb : q ≤ b ^ 2) (hb : b ≤ 1)
    (E : Set PlaneSpinState)
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E)
    (htail : ∀ (y : ℝ × ℝ) (a : ℝ), 4 ≤ a → ∀ (ha : a + 1 ≤ 2 * a - 1)
      (k : ℕ) (A : Set PlaneSpinState),
      MeasurableSet[annulusExteriorSigma (annulusEvenFaces y 0 (2 * a))] A →
      μ (A ∩ {ω | k ≤ continuousSignedK (planeHeight ω) y a (2 * a) ha s t}) ≤ q ^ k * μ A) :
    μ (E ∩ {ω | 100 * K * m ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift s t}) ≤
      25 * ((b ^ K * ((1 - b)⁻¹) ^ 20) ^ (m ^ 2) * μ E) := by
  simpa only [add_zero] using measure_doubling_continuousSignedK_grid_threshold_le_of_sub
    μ x hr hshift hm hK s t 0 hqb hb E hE
      (fun y a ha hsh k A hA => by simpa only [Nat.sub_zero] using htail y a ha hsh k A hA)

private theorem exists_grid_exponential_threshold {b : ℝ≥0∞} (hb : b < 1) :
    ∃ K : ℕ, 3 ≤ K ∧ b ^ K * ((1 - b)⁻¹) ^ 20 ≤ ENNReal.ofReal (1 / 50) := by
  have hfinite : ((1 - b)⁻¹) ^ (20 : ℕ) ≠ ∞ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hb).ne')
  have hlim : Tendsto (fun K : ℕ => b ^ K * ((1 - b)⁻¹) ^ (20 : ℕ)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hb) (Or.inr hfinite)
  have hpos : 0 < ENNReal.ofReal (1 / 50) := ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨K, hK, hlt⟩ := ((eventually_ge_atTop (3 : ℕ)).and
    (hlim.eventually (gt_mem_nhds hpos))).exists
  exact ⟨K, hK, hlt.le⟩

private theorem absorb_grid_prefactor {m : ℕ} (hm : 0 < m) {z w : ℝ≥0∞}
    (hz : z ≤ ENNReal.ofReal (1 / 50)) :
    25 * (z ^ (m ^ 2) * w) ≤ (ENNReal.ofReal (1 / 2)) ^ (m ^ 2) * w := by
  have h25 : (25 : ℝ≥0∞) ≤ (25 : ℝ≥0∞) ^ (m ^ 2) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 25)
      (Nat.succ_le_of_lt (pow_pos hm 2))
  have hprod : (25 : ℝ≥0∞) * ENNReal.ofReal (1 / 50) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 25)]
    norm_num
  calc
    25 * (z ^ (m ^ 2) * w) = (25 * z ^ (m ^ 2)) * w := (mul_assoc _ _ _).symm
    _ ≤ ((25 : ℝ≥0∞) ^ (m ^ 2) * (ENNReal.ofReal (1 / 50)) ^ (m ^ 2)) * w := by gcongr
    _ = _ := by rw [← mul_pow, hprod]

/-- A geometric bound at large thresholds on doubled annuli suffices
for a quadratic bound at those thresholds. At each tile we subtract the
cutoff before applying the separated-grid estimate. -/
theorem exists_doubling_continuousSignedK_quadratic_tail_above
    (μ : Measure PlaneSpinState) (s t : ℤ) (cutoff : ℕ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (htail : ∀ (x : ℝ × ℝ) (r : ℝ), 4 ≤ r → ∀ (hshift : r + 1 ≤ 2 * r - 1)
      (k : ℕ), cutoff ≤ k → ∀ (E : Set PlaneSpinState),
      MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E →
      μ (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift s t}) ≤
        (ENNReal.ofReal q) ^ k * μ E) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (x : ℝ × ℝ) (r : ℝ), 4 ≤ r → ∀ (hshift : r + 1 ≤ 2 * r - 1)
        (k : ℕ), cutoff ≤ k → ∀ (E : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E →
        μ (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift s t}) ≤
          ENNReal.ofReal (c ^ ((k : ℝ) ^ 2)) * μ E := by
  let b := (1 + q) / 2
  have hb : 0 < b := by dsimp only [b]; linarith
  have hb1 : b < 1 := by dsimp only [b]; linarith
  have hbq : q ≤ b := by dsimp only [b]; linarith
  have hbhalf : (1 / 2 : ℝ) ≤ b := by dsimp only [b]; linarith
  have hqb : ENNReal.ofReal q ≤ (ENNReal.ofReal b) ^ (2 : ℕ) := by
    rw [← ENNReal.ofReal_pow hb.le]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [b]
    nlinarith [sq_nonneg (1 - q)]
  obtain ⟨K, hK, hthreshold⟩ := exists_grid_exponential_threshold (ENNReal.ofReal_lt_one.mpr hb1)
  let B := 100 * (K + cutoff)
  have hB : 0 < B := Nat.mul_pos (by norm_num) (by omega)
  have hBr : 0 < (B : ℝ) := by exact_mod_cast hB
  let c := b ^ (1 / ((2 * (B : ℝ)) ^ 2))
  have hform (k : ℕ) : c ^ ((k : ℝ) ^ 2) = b ^ (((k : ℝ) / (2 * (B : ℝ))) ^ 2) := by
    dsimp only [c]
    rw [← Real.rpow_mul hb.le, div_pow]
    congr 1
    ring
  refine ⟨c, Real.rpow_pos_of_pos hb _, Real.rpow_lt_one hb.le hb1 (by positivity), ?_⟩
  intro x r hr hshift n hn E hE
  rw [hform]
  let m := n / B
  have hlo : B * m ≤ n := Nat.mul_div_le n B
  have hhi : n < B * (m + 1) := by
    rw [Nat.mul_comm B]
    exact (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self _)
  by_cases hm : 4 ≤ m
  · have hupper : n ≤ 2 * B * m := by
      calc
        n ≤ B * (m + 1) := hhi.le
        _ ≤ B * (2 * m) := Nat.mul_le_mul_left B (by omega)
        _ = 2 * B * m := by ring
    have hupper' : (n : ℝ) ≤ 2 * (B : ℝ) * (m : ℝ) := by exact_mod_cast hupper
    have hexp : ((n : ℝ) / (2 * (B : ℝ))) ^ 2 ≤ (m : ℝ) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm (m : ℝ)] using hupper')
    have hsubtail (y : ℝ × ℝ) (a : ℝ) (ha : 4 ≤ a) (hsh : a + 1 ≤ 2 * a - 1)
        (k : ℕ) (F : Set PlaneSpinState)
        (hF : MeasurableSet[annulusExteriorSigma (annulusEvenFaces y 0 (2 * a))] F) :
        μ (F ∩ {ω | k ≤ continuousSignedK (planeHeight ω) y a (2 * a) hsh s t - cutoff}) ≤
          ENNReal.ofReal q ^ k * μ F := by
      by_cases hk : k = 0
      · subst k
        simpa only [pow_zero, one_mul] using
          (measure_mono (μ := μ) (s := F ∩ {ω | 0 ≤ continuousSignedK
            (planeHeight ω) y a (2 * a) hsh s t - cutoff}) inter_subset_left)
      have hsub : F ∩ {ω | k ≤ continuousSignedK (planeHeight ω) y a (2 * a) hsh s t - cutoff} ⊆
          F ∩ {ω | k + cutoff ≤ continuousSignedK (planeHeight ω) y a (2 * a) hsh s t} := by
        rintro ω ⟨hω, hKω⟩
        change k ≤ continuousSignedK (planeHeight ω) y a (2 * a) hsh s t - cutoff at hKω
        refine ⟨hω, ?_⟩
        change k + cutoff ≤ continuousSignedK (planeHeight ω) y a (2 * a) hsh s t
        omega
      refine (measure_mono hsub).trans ((htail y a ha hsh (k + cutoff) (by omega) F hF).trans ?_)
      exact mul_le_mul_left
        (pow_le_pow_right_of_le_one' (ENNReal.ofReal_lt_one.mpr hq1).le (by omega)) _
    have hg := measure_doubling_continuousSignedK_grid_threshold_le_of_sub μ x hr hshift hm hK
      s t cutoff hqb (ENNReal.ofReal_lt_one.mpr hb1).le E hE hsubtail
    have hsub : (E ∩ {ω | n ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift s t}) ⊆
        E ∩ {ω | B * m ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift s t} :=
      fun _ hω => ⟨hω.1, hlo.trans hω.2⟩
    apply (measure_mono hsub).trans (hg.trans ?_)
    apply (absorb_grid_prefactor (by omega) hthreshold).trans
    gcongr
    · rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← Real.rpow_natCast, Nat.cast_pow]
      apply ENNReal.ofReal_le_ofReal
      exact (Real.rpow_le_rpow (by norm_num) hbhalf (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_ge hb hb1.le hexp)
  · have hN : (n : ℝ) ≤ 4 * (B : ℝ) := by
      exact_mod_cast hhi.le.trans (Nat.mul_le_mul_left B (by omega : m + 1 ≤ 4))
        |>.trans_eq (Nat.mul_comm B 4)
    have hbone : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hB
    have hB2 : 4 * (B : ℝ) ≤ (2 * (B : ℝ)) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hbone) hBr.le]
    have hexp : ((n : ℝ) / (2 * (B : ℝ))) ^ 2 ≤ n := by
      rw [div_pow]
      apply (div_le_iff₀ (by positivity)).mpr
      have h := mul_le_mul_of_nonneg_left (hN.trans hB2) (Nat.cast_nonneg n)
      nlinarith
    apply (htail x r hr hshift n hn E hE).trans
    gcongr
    · rw [← ENNReal.ofReal_pow hq.le, ← Real.rpow_natCast]
      apply ENNReal.ofReal_le_ofReal
      exact (Real.rpow_le_rpow hq.le hbq (Nat.cast_nonneg _)).trans
        (Real.rpow_le_rpow_of_exponent_ge hb hb1.le hexp)

/-- A uniform geometric bound for the signed counter on doubled annuli
implies a uniform quadratic exponent on those same annuli. -/
theorem exists_doubling_continuousSignedK_quadratic_tail
    (μ : Measure PlaneSpinState) (s t : ℤ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (htail : ∀ (x : ℝ × ℝ) (r : ℝ), 4 ≤ r → ∀ (hshift : r + 1 ≤ 2 * r - 1)
      (k : ℕ) (E : Set PlaneSpinState),
      MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E →
      μ (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift s t}) ≤
        (ENNReal.ofReal q) ^ k * μ E) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (x : ℝ × ℝ) (r : ℝ), 4 ≤ r → ∀ (hshift : r + 1 ≤ 2 * r - 1)
        (k : ℕ) (E : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E →
        μ (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift s t}) ≤
          ENNReal.ofReal (c ^ ((k : ℝ) ^ 2)) * μ E := by
  obtain ⟨c, hc, hc₁, h⟩ := exists_doubling_continuousSignedK_quadratic_tail_above μ s t 0 hq hq1
    (fun x r hr hshift k _ E hE => htail x r hr hshift k E hE)
  exact ⟨c, hc, hc₁, fun x r hr hshift k E hE => h x r hr hshift k (Nat.zero_le _) E hE⟩

/-- A local geometric tail at ratio two suffices for the full quadratic
annular exponent in DKKLM Theorem 19.7. The conditional bound is written
using intersection masses, so no positivity assumption on the conditioning
event is needed. -/
theorem exists_continuousSignedK_quadratic_tail_of_doubling
    (μ : Measure PlaneSpinState) (s t : ℤ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (htail : ∀ (x : ℝ × ℝ) (r : ℝ), 4 ≤ r → ∀ (hshift : r + 1 ≤ 2 * r - 1)
      (k : ℕ) (E : Set PlaneSpinState),
      MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E →
      μ (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift s t}) ≤
        ENNReal.ofReal q ^ k * μ E) :
    ∃ β : ℝ, 0 < β ∧
      ∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R → ∀ (hshift : r + 1 ≤ R - 1)
        (k : ℕ) (E : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E →
        μ (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r R hshift s t}) ≤
          ENNReal.ofReal ((r / R) ^ (β * (k : ℝ) ^ 2)) * μ E := by
  obtain ⟨c, hc, hc1, hcTail⟩ := exists_doubling_continuousSignedK_quadratic_tail μ s t hq hq1 htail
  let β := -Real.log c / Real.log 32
  have hβ : 0 < β := div_pos (neg_pos.mpr (Real.log_neg hc hc1)) (Real.log_pos (by norm_num))
  refine ⟨β, hβ, fun x r R hr hR hshift k E hE => ?_⟩
  by_cases hk : k = 0
  · subst k
    simpa only [Nat.cast_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul] using
      (measure_mono (μ := μ) (s := E ∩ {ω | 0 ≤ continuousSignedK
        (planeHeight ω) x r R hshift s t}) inter_subset_left)
  · let qk := c ^ ((k : ℝ) ^ 2)
    have hqk : 0 < qk := Real.rpow_pos_of_pos hc _
    have hkpos : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hqk1 : qk < 1 := Real.rpow_lt_one hc.le hc1 (by positivity)
    have h := measure_signedK_le_of_doubling μ x hr hR hqk hqk1 hshift s t k hE
      (fun a ha hshiftA F hF => hcTail x a ha hshiftA k F hF)
    have hβk : -Real.log qk / Real.log 32 = β * (k : ℝ) ^ 2 := by
      simp only [qk, β, Real.log_rpow hc]
      ring
    simpa only [hβk] using h

open InfiniteVolume UnpinnedDKKLM Client

/-- The arm estimate of Proposition 3.4 on the arrow law, from the local
conditional estimate for the positive orientation of its unpinned spin law. -/
theorem exists_actualContinuousK_quadratic_tail_of_doubling
    (π : ProbabilityMeasure Environment) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (htail : ∀ (x : ℝ × ℝ) (r : ℝ), 4 ≤ r → ∀ (hshift : r + 1 ≤ 2 * r - 1)
      (k : ℕ) (E : Set PlaneSpinState),
      MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * r))] E →
      (planeSpinLaw π : Measure PlaneSpinState)
        (E ∩ {ω | k ≤ continuousSignedK (planeHeight ω) x r (2 * r) hshift 1 (-1)}) ≤
        ENNReal.ofReal q ^ k * (planeSpinLaw π : Measure PlaneSpinState) E) :
    ∃ β : ℝ, 0 < β ∧
      ∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R → ∀ (hshift : r + 1 ≤ R - 1)
        (k : ℕ), (π : Measure Environment) {ω | k ≤ actualContinuousK ω x r R hshift} ≤
          2 * ENNReal.ofReal ((r / R) ^ (β * (k : ℝ) ^ 2)) := by
  let μ : Measure PlaneSpinState := planeSpinLaw π
  obtain ⟨β, hβ, h⟩ := exists_continuousSignedK_quadratic_tail_of_doubling μ 1 (-1) hq hq1 htail
  refine ⟨β, hβ, fun x r R hr hR hshift k => ?_⟩
  have hp : μ {ω | k ≤ continuousSignedK (planeHeight ω) x r R hshift 1 (-1)} ≤
      ENNReal.ofReal ((r / R) ^ (β * (k : ℝ) ^ 2)) := by
    simpa only [univ_inter, measure_univ, mul_one] using
      h x r R hr hR hshift k Set.univ MeasurableSet.univ
  have hn : μ {ω | k ≤ continuousSignedK (planeHeight ω) x r R hshift (-1) 1} ≤
      ENNReal.ofReal ((r / R) ^ (β * (k : ℝ) ^ 2)) := by
    rw [measure_continuousSignedK_swap_of_spinFlip planeGaugeFlip_involutive
      (measurePreserving_planeGaugeFlip_planeSpinLaw π) planeHeight evenSpin_planeGaugeFlip]
    exact hp
  have hrep : ∀ᵐ ω ∂μ, HeightRep ω.1 (planeHeight ω) ∧ Even (planeHeight ω 0) := by
    apply ae_of_all
    rintro ⟨ω, g⟩
    refine ⟨heightRep_add_const (normalizedHeight_rep ω) (twoGaugeOffset g), ?_⟩
    change Even (normalizedHeight ω 0 + twoGaugeOffset g)
    rw [normalizedHeight_zero, zero_add]
    cases g <;> simp [twoGaugeOffset]
  exact measure_actualContinuousK_quadratic_tail measurable_fst.aemeasurable
    (map_fst_planeSpinLaw π) planeHeight hrep x hshift k β hp hn

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
