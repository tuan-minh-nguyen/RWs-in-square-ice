import SquareIce.MainMomentStatement
import Mathlib

/-!
# Deterministic Laplace-to-time estimates

This file isolates the final Tauberian passage in Nguyen's proof for square ice.
No monotonicity of the moment function is assumed.
-/

open scoped BigOperators Topology
open Set MeasureTheory intervalIntegral

namespace SquareIce


/-- Integrating the squared-triangle increment bound gives the averaged bound
`N(t) ≤ (4/t) ∫₀^t N(s) ds`. -/
theorem moment_le_four_div_mul_integral
    (N : ℝ → ℝ) {t : ℝ} (ht : 0 < t)
    (hNint : IntervalIntegrable N volume 0 t)
    (hstep : ∀ s ∈ Icc (0 : ℝ) t, N t ≤ 2 * N s + 2 * N (t - s)) :
    N t ≤ (4 / t) * ∫ s in (0 : ℝ)..t, N s := by
  have hNrefl : IntervalIntegrable (fun s ↦ N (t - s)) volume 0 t := by
    simpa using (hNint.comp_sub_left t).symm
  have havg : (∫ _s in (0 : ℝ)..t, N t) ≤
      ∫ s in (0 : ℝ)..t, (2 * N s + 2 * N (t - s)) :=
    intervalIntegral.integral_mono_on ht.le intervalIntegrable_const
      ((hNint.const_mul 2).add (hNrefl.const_mul 2)) hstep
  have hrefl : (∫ s in (0 : ℝ)..t, N (t - s)) = ∫ s in (0 : ℝ)..t, N s := by
    simpa using intervalIntegral.integral_comp_sub_left N (a := (0 : ℝ)) (b := t) t
  rw [intervalIntegral.integral_add (hNint.const_mul 2) (hNrefl.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hrefl] at havg
  simp only [intervalIntegral.integral_const, sub_zero, zero_sub, smul_eq_mul,
    mul_zero, sub_zero] at havg
  have hlin : t * N t ≤ 4 * ∫ s in (0 : ℝ)..t, N s := by
    convert havg using 1 <;> ring
  calc
    N t = (t * N t) / t := by field_simp
    _ ≤ (4 * ∫ s in (0 : ℝ)..t, N s) / t :=
      div_le_div_of_nonneg_right hlin ht.le
    _ = (4 / t) * ∫ s in (0 : ℝ)..t, N s := by ring

/-- The interval average is bounded by the full Laplace integral at mass `1/t`.
The factor `exp 1` comes from `exp (-s/t) ≥ exp (-1)` on `0 < s ≤ t`. -/
theorem integral_le_exp_mul_laplace
    (N : ℝ → ℝ) {t : ℝ} (ht : 0 < t)
    (hNnonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ N s)
    (hNint : IntervalIntegrable N volume 0 t)
    (hDint : IntegrableOn (fun s ↦ Real.exp (-(1 / t) * s) * N s) (Ioi (0 : ℝ))) :
    (∫ s in (0 : ℝ)..t, N s) ≤ Real.exp 1 * secondMomentLaplace N (1 / t) := by
  let w : ℝ → ℝ := fun s ↦ Real.exp (-(1 / t) * s) * N s
  have hIocIoi : Ioc (0 : ℝ) t ⊆ Ioi 0 := fun _s hs ↦ hs.1
  have hwIoc : IntegrableOn w (Ioc (0 : ℝ) t) := hDint.mono_set hIocIoi
  have hw_nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] w := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.exp_pos _).le (hNnonneg s hs)
  have hw_le : (∫ s in Ioc (0 : ℝ) t, w s) ≤ ∫ s in Ioi (0 : ℝ), w s :=
    setIntegral_mono_set hDint hw_nonneg (Filter.Eventually.of_forall hIocIoi)
  have hpoint : ∀ s ∈ Ioc (0 : ℝ) t, N s ≤ Real.exp 1 * w s := by
    intro s hs
    have hst : s / t ≤ 1 := by
      rw [div_le_one ht]
      exact hs.2
    have hexp : Real.exp (-1) ≤ Real.exp (-(1 / t) * s) := by
      apply Real.exp_le_exp.mpr
      have : s / t = (1 / t) * s := by ring
      linarith
    have hNs : 0 ≤ N s := hNnonneg s hs.1
    dsimp [w]
    calc
      N s = Real.exp 1 * (Real.exp (-1) * N s) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      _ ≤ Real.exp 1 * (Real.exp (-(1 / t) * s) * N s) := by
        gcongr
  have hcomp : (∫ s in Ioc (0 : ℝ) t, N s) ≤ ∫ s in Ioc (0 : ℝ) t, Real.exp 1 * w s :=
    setIntegral_mono_on hNint.1 (hwIoc.const_mul _) measurableSet_Ioc hpoint
  rw [MeasureTheory.integral_const_mul] at hcomp
  rw [intervalIntegral.integral_of_le ht.le]
  change (∫ s in Ioc (0 : ℝ) t, N s) ≤ Real.exp 1 * ∫ s in Ioi (0 : ℝ), w s
  exact hcomp.trans (mul_le_mul_of_nonneg_left hw_le (Real.exp_pos 1).le)

/-- Exact form of the upper Tauberian implication used in the main theorem. -/
theorem moment_le_four_exp_div_mul_laplace
    (N : ℝ → ℝ) {t : ℝ} (ht : 0 < t)
    (hNnonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ N s)
    (hNint : IntervalIntegrable N volume 0 t)
    (hDint : IntegrableOn (fun s ↦ Real.exp (-(1 / t) * s) * N s) (Ioi (0 : ℝ)))
    (hstep : ∀ s ∈ Icc (0 : ℝ) t, N t ≤ 2 * N s + 2 * N (t - s)) :
    N t ≤ (4 * Real.exp 1 / t) * secondMomentLaplace N (1 / t) := by
  calc
    N t ≤ (4 / t) * ∫ s in (0 : ℝ)..t, N s :=
      moment_le_four_div_mul_integral N ht hNint hstep
    _ ≤ (4 / t) * (Real.exp 1 * secondMomentLaplace N (1 / t)) :=
      mul_le_mul_of_nonneg_left
        (integral_le_exp_mul_laplace N ht hNnonneg hNint hDint) (by positivity)
    _ = (4 * Real.exp 1 / t) * secondMomentLaplace N (1 / t) := by ring

/-- Length-`t` consecutive half-open blocks cover `[0,∞)`. -/
lemma iUnion_nat_Ico_eq_Ici {t : ℝ} (ht : 0 < t) :
    (⋃ n : ℕ, Ico ((n : ℝ) * t) ((n : ℝ) * t + t)) = Ici 0 := by
  apply Subset.antisymm
  · refine iUnion_subset fun n ↦ ?_
    intro x hx
    exact le_trans (mul_nonneg (Nat.cast_nonneg n) ht.le) hx.1
  · intro x hx
    have hxt : 0 ≤ x / t := div_nonneg hx ht.le
    let n : ℕ := ⌊x / t⌋₊
    have hnle : (n : ℝ) ≤ x / t := by
      dsimp [n]
      exact Nat.floor_le hxt
    have hnlt : x / t < (n : ℝ) + 1 := by
      dsimp [n]
      exact Nat.lt_floor_add_one (x / t)
    apply mem_iUnion.mpr
    refine ⟨n, ?_, ?_⟩
    · exact (le_div_iff₀ ht).mp hnle
    · have hx' : x < ((n : ℝ) + 1) * t := (div_lt_iff₀ ht).mp hnlt
      have heq : (n : ℝ) * t + t = ((n : ℝ) + 1) * t := by ring
      rw [heq]
      exact hx'

/-- Consecutive length-`t` blocks are pairwise disjoint. -/
lemma pairwise_disjoint_nat_Ico {t : ℝ} (ht : 0 < t) :
    Pairwise (Function.onFun Disjoint
      (fun n : ℕ ↦ Ico ((n : ℝ) * t) ((n : ℝ) * t + t))) := by
  intro n m hnm
  apply Set.disjoint_left.mpr
  intro x hxn hxm
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · have hbound : (n : ℝ) * t + t ≤ (m : ℝ) * t := by
      calc
        (n : ℝ) * t + t = ((n + 1 : ℕ) : ℝ) * t := by push_cast; ring
        _ ≤ (m : ℝ) * t := by
          apply mul_le_mul_of_nonneg_right _ ht.le
          exact_mod_cast Nat.succ_le_of_lt hlt
    have hxlt : x < (n : ℝ) * t + t := hxn.2
    have hmx : (m : ℝ) * t ≤ x := hxm.1
    linarith
  · have hbound : (m : ℝ) * t + t ≤ (n : ℝ) * t := by
      calc
        (m : ℝ) * t + t = ((m + 1 : ℕ) : ℝ) * t := by push_cast; ring
        _ ≤ (n : ℝ) * t := by
          apply mul_le_mul_of_nonneg_right _ ht.le
          exact_mod_cast Nat.succ_le_of_lt hgt
    have hxlt : x < (m : ℝ) * t + t := hxm.2
    have hnx : (n : ℝ) * t ≤ x := hxn.1
    linarith

/-- Exact decomposition of a weighted Laplace integral into consecutive blocks.
The `HasSum` formulation retains the summability proof. -/
theorem hasSum_laplace_nat_blocks
    (N : ℝ → ℝ) {lam t : ℝ} (ht : 0 < t)
    (hDint : IntegrableOn (fun u ↦ Real.exp (-lam * u) * N u) (Ioi (0 : ℝ))) :
    HasSum (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t,
      Real.exp (-lam * ((n : ℝ) * t + s)) * N ((n : ℝ) * t + s))
      (secondMomentLaplace N lam) := by
  let w : ℝ → ℝ := fun u ↦ Real.exp (-lam * u) * N u
  have hUnion := iUnion_nat_Ico_eq_Ici ht
  have hfici : IntegrableOn w (Ici (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (f := w) (b := (0 : ℝ)) (by finiteness)).mpr hDint
  have hfi : IntegrableOn w (⋃ n : ℕ, Ico ((n : ℝ) * t) ((n : ℝ) * t + t)) := by
    rwa [hUnion]
  have hbase := hasSum_integral_iUnion (μ := volume)
    (fun n : ℕ ↦ measurableSet_Ico) (pairwise_disjoint_nat_Ico ht) hfi
  rw [hUnion, integral_Ici_eq_integral_Ioi] at hbase
  change HasSum (fun n : ℕ ↦ ∫ u in Ico ((n : ℝ) * t) ((n : ℝ) * t + t), w u)
    (secondMomentLaplace N lam) at hbase
  apply hbase.congr_fun
  intro n
  change (∫ s in (0 : ℝ)..t, w ((n : ℝ) * t + s)) = _
  rw [integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (n : ℝ) * t ≤ (n : ℝ) * t + t by linarith)]
  simpa using intervalIntegral.integral_comp_add_left w (a := (0 : ℝ)) (b := t) ((n : ℝ) * t)

/-- The block inequality in the paper gives an explicit upper bound for the
Laplace transform at mass `1/(q*t)`. -/
theorem laplace_le_block_series
    (N : ℝ → ℝ) {t q : ℝ} (ht : 0 < t) (hq : 0 < q)
    (hNnonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ N s)
    (hNint : IntervalIntegrable N volume 0 t)
    (hDint : IntegrableOn (fun u ↦ Real.exp (-(1 / (q * t)) * u) * N u) (Ioi (0 : ℝ)))
    (hblock : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) t,
      N ((n : ℝ) * t + s) ≤ 2 * (n : ℝ) ^ 2 * N t + 2 * N s) :
    secondMomentLaplace N (1 / (q * t)) ≤
      (2 * t * N t) * (∑' n : ℕ, (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / q)) +
      (2 * ∫ s in (0 : ℝ)..t, N s) * (∑' n : ℕ, Real.exp (-(n : ℝ) / q)) := by
  have hqt : 0 < q * t := mul_pos hq ht
  have h2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / q)) := by
    apply (Real.summable_pow_mul_exp_neg_nat_mul 2 (r := 1 / q) (by positivity)).congr
    intro n
    congr 2
    ring
  have h0 : Summable (fun n : ℕ ↦ Real.exp (-(n : ℝ) / q)) := by
    have h := Real.summable_pow_mul_exp_neg_nat_mul 0 (r := 1 / q) (by positivity)
    apply h.congr
    intro n
    simp only [pow_zero, one_mul]
    congr 1
    ring
  have hb : ∀ n : ℕ,
      (∫ s in (0 : ℝ)..t,
        Real.exp (-(1 / (q * t)) * ((n : ℝ) * t + s)) * N ((n : ℝ) * t + s)) ≤
      (2 * t * N t) * ((n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / q)) +
        (2 * ∫ u in (0 : ℝ)..t, N u) * Real.exp (-(n : ℝ) / q) := by
    intro n
    let w : ℝ → ℝ := fun u ↦ Real.exp (-(1 / (q * t)) * u) * N u
    have hle : (n : ℝ) * t ≤ (n : ℝ) * t + t := by linarith
    have hsub : Ioc ((n : ℝ) * t) ((n : ℝ) * t + t) ⊆ Ioi (0 : ℝ) := by
      intro u hu
      have hu0 : 0 ≤ (n : ℝ) * t := mul_nonneg (Nat.cast_nonneg n) ht.le
      exact lt_of_le_of_lt hu0 hu.1
    have hwblock : IntegrableOn w (Ioc ((n : ℝ) * t) ((n : ℝ) * t + t)) :=
      hDint.mono_set hsub
    have hwint : IntervalIntegrable w volume ((n : ℝ) * t) ((n : ℝ) * t + t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr hwblock
    have hwtr : IntervalIntegrable (fun s ↦ w ((n : ℝ) * t + s)) volume 0 t := by
      simpa using hwint.comp_add_left ((n : ℝ) * t)
    have hrhs : IntervalIntegrable (fun s ↦ Real.exp (-(n : ℝ) / q) *
        (2 * (n : ℝ) ^ 2 * N t + 2 * N s)) volume 0 t := by
      exact (intervalIntegrable_const.add (hNint.const_mul 2)).const_mul _
    have hpoint : ∀ s ∈ Icc (0 : ℝ) t,
        w ((n : ℝ) * t + s) ≤ Real.exp (-(n : ℝ) / q) *
          (2 * (n : ℝ) ^ 2 * N t + 2 * N s) := by
      intro s hs
      have hfactor : Real.exp (-(1 / (q * t)) * ((n : ℝ) * t + s)) =
          Real.exp (-(n : ℝ) / q) * Real.exp (-(1 / (q * t)) * s) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [ht.ne', hq.ne']
        <;> ring
      have hFle : Real.exp (-(1 / (q * t)) * s) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hnonneg : 0 ≤ (1 / (q * t)) * s :=
          mul_nonneg (by positivity) hs.1
        linarith
      have hNb : 0 ≤ N ((n : ℝ) * t + s) := by
        apply hNnonneg
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg n) ht.le) hs.1
      change Real.exp (-(1 / (q * t)) * ((n : ℝ) * t + s)) *
        N ((n : ℝ) * t + s) ≤ _
      rw [hfactor]
      calc
        Real.exp (-(n : ℝ) / q) * Real.exp (-(1 / (q * t)) * s) *
            N ((n : ℝ) * t + s) =
            Real.exp (-(n : ℝ) / q) *
              (Real.exp (-(1 / (q * t)) * s) * N ((n : ℝ) * t + s)) := by ring
        _ ≤ Real.exp (-(n : ℝ) / q) * N ((n : ℝ) * t + s) :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hNb hFle) (Real.exp_pos _).le
        _ ≤ Real.exp (-(n : ℝ) / q) * (2 * (n : ℝ) ^ 2 * N t + 2 * N s) :=
          mul_le_mul_of_nonneg_left (hblock n s hs) (Real.exp_pos _).le
    have hint := intervalIntegral.integral_mono_on ht.le hwtr hrhs hpoint
    have heval : (∫ s in (0 : ℝ)..t, Real.exp (-(n : ℝ) / q) *
        (2 * (n : ℝ) ^ 2 * N t + 2 * N s)) =
        Real.exp (-(n : ℝ) / q) *
          (2 * (n : ℝ) ^ 2 * t * N t + 2 * ∫ s in (0 : ℝ)..t, N s) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const (hNint.const_mul 2)]
      simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
      ring
    change (∫ s in (0 : ℝ)..t, w ((n : ℝ) * t + s)) ≤ _
    calc
      (∫ s in (0 : ℝ)..t, w ((n : ℝ) * t + s)) ≤ _ := hint
      _ = Real.exp (-(n : ℝ) / q) *
          (2 * (n : ℝ) ^ 2 * t * N t + 2 * ∫ s in (0 : ℝ)..t, N s) := heval
      _ = _ := by ring
  have hhas := hasSum_laplace_nat_blocks N ht hDint
  have hsum := hhas.summable.tsum_le_tsum hb
    ((h2.mul_left (2 * t * N t)).add
      (h0.mul_left (2 * ∫ s in (0 : ℝ)..t, N s)))
  rw [hhas.tsum_eq,
    (h2.mul_left (2 * t * N t)).tsum_add
      (h0.mul_left (2 * ∫ s in (0 : ℝ)..t, N s)),
    h2.tsum_mul_left (2 * t * N t),
    h0.tsum_mul_left (2 * ∫ s in (0 : ℝ)..t, N s)] at hsum
  exact hsum


/-! ## Explicit exponential/geometric weight estimates -/


noncomputable def massRatio (q : ℝ) : ℝ := Real.exp (-(1 / q))

lemma massRatio_pos {q : ℝ} : 0 < massRatio q := Real.exp_pos _

lemma massRatio_nonneg {q : ℝ} : 0 ≤ massRatio q := massRatio_pos.le

lemma massRatio_lt_one {q : ℝ} (hq : 0 < q) : massRatio q < 1 := by
  rw [massRatio, Real.exp_lt_one_iff]
  have : 0 < 1 / q := by positivity
  linarith

lemma exp_nat_div_eq_massRatio_pow (q : ℝ) (n : ℕ) :
    Real.exp (-(n : ℝ) / q) = massRatio q ^ n := by
  rw [massRatio, ← Real.exp_nat_mul]
  congr 1
  ring

/-- For `0 ≤ x ≤ 1`, `exp (-x) ≤ 1/(1+x) ≤ 1-x/2`. -/
lemma exp_neg_le_one_sub_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  have hpos : 0 < 1 + x := by linarith
  have hexp : 1 + x ≤ Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
  have hinv : 1 / Real.exp x ≤ 1 / (1 + x) :=
    one_div_le_one_div_of_le hpos hexp
  have hfrac : 1 / (1 + x) ≤ 1 - x / 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg x]
  calc
    Real.exp (-x) = 1 / Real.exp x := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / (1 + x) := hinv
    _ ≤ 1 - x / 2 := hfrac

/-- The uniform lower bound for the geometric denominator in the paper. -/
lemma one_div_two_mul_le_one_sub_massRatio {q : ℝ} (hq : 1 ≤ q) :
    1 / (2 * q) ≤ 1 - massRatio q := by
  have hqpos : 0 < q := by linarith
  have hx0 : 0 ≤ 1 / q := by positivity
  have hx1 : 1 / q ≤ 1 := (div_le_one hqpos).mpr hq
  have h := exp_neg_le_one_sub_half hx0 hx1
  change 1 / (2 * q) ≤ 1 - Real.exp (-(1 / q))
  have hid : 1 / (2 * q) = 1 - (1 - (1 / q) / 2) := by ring
  rw [hid]
  linarith

lemma one_sub_massRatio_pos {q : ℝ} (hq : 1 ≤ q) :
    0 < 1 - massRatio q := by
  have hqpos : 0 < q := by linarith
  have hden := one_div_two_mul_le_one_sub_massRatio hq
  have : 0 < 1 / (2 * q) := by positivity
  linarith

lemma one_div_one_sub_massRatio_le {q : ℝ} (hq : 1 ≤ q) :
    1 / (1 - massRatio q) ≤ 2 * q := by
  have hqpos : 0 < q := by linarith
  have hd := one_sub_massRatio_pos hq
  have hden := one_div_two_mul_le_one_sub_massRatio hq
  have hmul : 1 ≤ (1 - massRatio q) * (2 * q) :=
    (div_le_iff₀ (show 0 < 2 * q by positivity)).mp hden
  exact (div_le_iff₀ hd).mpr (by nlinarith)

lemma tsum_massRatio_eq {q : ℝ} (hq : 0 < q) :
    (∑' _n : ℕ, massRatio q ^ _n) = 1 / (1 - massRatio q) := by
  simpa only [one_div] using tsum_geometric_of_lt_one massRatio_nonneg (massRatio_lt_one hq)

lemma tsum_massRatio_le {q : ℝ} (hq : 1 ≤ q) :
    (∑' _n : ℕ, massRatio q ^ _n) ≤ 2 * q := by
  rw [tsum_massRatio_eq (by linarith)]
  exact one_div_one_sub_massRatio_le hq

/-- Exact bound `∑ n² exp (-n/q) ≤ 18 q³` for `q ≥ 1`.
The proof uses Mathlib's binomial generating function, with
`n² ≤ 2 * choose (n+2) 2 + 1`. -/
lemma tsum_nat_sq_mul_massRatio_le {q : ℝ} (hq : 1 ≤ q) :
    (∑' n : ℕ, (n : ℝ) ^ 2 * massRatio q ^ n) ≤ 18 * q ^ 3 := by
  have hqpos : 0 < q := by linarith
  let r := massRatio q
  have hr0 : 0 ≤ r := massRatio_nonneg
  have hr1 : r < 1 := massRatio_lt_one hqpos
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by rwa [Real.norm_of_nonneg hr0])
  have hc : Summable (fun n : ℕ ↦ ((n + 2).choose 2 : ℝ) * r ^ n) :=
    summable_choose_mul_geometric_of_norm_lt_one 2 (by rwa [Real.norm_of_nonneg hr0])
  have hg : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hpoint : ∀ n : ℕ, (n : ℝ) ^ 2 * r ^ n ≤
      2 * (((n + 2).choose 2 : ℝ) * r ^ n) + r ^ n := by
    intro n
    have hn : (n : ℝ) ^ 2 ≤ 2 * ((n + 2).choose 2 : ℝ) + 1 := by
      rw [Nat.cast_choose_two ℝ (n + 2)]
      push_cast
      ring_nf
      have hn0 : 0 ≤ (n : ℝ) := by positivity
      nlinarith
    have := mul_le_mul_of_nonneg_right hn (pow_nonneg hr0 n)
    calc
      (n : ℝ) ^ 2 * r ^ n ≤ (2 * ((n + 2).choose 2 : ℝ) + 1) * r ^ n := this
      _ = 2 * (((n + 2).choose 2 : ℝ) * r ^ n) + r ^ n := by ring
  have hsum := hs.tsum_le_tsum hpoint ((hc.mul_left 2).add hg)
  rw [(hc.mul_left 2).tsum_add hg, hc.tsum_mul_left 2,
    tsum_choose_mul_geometric_of_norm_lt_one 2 (by rwa [Real.norm_of_nonneg hr0])] at hsum
  have hzero : (∑' n : ℕ, r ^ n) = 1 / (1 - r) := by
    dsimp [r]
    exact tsum_massRatio_eq hqpos
  rw [hzero] at hsum
  have hrec : 1 / (1 - r) ≤ 2 * q := by
    dsimp [r]
    exact one_div_one_sub_massRatio_le hq
  have hd : 0 < 1 - r := by
    dsimp [r]
    exact one_sub_massRatio_pos hq
  have hrec3 : 1 / (1 - r) ^ 3 ≤ (2 * q) ^ 3 := by
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) hrec 3
  have hqcube : q ≤ q ^ 3 := by
    have hmul := mul_nonneg (mul_nonneg hqpos.le (sub_nonneg.mpr hq))
      (show 0 ≤ q + 1 by positivity)
    nlinarith
  change (∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n) ≤ 18 * q ^ 3
  calc
    (∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n) ≤
        2 * (1 / (1 - r) ^ (2 + 1)) + 1 / (1 - r) := hsum
    _ = 2 * (1 / (1 - r) ^ 3) + 1 / (1 - r) := by ring_nf
    _ ≤ 2 * (2 * q) ^ 3 + 2 * q := by gcongr
    _ ≤ 18 * q ^ 3 := by nlinarith


/-- Numerical version of the block-series estimate, with all constants explicit. -/
theorem laplace_le_explicit_block_bound
    (N : ℝ → ℝ) {t q : ℝ} (ht : 0 < t) (hq : 1 ≤ q)
    (hNnonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ N s)
    (hNint : IntervalIntegrable N volume 0 t)
    (hDint : IntegrableOn (fun u ↦ Real.exp (-(1 / (q * t)) * u) * N u) (Ioi (0 : ℝ)))
    (hblock : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) t,
      N ((n : ℝ) * t + s) ≤ 2 * (n : ℝ) ^ 2 * N t + 2 * N s) :
    secondMomentLaplace N (1 / (q * t)) ≤
      36 * q ^ 3 * t * N t + 4 * q * ∫ s in (0 : ℝ)..t, N s := by
  have hq0 : 0 < q := by linarith
  have hbase := laplace_le_block_series N ht hq0 hNnonneg hNint hDint hblock
  have he2 : (∑' n : ℕ, (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / q)) =
      ∑' n : ℕ, (n : ℝ) ^ 2 * massRatio q ^ n :=
    tsum_congr fun n ↦ by rw [exp_nat_div_eq_massRatio_pow]
  have he0 : (∑' n : ℕ, Real.exp (-(n : ℝ) / q)) = ∑' n : ℕ, massRatio q ^ n :=
    tsum_congr fun n ↦ exp_nat_div_eq_massRatio_pow q n
  have h2 : (∑' n : ℕ, (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / q)) ≤ 18 * q ^ 3 := by
    rw [he2]
    exact tsum_nat_sq_mul_massRatio_le hq
  have h0 : (∑' n : ℕ, Real.exp (-(n : ℝ) / q)) ≤ 2 * q := by
    rw [he0]
    exact tsum_massRatio_le hq
  have hNt : 0 ≤ N t := hNnonneg t ht.le
  have hI : 0 ≤ ∫ s in (0 : ℝ)..t, N s :=
    intervalIntegral.integral_nonneg ht.le fun s hs ↦ hNnonneg s hs.1
  calc
    secondMomentLaplace N (1 / (q * t)) ≤ _ := hbase
    _ ≤ (2 * t * N t) * (18 * q ^ 3) +
        (2 * ∫ s in (0 : ℝ)..t, N s) * (2 * q) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left h2 (by positivity))
        (mul_le_mul_of_nonneg_left h0 (by positivity))
    _ = 36 * q ^ 3 * t * N t + 4 * q * ∫ s in (0 : ℝ)..t, N s := by ring

/-- A coarse integrated version of the a priori polynomial/logarithmic bound. -/
theorem integral_le_rough_of_moment_le
    (N : ℝ → ℝ) {t A : ℝ} (ht : 0 < t) (hA : 0 ≤ A)
    (hNint : IntervalIntegrable N volume 0 t)
    (hrough : ∀ s ∈ Ici (0 : ℝ), 0 ≤ N s ∧
      N s ≤ A * (1 + s) * Real.sqrt (Real.log (2 + s))) :
    (∫ s in (0 : ℝ)..t, N s) ≤
      A * t * (1 + t) * Real.sqrt (Real.log (2 + t)) := by
  have hpoint : ∀ s ∈ Icc (0 : ℝ) t,
      N s ≤ A * (1 + t) * Real.sqrt (Real.log (2 + t)) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hsA : A * (1 + s) ≤ A * (1 + t) :=
      mul_le_mul_of_nonneg_left (by linarith [hs.2]) hA
    have hlog : Real.sqrt (Real.log (2 + s)) ≤ Real.sqrt (Real.log (2 + t)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith [hs.2]))
    calc
      N s ≤ A * (1 + s) * Real.sqrt (Real.log (2 + s)) := (hrough s hs0).2
      _ ≤ A * (1 + t) * Real.sqrt (Real.log (2 + t)) :=
        mul_le_mul hsA hlog (Real.sqrt_nonneg _)
          (mul_nonneg hA (by linarith))
  calc
    (∫ s in (0 : ℝ)..t, N s) ≤
        ∫ _s in (0 : ℝ)..t, A * (1 + t) * Real.sqrt (Real.log (2 + t)) :=
      intervalIntegral.integral_mono_on ht.le hNint intervalIntegrable_const hpoint
    _ = A * t * (1 + t) * Real.sqrt (Real.log (2 + t)) := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring

/-- Pointwise upper time estimate from the upper Laplace bound. -/
theorem moment_upper_of_laplace
    (N : ℝ → ℝ) {t C : ℝ} (ht : 0 < t)
    (hNnonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ N s)
    (hNint : IntervalIntegrable N volume 0 t)
    (hDint : IntegrableOn (fun s ↦ Real.exp (-(1 / t) * s) * N s) (Ioi (0 : ℝ)))
    (hstep : ∀ s ∈ Icc (0 : ℝ) t, N t ≤ 2 * N s + 2 * N (t - s))
    (hupper : secondMomentLaplace N (1 / t) ≤ C * t ^ 2 * Real.sqrt (Real.log t)) :
    N t ≤ (4 * Real.exp 1 * C) * t * Real.sqrt (Real.log t) := by
  have h := moment_le_four_exp_div_mul_laplace N ht hNnonneg hNint hDint hstep
  have hm : (4 * Real.exp 1 / t) * secondMomentLaplace N (1 / t) ≤
      (4 * Real.exp 1 / t) * (C * t ^ 2 * Real.sqrt (Real.log t)) :=
    mul_le_mul_of_nonneg_left hupper (by positivity)
  calc
    N t ≤ (4 * Real.exp 1 / t) * secondMomentLaplace N (1 / t) := h
    _ ≤ (4 * Real.exp 1 / t) * (C * t ^ 2 * Real.sqrt (Real.log t)) := hm
    _ = (4 * Real.exp 1 * C) * t * Real.sqrt (Real.log t) := by field_simp

/-- Remove the factor `lambda²` from the scaled upper Laplace bound at
`lambda = 1/t`. -/
theorem laplace_upper_of_scaled_at_inv
    (N : ℝ → ℝ) {t C : ℝ} (ht : 0 < t)
    (hscaled : (1 / t) ^ 2 * secondMomentLaplace N (1 / t) ≤
      C * Real.sqrt (Real.log (1 / t)⁻¹)) :
    secondMomentLaplace N (1 / t) ≤ C * t ^ 2 * Real.sqrt (Real.log t) := by
  have hinv : (1 / t)⁻¹ = t := by field_simp
  calc
    secondMomentLaplace N (1 / t) = ((1 / t) ^ 2 * secondMomentLaplace N (1 / t)) * t ^ 2 := by
      field_simp
    _ ≤ (C * Real.sqrt (Real.log (1 / t)⁻¹)) * t ^ 2 :=
      mul_le_mul_of_nonneg_right hscaled (sq_nonneg t)
    _ = C * t ^ 2 * Real.sqrt (Real.log t) := by rw [hinv]; ring

/-- Remove the factor `lambda²` from the scaled lower Laplace bound at
`lambda = 1/(q*t)`. -/
theorem laplace_lower_of_scaled_at_inv_mul
    (N : ℝ → ℝ) {t q c : ℝ} (ht : 0 < t) (hq : 0 < q)
    (hscaled : c * Real.sqrt (Real.log (1 / (q * t))⁻¹) ≤
      (1 / (q * t)) ^ 2 * secondMomentLaplace N (1 / (q * t))) :
    c * (q * t) ^ 2 * Real.sqrt (Real.log (q * t)) ≤ secondMomentLaplace N (1 / (q * t)) := by
  have hqt : 0 < q * t := mul_pos hq ht
  have hinv : (1 / (q * t))⁻¹ = q * t := by field_simp
  have hm := mul_le_mul_of_nonneg_right hscaled (sq_nonneg (q * t))
  calc
    c * (q * t) ^ 2 * Real.sqrt (Real.log (q * t)) =
        (c * Real.sqrt (Real.log (1 / (q * t))⁻¹)) * (q * t) ^ 2 := by
      rw [hinv]
      ring
    _ ≤ ((1 / (q * t)) ^ 2 * secondMomentLaplace N (1 / (q * t))) * (q * t) ^ 2 := hm
    _ = secondMomentLaplace N (1 / (q * t)) := by field_simp

/-- Pointwise lower time estimate from the lower Laplace bound.  The parameter
`q` is fixed after the a priori constant `A` is known. -/
theorem moment_lower_of_laplace
    (N : ℝ → ℝ) {t q c A : ℝ} (ht : 2 ≤ t) (hq : 1 ≤ q) (hA : 0 ≤ A)
    (hqc : 16 * Real.sqrt 2 * A ≤ c * q)
    (hNnonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ N s)
    (hNint : IntervalIntegrable N volume 0 t)
    (hDint : IntegrableOn (fun u ↦ Real.exp (-(1 / (q * t)) * u) * N u) (Ioi (0 : ℝ)))
    (hblock : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) t,
      N ((n : ℝ) * t + s) ≤ 2 * (n : ℝ) ^ 2 * N t + 2 * N s)
    (hrough : ∀ s ∈ Ici (0 : ℝ),
      N s ≤ A * (1 + s) * Real.sqrt (Real.log (2 + s)))
    (hlower : c * (q * t) ^ 2 * Real.sqrt (Real.log (q * t)) ≤ secondMomentLaplace N (1 / (q * t))) :
    c / (72 * q) * t * Real.sqrt (Real.log t) ≤ N t := by
  have ht0 : 0 < t := by linarith
  have hq0 : 0 < q := by linarith
  have hc : 0 ≤ c := by
    by_contra hneg
    have hcq : c * q < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hq0
    have hleft : 0 ≤ 16 * Real.sqrt 2 * A := by positivity
    linarith
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have htq : t ≤ q * t := by
    have hm := mul_nonneg (sub_nonneg.mpr hq) ht0.le
    nlinarith
  have hlogq : Real.sqrt (Real.log t) ≤ Real.sqrt (Real.log (q * t)) :=
    Real.sqrt_le_sqrt (Real.log_le_log ht0 htq)
  have ht_sq : 2 + t ≤ t ^ 2 := by
    have hm := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t + 1 by linarith)
    nlinarith
  have hlogtwo : Real.sqrt (Real.log (2 + t)) ≤
      Real.sqrt 2 * Real.sqrt (Real.log t) := by
    calc
      Real.sqrt (Real.log (2 + t)) ≤ Real.sqrt (2 * Real.log t) :=
        Real.sqrt_le_sqrt ((Real.log_le_log (by positivity) ht_sq).trans_eq
          (by simp [Real.log_pow]))
      _ = Real.sqrt 2 * Real.sqrt (Real.log t) := Real.sqrt_mul (by norm_num) _
  have hroughI := integral_le_rough_of_moment_le N ht0 hA hNint
    (fun s hs ↦ ⟨hNnonneg s hs, hrough s hs⟩)
  have hroughI2 : (∫ s in (0 : ℝ)..t, N s) ≤
      2 * Real.sqrt 2 * A * t ^ 2 * Real.sqrt (Real.log t) := by
    have hm1 : A * t * (1 + t) ≤ A * t * (2 * t) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA ht0.le)
      linarith
    calc
      (∫ s in (0 : ℝ)..t, N s) ≤
          A * t * (1 + t) * Real.sqrt (Real.log (2 + t)) := hroughI
      _ ≤ A * t * (2 * t) * (Real.sqrt 2 * Real.sqrt (Real.log t)) :=
        mul_le_mul hm1 hlogtwo (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * Real.sqrt 2 * A * t ^ 2 * Real.sqrt (Real.log t) := by ring
  have hMass : 8 * Real.sqrt 2 * A * q ≤ (c / 2) * q ^ 2 := by
    calc
      8 * Real.sqrt 2 * A * q = (16 * Real.sqrt 2 * A) * (q / 2) := by ring
      _ ≤ (c * q) * (q / 2) := mul_le_mul_of_nonneg_right hqc (by positivity)
      _ = (c / 2) * q ^ 2 := by ring
  have herrI : 4 * q * (∫ s in (0 : ℝ)..t, N s) ≤
      (c / 2) * q ^ 2 * t ^ 2 * Real.sqrt (Real.log t) := by
    calc
      4 * q * (∫ s in (0 : ℝ)..t, N s) ≤
          4 * q * (2 * Real.sqrt 2 * A * t ^ 2 * Real.sqrt (Real.log t)) :=
        mul_le_mul_of_nonneg_left hroughI2 (by positivity)
      _ = (8 * Real.sqrt 2 * A * q) * (t ^ 2 * Real.sqrt (Real.log t)) := by ring
      _ ≤ ((c / 2) * q ^ 2) * (t ^ 2 * Real.sqrt (Real.log t)) :=
        mul_le_mul_of_nonneg_right hMass (mul_nonneg (sq_nonneg t) (Real.sqrt_nonneg _))
      _ = (c / 2) * q ^ 2 * t ^ 2 * Real.sqrt (Real.log t) := by ring
  have hDlow : c * q ^ 2 * t ^ 2 * Real.sqrt (Real.log t) ≤ secondMomentLaplace N (1 / (q * t)) := by
    calc
      c * q ^ 2 * t ^ 2 * Real.sqrt (Real.log t) =
          c * (q * t) ^ 2 * Real.sqrt (Real.log t) := by ring
      _ ≤ c * (q * t) ^ 2 * Real.sqrt (Real.log (q * t)) :=
        mul_le_mul_of_nonneg_left hlogq (mul_nonneg hc (sq_nonneg _))
      _ ≤ secondMomentLaplace N (1 / (q * t)) := hlower
  have hDup := laplace_le_explicit_block_bound N ht0 hq hNnonneg hNint hDint hblock
  have hmain : (c / 2) * q ^ 2 * t ^ 2 * Real.sqrt (Real.log t) ≤
      36 * q ^ 3 * t * N t := by
    linarith
  rw [show c / (72 * q) * t * Real.sqrt (Real.log t) =
    (c * t * Real.sqrt (Real.log t)) / (72 * q) by ring]
  apply (div_le_iff₀ (show 0 < 72 * q by positivity)).mpr
  have hm := mul_le_mul_of_nonneg_right hmain
    (show 0 ≤ 2 / (q ^ 2 * t) by positivity)
  calc
    c * t * Real.sqrt (Real.log t) =
        ((c / 2) * q ^ 2 * t ^ 2 * Real.sqrt (Real.log t)) * (2 / (q ^ 2 * t)) := by
      field_simp [hq0.ne', ht0.ne']
      <;> ring
    _ ≤ (36 * q ^ 3 * t * N t) * (2 / (q ^ 2 * t)) := hm
    _ = N t * (72 * q) := by
      field_simp [hq0.ne', ht0.ne']
      <;> ring

/-- Eventual time bounds directly from the two-sided Laplace statement in
`thm:main`, once the paper's increment and a priori estimates are available.
The constants are explicit; no regular variation or monotonicity is assumed. -/
theorem eventual_time_bounds_of_laplace_log_bounds
    (N : ℝ → ℝ) {C lam0 A : ℝ} (hC : 1 < C) (hlam0 : 0 < lam0) (hA : 0 ≤ A)
    (hLaplace : ∀ lam : ℝ, 0 < lam → lam ≤ lam0 →
      C⁻¹ * Real.sqrt (Real.log lam⁻¹) ≤ lam ^ 2 * secondMomentLaplace N lam ∧
      lam ^ 2 * secondMomentLaplace N lam ≤ C * Real.sqrt (Real.log lam⁻¹))
    (hNnonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ N s)
    (hNint : ∀ t : ℝ, 0 < t → IntervalIntegrable N volume 0 t)
    (hDint : ∀ lam : ℝ, 0 < lam →
      IntegrableOn (fun s ↦ Real.exp (-lam * s) * N s) (Ioi (0 : ℝ)))
    (hstep : ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) t,
      N t ≤ 2 * N s + 2 * N (t - s))
    (hblock : ∀ t : ℝ, 0 < t → ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) t,
      N ((n : ℝ) * t + s) ≤ 2 * (n : ℝ) ^ 2 * N t + 2 * N s)
    (hrough : ∀ s ∈ Ici (0 : ℝ),
      N s ≤ A * (1 + s) * Real.sqrt (Real.log (2 + s))) :
    ∃ K T : ℝ, 1 < K ∧ ∀ t : ℝ, T ≤ t →
      K⁻¹ * (t * Real.sqrt (Real.log t)) ≤ N t ∧
      N t ≤ K * (t * Real.sqrt (Real.log t)) := by
  have hC0 : 0 < C := by linarith
  let q : ℝ := max 1 (16 * Real.sqrt 2 * A * C)
  have hq : 1 ≤ q := le_max_left _ _
  have hq0 : 0 < q := by dsimp [q] at hq ⊢; linarith
  have hqC : 16 * Real.sqrt 2 * A * C ≤ q := le_max_right _ _
  have hqc : 16 * Real.sqrt 2 * A ≤ C⁻¹ * q := by
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hC0).mpr hqC
  let K : ℝ := 1 + 4 * Real.exp 1 * C + 72 * q * C
  have hKupper : 4 * Real.exp 1 * C ≤ K := by
    have htail : 0 ≤ 1 + 72 * q * C := by positivity
    dsimp [K]
    linarith
  have hKden : 72 * q * C ≤ K := by
    have hhead : 0 ≤ 1 + 4 * Real.exp 1 * C := by positivity
    dsimp [K]
    linarith
  have hK : 1 < K := by
    have hpos : 0 < 4 * Real.exp 1 * C + 72 * q * C := by positivity
    dsimp [K]
    linarith
  have hK0 : 0 < K := by linarith
  let T : ℝ := max 2 (max (1 / lam0) (1 / (q * lam0)))
  refine ⟨K, T, hK, ?_⟩
  intro t ht
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := by linarith
  have htU : 1 / lam0 ≤ t :=
    ((le_max_left _ _).trans (le_max_right 2 _)).trans ht
  have htL : 1 / (q * lam0) ≤ t :=
    ((le_max_right _ _).trans (le_max_right 2 _)).trans ht
  have hsmallU : 1 / t ≤ lam0 := by
    apply (div_le_iff₀ ht0).mpr
    have hm := (div_le_iff₀ hlam0).mp htU
    simpa [mul_comm] using hm
  have hsmallL : 1 / (q * t) ≤ lam0 := by
    apply (div_le_iff₀ (mul_pos hq0 ht0)).mpr
    have hm := (div_le_iff₀ (mul_pos hq0 hlam0)).mp htL
    simpa [mul_assoc, mul_comm, mul_left_comm] using hm
  have hscaledU := (hLaplace (1 / t) (by positivity) hsmallU).2
  have hDupper := laplace_upper_of_scaled_at_inv N ht0 hscaledU
  have hu := moment_upper_of_laplace N ht0
    (fun s hs ↦ hNnonneg s (mem_Ici.mpr hs.le)) (hNint t ht0) (hDint (1 / t) (by positivity))
    (hstep t ht0) hDupper
  have hscaledL := (hLaplace (1 / (q * t)) (by positivity) hsmallL).1
  have hDlower := laplace_lower_of_scaled_at_inv_mul N ht0 hq0 hscaledL
  have hl := moment_lower_of_laplace N ht2 hq hA hqc hNnonneg (hNint t ht0)
    (hDint (1 / (q * t)) (by positivity)) (hblock t ht0) hrough hDlower
  have hweight : 0 ≤ t * Real.sqrt (Real.log t) :=
    mul_nonneg ht0.le (Real.sqrt_nonneg _)
  have hden0 : 0 < 72 * q * C := by positivity
  have hinvK : K⁻¹ ≤ (72 * q * C)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hden0 hKden
  have hcid : C⁻¹ / (72 * q) = (72 * q * C)⁻¹ := by
    field_simp [hC0.ne', hq0.ne']
  constructor
  · calc
      K⁻¹ * (t * Real.sqrt (Real.log t)) ≤
          (72 * q * C)⁻¹ * (t * Real.sqrt (Real.log t)) :=
        mul_le_mul_of_nonneg_right hinvK hweight
      _ = C⁻¹ / (72 * q) * t * Real.sqrt (Real.log t) := by rw [hcid]; ring
      _ ≤ N t := hl
  · calc
      N t ≤ (4 * Real.exp 1 * C) * t * Real.sqrt (Real.log t) := hu
      _ = (4 * Real.exp 1 * C) * (t * Real.sqrt (Real.log t)) := by ring
      _ ≤ K * (t * Real.sqrt (Real.log t)) :=
        mul_le_mul_of_nonneg_right hKupper hweight

end SquareIce
