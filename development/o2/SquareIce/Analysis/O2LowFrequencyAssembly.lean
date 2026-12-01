import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import SquareIce.Analysis.O2LowFrequency
import SquareIce.Analysis.O2DyadicSummation

/-!
# Summation of the low-frequency drift on the actual augmented Lp space

The source is the norm-convergent series of regularized band forcings.
The massive inverse and the two differences commute with its sum.
The maximal current estimate needed for qlow8 is a separate probabilistic
input; the final deterministic eighth-moment comparison is recorded here.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory

namespace SquareIce.Analysis.O2LowFrequencyAssembly

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2LowFrequency
open SquareIce.Analysis.O2DyadicSummation

noncomputable section

/-- Scalar threshold for the manuscript's splitting index. -/
theorem splitting_threshold (a J : ℕ) (T L B : ℝ) (_hT : 0 ≤ T)
    (hL : 0 < L) (_hB : 0 ≤ B)
    (hJ : (J : ℝ) + 1 ≤ B * L)
    (hpow : Real.sqrt T * L ^ (a + 2) ≤ (2 : ℝ) ^ J)
    (hlarge : B ^ a ≤ L ^ 2) :
    Real.sqrt T * dyadicRate a J ≤ 1 := by
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (J : ℝ) + 1) hJ a
  have hpoly : ((J : ℝ) + 1) ^ a ≤ L ^ (a + 2) := by
    calc
      _ ≤ (B * L) ^ a := hp
      _ = B ^ a * L ^ a := mul_pow _ _ _
      _ ≤ L ^ 2 * L ^ a := mul_le_mul_of_nonneg_right hlarge (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  unfold dyadicRate
  have htwo : (0 : ℝ) < 2 ^ J := by positivity
  rw [one_div, inv_pow, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ htwo, one_mul]
  exact (mul_le_mul_of_nonneg_left hpoly (Real.sqrt_nonneg T)).trans hpow

/-- The prefix length is zero when the first band is beyond the
chosen splitting index. This version also covers that case. -/
theorem splitting_threshold_shift (a N J : ℕ) (T : ℝ) (_hT : 0 ≤ T)
    (hJ : Real.sqrt T * dyadicRate a J ≤ 1)
    (hN : J ≤ N → Real.sqrt T * dyadicRate a N ≤ 1) :
    Real.sqrt T * dyadicRate a (N + (J - N)) ≤ 1 := by
  by_cases h : N ≤ J
  · rwa [Nat.add_sub_of_le h]
  · have h' : J ≤ N := by omega
    simpa only [Nat.sub_eq_zero_of_le h', Nat.add_zero] using hN h'

/-- The exact half-rate resolvent applied to a summed source, with the
norm estimates obtained from summable per-band bounds. -/
theorem summed_halfRate_corrector
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a N K : ℕ) {T : ℝ} (hT : 0 < T)
    (f : ℕ → Lp ℂ p (law D)) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ k, ‖f k‖ ≤ C * dyadicRate a (N + k))
    (hw : ∀ k, ‖(2 : ℂ) • walkResolvent D p (2 / T) (f k)‖ ≤
      (C * Real.sqrt T) * min 1 (Real.sqrt T * dyadicRate a (N + k)))
    (hg : ∀ (i : Fin 2) k,
      ‖translateLp D p (step i) ((2 : ℂ) • walkResolvent D p (2 / T) (f k)) -
        (2 : ℂ) • walkResolvent D p (2 / T) (f k)‖ ≤
      C * min 1 (Real.sqrt T * dyadicRate a (N + k)))
    (hthreshold : Real.sqrt T * dyadicRate a (N + K) ≤ 1) :
    let v := ∑' k, f k
    let w := (2 : ℂ) • walkResolvent D p (2 / T) v
    Summable f ∧
      ((T⁻¹ : ℝ) : ℂ) • w + (1 / 2 : ℂ) • phaseDirichlet D p w = v ∧
      ‖w‖ ≤ C * Real.sqrt T * ((K : ℝ) + dyadicRateSum a) ∧
      ∀ i : Fin 2, ‖translateLp D p (step i) w - w‖ ≤
        C * ((K : ℝ) + dyadicRateSum a) := by
  dsimp only
  let L := (2 : ℂ) • walkResolvent D p (2 / T)
  let G (i : Fin 2) := (translateLp D p (step i)).toContinuousLinearMap -
    ContinuousLinearMap.id ℂ (Lp ℂ p (law D))
  have hs := (summable_and_norm_tsum_le_dyadicRate a N C hC f hf).1
  have hsum := summable_and_norm_tsum_le_min_dyadicRate a N K
    (Real.sqrt T) (C * Real.sqrt T) (Real.sqrt_nonneg T)
    (mul_nonneg hC (Real.sqrt_nonneg T)) (fun k => L (f k)) hw hthreshold
  have he : L (∑' k, f k) = ∑' k, L (f k) := L.map_tsum hs
  refine ⟨hs, halfRate_resolvent_rightInverse D p hT _, ?_, fun i => ?_⟩
  · change ‖L (∑' k, f k)‖ ≤ _
    rw [he]
    exact hsum.2
  · change ‖G i (L (∑' k, f k))‖ ≤ _
    rw [he, (G i).map_tsum hsum.1]
    exact (summable_and_norm_tsum_le_min_dyadicRate a N K
      (Real.sqrt T) C (Real.sqrt_nonneg T) hC
      (fun k => G i (L (f k))) (hg i) hthreshold).2

/-- The last deterministic comparison in qlow8, after the genuine
forward/backward maximal eighth-moment estimate has been established. -/
theorem eighth_moment_comparison (T C L A u g : ℝ)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (_hL : 0 ≤ L) (hu : 0 ≤ u) (hg : 0 ≤ g)
    (hu' : u ≤ Real.sqrt T * L) (hg' : g ≤ L)
    (hA : A ≤ C * (T ^ 4 * g ^ 8 + u ^ 8)) :
    A ≤ 2 * C * T ^ 4 * L ^ 8 := by
  have hgu := pow_le_pow_left₀ hg hg' 8
  have huu := pow_le_pow_left₀ hu hu' 8
  have he : (Real.sqrt T * L) ^ 8 = T ^ 4 * L ^ 8 := by
    calc
      _ = (Real.sqrt T)^8 * L^8 := mul_pow _ _ _
      _ = ((Real.sqrt T)^2)^4 * L^8 := by rw [← pow_mul]
      _ = _ := by rw [Real.sq_sqrt hT]
  rw [he] at huu
  calc
    A ≤ C * (T ^ 4 * g ^ 8 + u ^ 8) := hA
    _ ≤ C * (T ^ 4 * L ^ 8 + T ^ 4 * L ^ 8) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hgu (by positivity)) huu) hC
    _ = _ := by ring

/-- Choice of the splitting index at the manuscript's time scale.
The explicit large-time condition is automatic since log T tends to
infinity. The bound on J-N retains the cancellation of the initial
dyadic index; bounding J alone would lose the required logarithmic rate. -/
theorem exists_logarithmic_splitting_index (a N : ℕ) {T : ℝ} (hT : 1 ≤ T)
    (hlarge : ((a + 3 : ℕ) / Real.log 2 + 2 : ℝ) ^ a ≤
      (1 + Real.log T)^2) :
    ∃ J : ℕ, Real.sqrt T * dyadicRate a J ≤ 1 ∧
      ((J - N : ℕ) : ℝ) ≤
        1 + (max 0 (Real.log (Real.sqrt T / (2 : ℝ)^N)) +
          (a + 2 : ℕ) * Real.log (1 + Real.log T)) / Real.log 2 := by
  let L : ℝ := 1 + Real.log T
  let B : ℝ := (a + 3 : ℕ) / Real.log 2 + 2
  let X : ℝ := Real.sqrt T * L ^ (a + 2)
  let q : ℝ := Real.log X / Real.log 2
  let J : ℕ := ⌈q⌉₊
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hT]
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX : 1 ≤ X := by
    dsimp [X]
    have hs : 1 ≤ Real.sqrt T := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hT
    exact one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ hL)
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have hq : 0 ≤ q := div_nonneg (Real.log_nonneg hX) hlog2.le
  have hceil : q ≤ (J : ℝ) := Nat.le_ceil q
  have hceil' : (J : ℝ) < q + 1 := Nat.ceil_lt_add_one hq
  have hqeq : q = (Real.log (Real.sqrt T) + (a + 2 : ℕ) * Real.log L) /
      Real.log 2 := by
    unfold q X
    rw [Real.log_mul (Real.sqrt_pos.2 ht).ne' (pow_pos hLp _).ne',
      Real.log_pow]
  have hlogL : Real.log L ≤ L := by
    linarith [Real.log_le_sub_one_of_pos hLp]
  have hlogT : Real.log (Real.sqrt T) ≤ L := by
    rw [Real.log_sqrt ht.le]
    dsimp [L]
    linarith [Real.log_nonneg hT]
  have hqB : q ≤ ((a + 3 : ℕ) : ℝ) / Real.log 2 * L := by
    rw [hqeq,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hlog2.le
    push_cast
    nlinarith only [hlogT,mul_le_mul_of_nonneg_left hlogL
      (show 0 ≤ (a : ℝ) + 2 by positivity)]
  have hJB : (J : ℝ) + 1 ≤ B * L := by
    dsimp [B]
    nlinarith only [hqB,hceil',hL]
  have hpow : X ≤ (2 : ℝ)^J := by
    apply (Real.log_le_log_iff hXp (by positivity)).1
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog2).1 hceil
  refine ⟨J,splitting_threshold a J T L B ht.le hLp (by positivity)
    hJB hpow hlarge, ?_⟩
  have hdiff : q - (N : ℝ) =
      (Real.log (Real.sqrt T / (2 : ℝ)^N) +
        (a + 2 : ℕ) * Real.log L) / Real.log 2 := by
    rw [hqeq,Real.log_div (Real.sqrt_pos.2 ht).ne' (by positivity : (2:ℝ)^N ≠ 0),
      Real.log_pow]
    field_simp
    ring
  have hright : 0 ≤ 1 +
      (max 0 (Real.log (Real.sqrt T / (2 : ℝ)^N)) +
        (a + 2 : ℕ) * Real.log L) / Real.log 2 := by
    have h := Real.log_nonneg hL
    positivity
  by_cases hNJ : N ≤ J
  · rw [Nat.cast_sub hNJ]
    have hdiff' : q - (N : ℝ) ≤
        (max 0 (Real.log (Real.sqrt T / (2 : ℝ)^N)) +
          (a + 2 : ℕ) * Real.log L) / Real.log 2 := by
      rw [hdiff]
      exact div_le_div_of_nonneg_right (add_le_add_right (le_max_right _ _) _) hlog2.le
    change (J : ℝ) - N ≤ _
    dsimp only [L] at hdiff'
    linarith only [hceil',hdiff']
  · rw [Nat.sub_eq_zero_of_le (by omega : J ≤ N),Nat.cast_zero]
    exact hright

/-- If the starting index exceeds the splitting index, the summable
tail is still uniformly bounded. This avoids an unnecessary monotonicity
assumption on the polynomial times geometric sequence. -/
theorem summable_min_from_logarithmic_split
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (a N J : ℕ) (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (u : ℕ → E) (hu : ∀ k, ‖u k‖ ≤ C * min 1 (A * dyadicRate a (N+k)))
    (hJ : A * dyadicRate a J ≤ 1) :
    Summable u ∧ ‖∑' k, u k‖ ≤
      C * (((J-N : ℕ) : ℝ) + dyadicRateSum a + dyadicRateSum a ^ 2) := by
  have hD := dyadicRateSum_nonneg a
  by_cases hNJ : N ≤ J
  · have h := summable_and_norm_tsum_le_min_dyadicRate a N (J-N) A C hA hC u hu
      (by rwa [Nat.add_sub_of_le hNJ])
    refine ⟨h.1,h.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hC
  · have hN : J ≤ N := by omega
    have hrate : dyadicRate a N ≤ dyadicRate a J * dyadicRateSum a := by
      have hb := dyadicRate_add_le a J (N-J)
      rw [Nat.add_sub_of_le hN] at hb
      have ht : dyadicRate a (N-J) ≤ dyadicRateSum a :=
        (summable_dyadicRate a).le_tsum (N-J) (fun k _ => dyadicRate_nonneg a k)
      exact hb.trans (mul_le_mul_of_nonneg_left ht (dyadicRate_nonneg a J))
    have hsmall (k : ℕ) : ‖u k‖ ≤ (C*A)*dyadicRate a (N+k) := by
      calc
        _ ≤ C*min 1 (A*dyadicRate a (N+k)) := hu k
        _ ≤ C*(A*dyadicRate a (N+k)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hC
        _ = _ := by ring
    have hs := summable_and_norm_tsum_le_dyadicRate a N (C*A)
      (mul_nonneg hC hA) u hsmall
    refine ⟨hs.1,hs.2.trans ?_⟩
    calc
      _ ≤ (C*A)*(dyadicRate a J*dyadicRateSum a)*dyadicRateSum a :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrate (mul_nonneg hC hA)) hD
      _ = C*(A*dyadicRate a J)*(dyadicRateSum a)^2 := by ring
      _ ≤ C*1*(dyadicRateSum a)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hC) (sq_nonneg _)
      _ ≤ _ := by
        rw [Nat.sub_eq_zero_of_le hN,Nat.cast_zero,zero_add,mul_one]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hD) hC

end

end SquareIce.Analysis.O2LowFrequencyAssembly
