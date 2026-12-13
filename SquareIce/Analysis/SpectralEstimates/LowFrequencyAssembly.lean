import SquareIce.Analysis.SpectralEstimates.LowFrequency
import SquareIce.Analysis.SpectralEstimates.DyadicSummation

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


end

end SquareIce.Analysis.O2LowFrequencyAssembly
