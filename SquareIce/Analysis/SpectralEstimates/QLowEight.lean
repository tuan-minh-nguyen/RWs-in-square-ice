import SquareIce.Analysis.SpectralEstimates.ActualBandLowFrequency

/-!
# The manuscript logarithm in `qlow8`

The dyadic splitting theorem has a logarithmic majorant which is convenient
for its proof but is not the majorant printed in the manuscript.  This file
compares the two expressions and then transports the actual two-direction
half-rate resolvent bounds to the manuscript logarithm.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory

namespace SquareIce.Analysis.O2QLowEight

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.O2DyadicSummation
open SquareIce.Analysis.O2LowFrequencyAssembly
open SquareIce.Analysis.O2ActualBandLowFrequency
open SquareIce.Analysis.CumulativePhysicalOrthogonality

noncomputable section

/-- The logarithm in the manuscript's `qlowmul` and `qlow8` estimates.
Here `2^N` is the starting dyadic radius `R`. -/
def manuscriptEll (N : ℕ) (T : ℝ) : ℝ :=
  1 + max 0 (Real.log (Real.sqrt T / (2 : ℝ) ^ N)) +
    Real.log (Real.log (3 + T))

/-- The logarithmic majorant produced directly by the dyadic splitting
proof.  It is kept explicit so that the comparison cannot alter any mass or
normalization in the resolvent estimate. -/
def summedLowFrequencyLog (a N : ℕ) (T : ℝ) : ℝ :=
  1 + (max 0 (Real.log (Real.sqrt T / (2 : ℝ) ^ N)) +
      ((a + 2 : ℕ) : ℝ) * Real.log (1 + Real.log T)) / Real.log 2 +
    dyadicRateSum a + dyadicRateSum a ^ 2

/-- A uniform comparison constant, depending only on the polynomial
exponent of the dyadic rate. -/
def manuscriptLogConstant (a : ℕ) : ℝ :=
  1 + (1 + ((a + 2 : ℕ) : ℝ)) / Real.log 2 +
    dyadicRateSum a + dyadicRateSum a ^ 2

private lemma one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  have h := Real.le_log_one_add_of_nonneg (x := (3 : ℝ)) (by norm_num)
  norm_num at h
  linarith

private lemma one_le_log_three_add {T : ℝ} (hT : 1 ≤ T) :
    (1 : ℝ) ≤ Real.log (3 + T) := by
  apply one_le_log_four.trans
  exact Real.log_le_log (by norm_num) (by linarith)

private lemma one_le_manuscriptEll (N : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    1 ≤ manuscriptEll N T := by
  have hlog : 0 ≤ Real.log (Real.log (3 + T)) :=
    Real.log_nonneg (one_le_log_three_add hT)
  have hmax : 0 ≤ max 0 (Real.log (Real.sqrt T / (2 : ℝ) ^ N)) :=
    le_max_left _ _
  unfold manuscriptEll
  linarith

private lemma log_one_add_log_le_manuscriptEll (N : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    Real.log (1 + Real.log T) ≤ manuscriptEll N T := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hlog : (1 : ℝ) ≤ Real.log (3 + T) := one_le_log_three_add hT
  have hmono : Real.log T ≤ Real.log (3 + T) :=
    Real.log_le_log hT0 (by linarith)
  have htwo : 1 + Real.log T ≤ 2 * Real.log (3 + T) := by linarith
  have hp : 0 < 1 + Real.log T := by
    have := Real.log_nonneg hT
    linarith
  have hlogmul := Real.log_le_log hp htwo
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
    (zero_lt_one.trans_le hlog).ne'] at hlogmul
  have hlogtwo : Real.log 2 ≤ (1 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hmax : 0 ≤ max 0 (Real.log (Real.sqrt T / (2 : ℝ) ^ N)) :=
    le_max_left _ _
  unfold manuscriptEll
  linarith

private lemma manuscriptLogConstant_pos (a : ℕ) : 0 < manuscriptLogConstant a := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD := dyadicRateSum_nonneg a
  unfold manuscriptLogConstant
  positivity

/-- The exact logarithmic comparison needed after the dyadic split.  In
particular, no additional large-time condition is introduced. -/
theorem summedLowFrequencyLog_le_manuscriptEll (a N : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    summedLowFrequencyLog a N T ≤ manuscriptLogConstant a * manuscriptEll N T := by
  let E := manuscriptEll N T
  let D := dyadicRateSum a
  let x := max 0 (Real.log (Real.sqrt T / (2 : ℝ) ^ N))
  let y := Real.log (1 + Real.log T)
  have hE : 1 ≤ E := one_le_manuscriptEll N hT
  have hx : x ≤ E := by
    have hlog : 0 ≤ Real.log (Real.log (3 + T)) :=
      Real.log_nonneg (one_le_log_three_add hT)
    dsimp [x, E, manuscriptEll]
    linarith
  have hy : y ≤ E := log_one_add_log_le_manuscriptEll N hT
  have hD : 0 ≤ D := dyadicRateSum_nonneg a
  have hDE : D ≤ D * E := by
    calc
      D = D * 1 := by ring
      _ ≤ D * E := mul_le_mul_of_nonneg_left hE hD
  have hD2E : D ^ 2 ≤ D ^ 2 * E := by
    calc
      D ^ 2 = D ^ 2 * 1 := by ring
      _ ≤ D ^ 2 * E := mul_le_mul_of_nonneg_left hE (sq_nonneg D)
  have hnum : x + ((a + 2 : ℕ) : ℝ) * y ≤ E + ((a + 2 : ℕ) : ℝ) * E :=
    add_le_add hx (mul_le_mul_of_nonneg_left hy (by positivity))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hnum hlog.le
  change 1 + (x + ((a + 2 : ℕ) : ℝ) * y) / Real.log 2 + D + D ^ 2 ≤
    (1 + (1 + ((a + 2 : ℕ) : ℝ)) / Real.log 2 + D + D ^ 2) * E
  calc
    _ ≤ E + (E + ((a + 2 : ℕ) : ℝ) * E) / Real.log 2 + D * E + D ^ 2 * E :=
      add_le_add (add_le_add (add_le_add hE hdiv) hDE) hD2E
    _ = _ := by field_simp [hlog.ne']

/-- The actual infinite two-direction low-frequency series with the
manuscript's logarithm.  The mass `2/T`, the source series, the resolvent
identity and both translated differences are unchanged. -/
theorem exists_actual_summed_lowFrequency_manuscript_bounds
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a : ℕ) :
    ∃ N₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ N ≥ N₀, ∀ i : Fin 2,
      ∀ T : ℝ, 1 ≤ T →
      (((a + 3 : ℕ) / Real.log 2 + 2 : ℝ) ^ a ≤ (1 + Real.log T)^2) →
      let f := fun k : ℕ => nativeForcing D i
        (regularizedNativeBandLp D hfinite a (N+k) 8)
      let v := ∑' k, f k
      let w := (2 : ℂ) • walkResolvent D 8 (2 / T) v
      Summable f ∧
        ((T⁻¹ : ℝ) : ℂ) • w + (1 / 2 : ℂ) • phaseDirichlet D 8 w = v ∧
        ‖w‖ ≤ K * Real.sqrt T * manuscriptEll N T ∧
        ∀ k : Fin 2, ‖translateLp D 8 (step k) w-w‖ ≤ K * manuscriptEll N T := by
  obtain ⟨N₀, K, hK, h⟩ := exists_actual_summed_lowFrequency_bounds
    D S E hcross hfinite a
  refine ⟨N₀, K * manuscriptLogConstant a,
    mul_pos hK (manuscriptLogConstant_pos a), ?_⟩
  intro N hN i T hT hlarge
  dsimp only
  obtain ⟨hs, he, hw, hg⟩ := h N hN i T hT hlarge
  dsimp only at hs he hw hg
  refine ⟨hs, he, ?_, ?_⟩
  · calc
      _ ≤ K * Real.sqrt T * summedLowFrequencyLog a N T := by
        simpa only [summedLowFrequencyLog] using hw
      _ ≤ K * Real.sqrt T * (manuscriptLogConstant a * manuscriptEll N T) :=
        mul_le_mul_of_nonneg_left (summedLowFrequencyLog_le_manuscriptEll a N hT)
          (by positivity)
      _ = (K * manuscriptLogConstant a) * Real.sqrt T * manuscriptEll N T := by ring
  · intro k
    calc
      _ ≤ K * summedLowFrequencyLog a N T := by
        simpa only [summedLowFrequencyLog] using hg k
      _ ≤ K * (manuscriptLogConstant a * manuscriptEll N T) :=
        mul_le_mul_of_nonneg_left (summedLowFrequencyLog_le_manuscriptEll a N hT) hK.le
      _ = (K * manuscriptLogConstant a) * manuscriptEll N T := by ring



/-- The scalar `qtnorm` comparison on the large-scale range.  The second
scale hypothesis is the formal content of `N ≍ s²`; both scale inputs are
kept explicit. -/
theorem manuscriptEll_le_qtnormLog (N : ℕ) {T s C : ℝ}
    (hT : 1 ≤ T) (hs : 1 ≤ s) (hC : 0 ≤ C)
    (hscale : |Real.log (Real.sqrt T / (2 : ℝ) ^ N)| ≤ C * Real.log (2 + s))
    (hN : (N : ℝ) ≤ C * s ^ 2) :
    manuscriptEll N T ≤ (7 + 9 * C) * Real.log (2 + s) := by
  let L := Real.log (2 + s)
  let A := 4 + 8 * C
  have hthree : (1 : ℝ) ≤ Real.log 3 := by
    have h := Real.le_log_one_add_of_nonneg (x := (2 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  have hL : 1 ≤ L := by
    apply hthree.trans
    exact Real.log_le_log (by norm_num) (by linarith)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hLself := Real.log_le_self (show 0 ≤ 2 + s by linarith)
  have hL3 : L ≤ 3 * s := by dsimp [L] at hLself ⊢; linarith
  have hCL0 : 0 ≤ C * L := mul_nonneg hC hL0
  have hx0 : Real.log (Real.sqrt T / (2 : ℝ) ^ N) ≤ C * L :=
    (le_abs_self _).trans hscale
  have hx : max 0 (Real.log (Real.sqrt T / (2 : ℝ) ^ N)) ≤ C * L :=
    max_le hCL0 hx0
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hid : Real.log T = 2 * (Real.log (Real.sqrt T / (2 : ℝ) ^ N) +
      (N : ℝ) * Real.log 2) := by
    rw [Real.log_div (Real.sqrt_pos.2 hT0).ne' (by positivity : (2 : ℝ) ^ N ≠ 0),
      Real.log_pow, Real.log_sqrt hT0.le]
    ring
  have hlogtwo : Real.log 2 ≤ (1 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hNlog : (N : ℝ) * Real.log 2 ≤ C * s ^ 2 := by
    calc
      (N : ℝ) * Real.log 2 ≤ (N : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlogtwo (Nat.cast_nonneg N)
      _ = (N : ℝ) := mul_one _
      _ ≤ C * s ^ 2 := hN
  have ht : Real.log T ≤ 2 * C * L + 2 * C * s ^ 2 := by
    rw [hid]
    nlinarith only [hx0, hNlog]
  have hlogthree : Real.log (3 + T) ≤ Real.log 4 + Real.log T := by
    have h := Real.log_le_log (show 0 < 3 + T by linarith)
      (show 3 + T ≤ 4 * T by linarith)
    rwa [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hT0.ne'] at h
  have hlogfour : Real.log 4 ≤ (4 : ℝ) := by
    have h := Real.log_le_self (show (0 : ℝ) ≤ 4 by norm_num)
    exact h
  have hB0 : Real.log (3 + T) ≤ 4 + 2 * C * L + 2 * C * s ^ 2 := by
    linarith only [hlogthree, ht, hlogfour]
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hCL : C * L ≤ C * (3 * s) := mul_le_mul_of_nonneg_left hL3 hC
  have hCs : C * s ≤ C * s ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ hC
    nlinarith
  have hB : Real.log (3 + T) ≤ A * s ^ 2 := by
    dsimp [A]
    nlinarith only [hB0, hCL, hCs, hs2]
  have hA : 0 < A := by dsimp [A]; positivity
  have hlogB := Real.log_le_log (zero_lt_one.trans_le (one_le_log_three_add hT)) hB
  rw [Real.log_mul hA.ne' (by positivity : s ^ 2 ≠ 0), Real.log_pow] at hlogB
  have hlogA : Real.log A ≤ A * L := by
    calc
      Real.log A ≤ A := Real.log_le_self hA.le
      _ = A * 1 := by ring
      _ ≤ A * L := mul_le_mul_of_nonneg_left hL hA.le
  have hlogs : Real.log s ≤ L := by
    apply Real.log_le_log (by linarith)
    linarith
  have hlogB' : Real.log (Real.log (3 + T)) ≤ (A + 2) * L := by
    calc
      Real.log (Real.log (3 + T)) ≤ Real.log A + 2 * Real.log s := by
        simpa only [Nat.cast_ofNat] using hlogB
      _ ≤ A * L + 2 * L :=
        add_le_add hlogA (mul_le_mul_of_nonneg_left hlogs (by norm_num))
      _ = (A + 2) * L := by ring
  change 1 + max 0 (Real.log (Real.sqrt T / (2 : ℝ) ^ N)) +
    Real.log (Real.log (3 + T)) ≤ (7 + 9 * C) * L
  calc
    _ ≤ L + C * L + (A + 2) * L := add_le_add (add_le_add hL hx) hlogB'
    _ = (7 + 9 * C) * L := by dsimp [A]; ring
end

end SquareIce.Analysis.O2QLowEight
