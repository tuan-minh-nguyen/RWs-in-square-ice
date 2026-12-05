import SquareIce.Probability.RaySpinkaCor43SourceGeometry
import SquareIce.Probability.RaySpinkaWalkHittingClient

set_option warningAsError true

/-!
# Exact single-path return rates for the annular attempt

The parity-corrected fair sign walk has an explicit alternating return path.
Its singleton mass gives an exponential lower bound for the genuine
first-inside exact-zero event. We then transport the existing global
essential-history estimate to the uniform exponential constants used by the
annular two-search. The loop-count and stopped-history inputs are unchanged.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.AnnularControlledReturn

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.Cor43GenuineProbability
open SquareIce.RaySpinka.Cor43SourceGeometry
open LoopGeometry

noncomputable section

/-- The alternating fair-sign vector `+1, -1, +1, -1, ...`. -/
def alternatingPath (n : ℕ) : Fin n → Bool :=
  fun i => decide (i.1 % 2 = 0)

private lemma alternatingStep_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, walkStep (decide (i % 2 = 0))) =
      if n % 2 = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hn : n % 2 = 0
      · have hnext : (n + 1) % 2 ≠ 0 := by omega
        simp [hn, hnext, walkStep]
      · have hn' : n % 2 = 1 := by omega
        have hnext : (n + 1) % 2 = 0 := by omega
        simp [hn', hnext, walkStep]

/-- The alternating vector has endpoint zero at even times and one at odd
 times. -/
theorem walkEndpoint_alternatingPath (n : ℕ) :
    walkEndpoint (alternatingPath n) = if n % 2 = 0 then 0 else 1 := by
  change (∑ i : Fin n, walkStep (decide (i.1 % 2 = 0))) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => walkStep (decide (i % 2 = 0))) n]
  exact alternatingStep_sum n


/-- In particular, every even-length alternating path is closed. -/
theorem walkEndpoint_alternatingPath_two_mul (k : ℕ) :
    walkEndpoint (alternatingPath (2 * k)) = 0 := by
  rw [walkEndpoint_alternatingPath]
  simp

/-- The corrected return time supplies a closed alternating trajectory for
 the actual first-inside exact-zero event. -/
theorem alternatingPath_mem_firstInsideZeroHeightEvent (j : ℕ) :
    alternatingPath (zeroHeightWalkLength j) ∈ FirstInsideZeroHeightEvent j := by
  apply walkReturn_subset_firstInsideZeroHeightEvent j
  change walkEndpoint (alternatingPath (zeroHeightWalkLength j)) = 0
  rw [walkEndpoint_alternatingPath, if_pos]
  exact Nat.even_iff.mp (even_zeroHeightWalkLength j)

/-- Exact mass of the explicit alternating finite sign cylinder. -/
theorem uniformWalkLaw_alternatingPath_singleton (n : ℕ) :
    (uniformWalkLaw n).toOuterMeasure {alternatingPath n} =
      1 / (2 ^ n : ℕ) := by
  rw [PMF.toOuterMeasure_apply_singleton]
  simp [uniformWalkLaw, Fintype.card_fin, Fintype.card_bool, one_div]

/-- Real-valued form of the alternating path mass. -/
theorem uniformWalkLaw_alternatingPath_singleton_toReal (n : ℕ) :
    ((uniformWalkLaw n).toOuterMeasure {alternatingPath n}).toReal =
      (1 / 2 : ℝ) ^ n := by
  rw [uniformWalkLaw_alternatingPath_singleton, ENNReal.toReal_div]
  simp

private lemma uniformWalkLaw_firstInside_ne_top (j : ℕ) :
    (uniformWalkLaw (zeroHeightWalkLength j)).toOuterMeasure
      (FirstInsideZeroHeightEvent j) ≠ ∞ := by
  rw [PMF.toOuterMeasure_apply]
  exact PMF.tsum_coe_indicator_ne_top _ _

/-- The exact one-path bound on the genuine first-inside event, not merely on
 an unspecified return flag. -/
theorem firstInsideZeroHeightProbability_ge_alternatingPath (j : ℕ) :
    (1 / 2 : ℝ) ^ zeroHeightWalkLength j ≤
      firstInsideZeroHeightProbability j := by
  have hmem := alternatingPath_mem_firstInsideZeroHeightEvent j
  have hmono := (uniformWalkLaw (zeroHeightWalkLength j)).toOuterMeasure.mono
    (Set.singleton_subset_iff.mpr hmem)
  calc
    (1 / 2 : ℝ) ^ zeroHeightWalkLength j =
        ((uniformWalkLaw (zeroHeightWalkLength j)).toOuterMeasure
          {alternatingPath (zeroHeightWalkLength j)}).toReal :=
      (uniformWalkLaw_alternatingPath_singleton_toReal _).symm
    _ ≤ ((uniformWalkLaw (zeroHeightWalkLength j)).toOuterMeasure
        (FirstInsideZeroHeightEvent j)).toReal :=
      ENNReal.toReal_mono (uniformWalkLaw_firstInside_ne_top j) hmono
    _ = firstInsideZeroHeightProbability j := rfl

/-- With at most `B` outside essential loops, the corrected return has the
 exact uniform single-path rate `2^-(B+2)`. -/
theorem firstInsideZeroHeightProbability_ge_two_pow_neg {j B : ℕ}
    (hj : j ≤ B) :
    (1 / 2 : ℝ) ^ (B + 2) ≤ firstInsideZeroHeightProbability j := by
  have hlen : zeroHeightWalkLength j ≤ B + 2 := by
    have htwo := zeroHeightWalkLength_le_add_two j
    omega
  have hpowNat : 2 ^ zeroHeightWalkLength j ≤ 2 ^ (B + 2) :=
    Nat.pow_le_pow_right (by omega) hlen
  have hpow : (2 : ℝ) ^ zeroHeightWalkLength j ≤ 2 ^ (B + 2) := by
    exact_mod_cast hpowNat
  have hfrac : (1 / 2 : ℝ) ^ (B + 2) ≤
      (1 / 2 : ℝ) ^ zeroHeightWalkLength j := by
    simp only [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) hpow
  exact hfrac.trans (firstInsideZeroHeightProbability_ge_alternatingPath j)

/-- The same rate written with a negative integer exponent. -/
theorem firstInsideZeroHeightProbability_ge_zpow_neg {j B : ℕ}
    (hj : j ≤ B) :
    (2 : ℝ) ^ (-((B + 2 : ℕ) : ℤ)) ≤ firstInsideZeroHeightProbability j := by
  rw [zpow_neg, zpow_natCast]
  simpa [div_pow, one_div] using firstInsideZeroHeightProbability_ge_two_pow_neg hj

private lemma add_two_le_two_pow_succ (b : ℕ) :
    b + 2 ≤ 2 ^ (b + 1) := by
  induction b with
  | zero => decide
  | succ b ih =>
      have hp : 0 < 2 ^ (b + 1) := Nat.pow_pos (by omega)
      rw [pow_succ]
      omega

private lemma half_pow_le_inv_two_mul (b : ℕ) :
    (1 / 2 : ℝ) ^ (b + 2) ≤ 1 / (2 * ((b : ℝ) + 2)) := by
  have hnat := add_two_le_two_pow_succ b
  have hreal : ((b : ℝ) + 2) ≤ (2 : ℝ) ^ (b + 1) := by
    exact_mod_cast hnat
  simp only [div_pow, one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_succ]
  nlinarith

private lemma inv_two_mul_le_inv_two_sqrt (b : ℕ) :
    1 / (2 * ((b : ℝ) + 2)) ≤
      1 / (2 * Real.sqrt ((b : ℝ) + 2)) := by
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply (Real.sqrt_le_left (by positivity)).2
  have hxNat : 1 ≤ b + 2 := by omega
  have hx : (1 : ℝ) ≤ ((b : ℝ) + 2) := by exact_mod_cast hxNat
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ ((b : ℝ) + 2) by positivity)
    (show (0 : ℝ) ≤ ((b : ℝ) + 2) - 1 by linarith)]

/-- An elementary comparison used only to transport the already proved global
 essential-history estimate to the explicit exponential constant. -/
theorem half_pow_le_inv_two_sqrt (b : ℕ) :
    (1 / 2 : ℝ) ^ (b + 2) ≤
      1 / (2 * Real.sqrt ((b : ℝ) + 2)) :=
  (half_pow_le_inv_two_mul b).trans (inv_two_mul_le_inv_two_sqrt b)

/-- After the source's global count-event factor one half, the uniform return
 constant is `2^-(B+3)`. -/
theorem half_pow_succ_le_inv_four_sqrt (b : ℕ) :
    (1 / 2 : ℝ) ^ (b + 3) ≤
      1 / (4 * Real.sqrt ((b : ℝ) + 2)) := by
  calc
    (1 / 2 : ℝ) ^ (b + 3) =
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (b + 2) := by
      rw [show b + 3 = (b + 2) + 1 by omega, pow_succ]
      ring
    _ ≤ (1 / 2 : ℝ) *
        (1 / (2 * Real.sqrt ((b : ℝ) + 2))) :=
      mul_le_mul_of_nonneg_left (half_pow_le_inv_two_sqrt b) (by norm_num)
    _ = 1 / (4 * Real.sqrt ((b : ℝ) + 2)) := by ring

/-- Exact exponential form of the global bounded-good return theorem on the
 genuine surviving essential-history law. No fixed-index loop-count bound or
 additional source-law premise is introduced. -/
theorem probability_boundedGood_exactZeroFirstInside_pow_lower
    {v : ℤ × ℤ} (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (n b : ℕ)
    (hdepth : ∀ j ≤ b, zeroHeightWalkLength j ≤ n)
    (hgeom : StoppedHistoryGeometry γ a ha 0 h0 n)
    [Fintype (SurvivingExtension γ a 0 h0 n)]
    [Nonempty (SurvivingExtension γ a 0 h0 n)]
    (hgood : 1 / 2 ≤ Coupling.probability (survivingUniformLaw γ a 0 h0 n)
      {h | BoundedGoodCor43History B b (stageHistory B γ a 0 h0 n h.1)}) :
    (1 / 2 : ℝ) ^ (b + 3) ≤
      Coupling.probability (survivingUniformLaw γ a 0 h0 n)
        {h | BoundedGoodCor43History B b (stageHistory B γ a 0 h0 n h.1) ∧
          HasExactZeroFirstInside B γ a h0 n h} := by
  exact (half_pow_succ_le_inv_four_sqrt b).trans
    (probability_boundedGood_exactZeroFirstInside_uniform_lower
      B γ a ha h0 n b hdepth hgeom hgood)

/-- Source-domain specialization at the single common surviving-fibre depth
 `returnDepth`. This is the `2^-(B₀+3)` return client used after the global
 count event, not a proof of that count event itself. -/
theorem probability_sourceDomain_returnDepth_exactZeroFirstInside_pow_lower
    {v : ℤ × ℤ} {K a s : ℕ} (G : DomainData v K a s) (C : ℕ)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (ha : a0.1 ∈ G.current.circuit)
    (h0 : (0 : ℤ) % 2 = 0)
    (hgeom : StoppedHistoryGeometry G.current a0 ha 0 h0 (returnDepth G C))
    [Fintype (SurvivingExtension G.current a0 0 h0 (returnDepth G C))]
    [Nonempty (SurvivingExtension G.current a0 0 h0 (returnDepth G C))]
    (hgood : 1 / 2 ≤ Coupling.probability
      (survivingUniformLaw G.current a0 0 h0 (returnDepth G C))
      {h | BoundedGoodCor43History (testBox G) (loopCountBound G C)
        (stageHistory (testBox G) G.current a0 0 h0 (returnDepth G C) h.1)}) :
    (1 / 2 : ℝ) ^ (loopCountBound G C + 3) ≤
      Coupling.probability (survivingUniformLaw G.current a0 0 h0 (returnDepth G C))
        {h | BoundedGoodCor43History (testBox G) (loopCountBound G C)
            (stageHistory (testBox G) G.current a0 0 h0 (returnDepth G C) h.1) ∧
          HasExactZeroFirstInside (testBox G) G.current a0 h0 (returnDepth G C) h} := by
  exact probability_boundedGood_exactZeroFirstInside_pow_lower
    (testBox G) G.current a0 ha h0 (returnDepth G C) (loopCountBound G C)
    (returnDepth_spec G C) hgeom hgood

end
end SquareIce.RaySpinka.AnnularControlledReturn
