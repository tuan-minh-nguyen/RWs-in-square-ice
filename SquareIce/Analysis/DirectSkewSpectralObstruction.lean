import SquareIce.Analysis.PhysicalDyadicSourceBand

/-!
# A fixed spectral obstruction to a reversible-window-only skew estimate

This is deliberately an abstract scalar spectral countermodel, not a square-ice
model.  Its purpose is to identify an open ingredient in the physical programme:
a two-sided logarithmic reversible energy window alone does not imply the
three-halves estimate for the source resolvent energy.

At level `n`, put `vₙ = 2⁻ⁿ` and `λ_N = 2⁻ᴺ`.  The primitive spectral weight is
`vₙ`; the reversible-minimizer weight is `vₙ/(λ_N+vₙ)²`; and the direct source
weight carries the additional nonnegative multiplier `vₙ`.  `a_N` and `s_N` are
respectively the primitive and source resolvent sums.  The theorem below proves
that `a_N` is comparable to `N`, while `s_N` grows at least like `2^N`.  In
particular `s_N ≤ C*a_N^(3/2)` cannot be deduced from the logarithmic window for
`a_N` alone, even with the exact source/mass weights retained.
-/

open scoped BigOperators Topology
open Filter

namespace SquareIce.Analysis.DirectSkewSpectralObstruction

noncomputable section

/-- The fixed nonnegative primitive spectral weight and eigenvalue scale. -/
def criticalWeight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

/-- The dyadic mass at which the shell `n = N` is critical. -/
def criticalMass (N : ℕ) : ℝ := criticalWeight N

/-- The nonnegative source multiplier; it is kept separate from the resolvent. -/
def criticalSourceMultiplier (n : ℕ) : ℝ := criticalWeight n

/-- Spectral weight of the literal reversible minimizer in the abstract model. -/
def criticalMinimizerWeight (N n : ℕ) : ℝ :=
  criticalWeight n / (criticalMass N + criticalWeight n) ^ 2

/-- Direct source spectral weight, retaining the nonnegative source multiplier. -/
def criticalSourceWeight (N n : ℕ) : ℝ :=
  criticalSourceMultiplier n * criticalMinimizerWeight N n

/-- One summand of the primitive reversible energy. -/
def criticalDualTerm (N n : ℕ) : ℝ :=
  criticalWeight n / (criticalMass N + criticalWeight n)

/-- One summand of the direct source resolvent energy. -/
def criticalSkewTerm (N n : ℕ) : ℝ :=
  criticalSourceWeight N n / (criticalMass N + criticalWeight n)

lemma criticalDualTerm_eq_singleton_resolventSum (N n : ℕ) :
    criticalDualTerm N n = SpectralWindow.resolventSum {n} (criticalMass N)
      criticalWeight criticalWeight := by
  simp [SpectralWindow.resolventSum, criticalDualTerm]

lemma criticalSkewTerm_eq_singleton_resolventSum (N n : ℕ) :
    criticalSkewTerm N n = SpectralWindow.resolventSum {n} (criticalMass N)
      criticalWeight (criticalSourceWeight N) := by
  simp [SpectralWindow.resolventSum, criticalSkewTerm]

/-- Primitive resolvent energy of the fixed abstract spectrum. -/
noncomputable def criticalDualEnergy (N : ℕ) : ℝ :=
  ∑' n : ℕ, criticalDualTerm N n

/-- Direct source resolvent energy of the same fixed abstract spectrum. -/
noncomputable def criticalSkewEnergy (N : ℕ) : ℝ :=
  ∑' n : ℕ, criticalSkewTerm N n

lemma criticalWeight_pos (n : ℕ) : 0 < criticalWeight n := by
  unfold criticalWeight
  positivity

lemma criticalWeight_nonneg (n : ℕ) : 0 ≤ criticalWeight n :=
  (criticalWeight_pos n).le

lemma criticalMass_pos (N : ℕ) : 0 < criticalMass N := criticalWeight_pos N

lemma criticalWeight_eq_inv_two_pow (n : ℕ) :
    criticalWeight n = ((2 : ℝ) ^ n)⁻¹ := by
  rw [criticalWeight, ← inv_pow]
  norm_num

lemma criticalWeight_mul_two_pow (n : ℕ) :
    criticalWeight n * (2 : ℝ) ^ n = 1 := by
  rw [criticalWeight_eq_inv_two_pow, inv_mul_cancel₀]
  positivity

lemma criticalWeight_div_criticalMass (N n : ℕ) :
    criticalWeight n / criticalMass N = (2 : ℝ) ^ N * criticalWeight n := by
  rw [criticalMass, criticalWeight_eq_inv_two_pow N]
  field_simp [ne_of_gt (criticalWeight_pos N)]

lemma criticalSkewTerm_eq_cube (N n : ℕ) :
    criticalSkewTerm N n =
      criticalWeight n ^ 2 / (criticalMass N + criticalWeight n) ^ 3 := by
  have hden : criticalMass N + criticalWeight n ≠ 0 :=
    ne_of_gt (add_pos (criticalMass_pos N) (criticalWeight_pos n))
  unfold criticalSkewTerm criticalSourceWeight criticalMinimizerWeight
    criticalSourceMultiplier
  field_simp [hden]

lemma criticalDualTerm_nonneg (N n : ℕ) : 0 ≤ criticalDualTerm N n := by
  exact div_nonneg (criticalWeight_nonneg n)
    (add_nonneg (criticalMass_pos N).le (criticalWeight_nonneg n))

lemma criticalSkewTerm_nonneg (N n : ℕ) : 0 ≤ criticalSkewTerm N n := by
  rw [criticalSkewTerm_eq_cube]
  exact div_nonneg (sq_nonneg _)
    (pow_nonneg (add_nonneg (criticalMass_pos N).le (criticalWeight_nonneg n)) 3)

lemma criticalDualTerm_le_geometric (N n : ℕ) :
    criticalDualTerm N n ≤ (2 : ℝ) ^ N * criticalWeight n := by
  have hden : criticalMass N < criticalMass N + criticalWeight n := by
    linarith [criticalWeight_pos n]
  calc
    criticalDualTerm N n ≤ criticalWeight n / criticalMass N := by
      unfold criticalDualTerm
      exact div_le_div_of_nonneg_left (criticalWeight_nonneg n)
        (criticalMass_pos N) hden.le
    _ = (2 : ℝ) ^ N * criticalWeight n := criticalWeight_div_criticalMass N n

lemma summable_criticalDualTerm (N : ℕ) : Summable (criticalDualTerm N) := by
  let g : ℕ → ℝ := fun n => (2 : ℝ) ^ N * criticalWeight n
  have hg : Summable g := by
    apply Summable.mul_left
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact Summable.of_nonneg_of_le (criticalDualTerm_nonneg N)
    (criticalDualTerm_le_geometric N) hg

lemma criticalSkewTerm_le_geometric_sq (N n : ℕ) :
    criticalSkewTerm N n ≤ (criticalMass N)⁻¹ ^ 3 * ((1 / 4 : ℝ) ^ n) := by
  rw [criticalSkewTerm_eq_cube]
  have hden : criticalMass N ^ 3 ≤ (criticalMass N + criticalWeight n) ^ 3 :=
    pow_le_pow_left₀ (criticalMass_pos N).le
      (le_add_of_nonneg_right (criticalWeight_nonneg n)) 3
  have hpos : 0 < criticalMass N ^ 3 := pow_pos (criticalMass_pos N) 3
  have hupper : criticalWeight n ^ 2 / (criticalMass N + criticalWeight n) ^ 3 ≤
      criticalWeight n ^ 2 / criticalMass N ^ 3 := by
    exact div_le_div_of_nonneg_left (sq_nonneg _) hpos hden
  calc
    criticalWeight n ^ 2 / (criticalMass N + criticalWeight n) ^ 3 ≤
        criticalWeight n ^ 2 / criticalMass N ^ 3 := hupper
    _ = (criticalMass N)⁻¹ ^ 3 * ((1 / 4 : ℝ) ^ n) := by
      have hw : criticalWeight n ^ 2 = (1 / 4 : ℝ) ^ n := by
        calc
          criticalWeight n ^ 2 = (1 / 2 : ℝ) ^ (n * 2) := by
            rw [criticalWeight, pow_mul]
          _ = (1 / 2 : ℝ) ^ (2 * n) := by rw [Nat.mul_comm]
          _ = ((1 / 2 : ℝ) ^ 2) ^ n := by rw [pow_mul]
          _ = (1 / 4 : ℝ) ^ n := by norm_num
      rw [div_eq_mul_inv, inv_pow, hw]
      ring

lemma summable_criticalSkewTerm (N : ℕ) : Summable (criticalSkewTerm N) := by
  let g : ℕ → ℝ := fun n => (criticalMass N)⁻¹ ^ 3 * ((1 / 4 : ℝ) ^ n)
  have hg : Summable g := by
    apply Summable.mul_left
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact Summable.of_nonneg_of_le (criticalSkewTerm_nonneg N)
    (criticalSkewTerm_le_geometric_sq N) hg

lemma criticalDualTerm_le_one (N n : ℕ) : criticalDualTerm N n ≤ 1 := by
  unfold criticalDualTerm
  exact (div_le_one (add_pos (criticalMass_pos N) (criticalWeight_pos n))).2
    (le_add_of_nonneg_left (criticalMass_pos N).le)

lemma criticalDualTerm_tail_le (N k : ℕ) :
    criticalDualTerm N (N + 1 + k) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  calc
    criticalDualTerm N (N + 1 + k) ≤
        (2 : ℝ) ^ N * criticalWeight (N + 1 + k) :=
      criticalDualTerm_le_geometric N (N + 1 + k)
    _ = (1 / 2 : ℝ) ^ (k + 1) := by
      change (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (N + 1 + k) = (1 / 2 : ℝ) ^ (k + 1)
      rw [show N + 1 + k = N + (1 + k) by omega, pow_add]
      calc
        (2 : ℝ) ^ N * ((1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (1 + k)) =
            ((2 : ℝ) ^ N * criticalWeight N) * (1 / 2 : ℝ) ^ (1 + k) := by
          rw [criticalWeight]
          ring
        _ = (1 / 2 : ℝ) ^ (1 + k) := by
          rw [mul_comm ((2 : ℝ) ^ N), criticalWeight_mul_two_pow, one_mul]
        _ = (1 / 2 : ℝ) ^ (k + 1) := by rw [Nat.add_comm]

lemma summable_shifted_geometric_half :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
  simpa [pow_succ, mul_comm] using
    (Summable.mul_left (1 / 2 : ℝ)
      (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) < 1 by norm_num)))

lemma tsum_shifted_geometric_half :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
  calc
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) =
        ∑' k : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      apply tsum_congr
      intro k
      rw [pow_succ]
      ring
    _ = (1 / 2 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
    _ = 1 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num

lemma criticalDualEnergy_le (N : ℕ) : criticalDualEnergy N ≤ (N : ℝ) + 2 := by
  let hs := summable_criticalDualTerm N
  have hhead : (∑ n ∈ Finset.range (N + 1), criticalDualTerm N n) ≤ (N : ℝ) + 1 := by
    calc
      (∑ n ∈ Finset.range (N + 1), criticalDualTerm N n) ≤
          ∑ _n ∈ Finset.range (N + 1), (1 : ℝ) := by
        exact Finset.sum_le_sum (fun n _hn => criticalDualTerm_le_one N n)
      _ = (N : ℝ) + 1 := by simp
  have htailSummable : Summable (fun k => criticalDualTerm N (k + (N + 1))) :=
    (summable_nat_add_iff (N + 1)).2 hs
  have htail : (∑' k : ℕ, criticalDualTerm N (k + (N + 1))) ≤ 1 := by
    have hmajor : (∑' k : ℕ, criticalDualTerm N (k + (N + 1))) ≤
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) := by
      apply htailSummable.tsum_le_tsum _ summable_shifted_geometric_half
      intro k
      simpa only [Nat.add_comm k] using criticalDualTerm_tail_le N k
    exact hmajor.trans_eq tsum_shifted_geometric_half
  unfold criticalDualEnergy
  rw [← hs.sum_add_tsum_nat_add (N + 1)]
  nlinarith

lemma criticalDualTerm_ge_half {N n : ℕ} (hn : n ≤ N) :
    (1 / 2 : ℝ) ≤ criticalDualTerm N n := by
  have hweight : criticalWeight N ≤ criticalWeight n := by
    unfold criticalWeight
    exact pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) ≤ 1 by norm_num) hn
  have hden : 0 < criticalMass N + criticalWeight n :=
    add_pos (criticalMass_pos N) (criticalWeight_pos n)
  unfold criticalDualTerm
  apply (le_div_iff₀ hden).2
  dsimp only [criticalMass]
  nlinarith [criticalWeight_pos n]

lemma criticalDualEnergy_ge (N : ℕ) : ((N : ℝ) + 1) / 2 ≤ criticalDualEnergy N := by
  have hfinite : ((N : ℝ) + 1) / 2 ≤
      ∑ n ∈ Finset.range (N + 1), criticalDualTerm N n := by
    calc
      ((N : ℝ) + 1) / 2 = ∑ _n ∈ Finset.range (N + 1), (1 / 2 : ℝ) := by
        simp
        ring
      _ ≤ _ := Finset.sum_le_sum (fun n hn =>
        criticalDualTerm_ge_half (Nat.le_of_lt_succ (Finset.mem_range.1 hn)))
  exact hfinite.trans (by
    unfold criticalDualEnergy
    exact (summable_criticalDualTerm N).sum_le_tsum (Finset.range (N + 1))
      (fun n _hn => criticalDualTerm_nonneg N n))

lemma criticalSkewTerm_self (N : ℕ) : criticalSkewTerm N N = (2 : ℝ) ^ N / 8 := by
  rw [criticalSkewTerm_eq_cube, criticalMass]
  rw [criticalWeight_eq_inv_two_pow]
  field_simp [show (2 : ℝ) ^ N ≠ 0 by positivity]
  ring

lemma criticalSkewEnergy_ge (N : ℕ) : (2 : ℝ) ^ N / 8 ≤ criticalSkewEnergy N := by
  have hsingle : criticalSkewTerm N N ≤
      ∑ n ∈ Finset.range (N + 1), criticalSkewTerm N n := by
    exact Finset.single_le_sum (fun n _hn => criticalSkewTerm_nonneg N n)
      (Finset.mem_range.2 (Nat.lt_succ_self N))
  calc
    (2 : ℝ) ^ N / 8 = criticalSkewTerm N N := (criticalSkewTerm_self N).symm
    _ ≤ (∑ n ∈ Finset.range (N + 1), criticalSkewTerm N n) := hsingle
    _ ≤ criticalSkewEnergy N := by
      unfold criticalSkewEnergy
      exact (summable_criticalSkewTerm N).sum_le_tsum (Finset.range (N + 1))
        (fun n _hn => criticalSkewTerm_nonneg N n)

lemma criticalDualEnergy_nonneg (N : ℕ) : 0 ≤ criticalDualEnergy N := by
  unfold criticalDualEnergy
  exact tsum_nonneg (criticalDualTerm_nonneg N)

lemma criticalSkewEnergy_pos (N : ℕ) : 0 < criticalSkewEnergy N := by
  have hp : 0 < (2 : ℝ) ^ N / 8 := by positivity
  exact hp.trans_le (criticalSkewEnergy_ge N)

lemma log_criticalMass_inv (N : ℕ) :
    Real.log (criticalMass N)⁻¹ = (N : ℝ) * Real.log 2 := by
  rw [criticalMass, criticalWeight_eq_inv_two_pow, inv_inv, Real.log_pow]

lemma three_mul_le_two_pow_of_five_le {N : ℕ} (hN : 5 ≤ N) :
    3 * N ≤ 2 ^ N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
      have hp : (2 : ℕ) ^ 5 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
      norm_num at hp
      rw [pow_succ]
      omega

lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  apply (Real.sqrt_le_left (zero_le_one.trans hx)).2
  nlinarith

lemma criticalDualEnergy_log_window (N : ℕ) :
    (2 * Real.log 2)⁻¹ * Real.log (criticalMass N)⁻¹ ≤ criticalDualEnergy N ∧
      criticalDualEnergy N ≤
        (Real.log 2)⁻¹ * Real.log (criticalMass N)⁻¹ + 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlower : (2 * Real.log 2)⁻¹ * Real.log (criticalMass N)⁻¹ = (N : ℝ) / 2 := by
    rw [log_criticalMass_inv]
    field_simp [ne_of_gt hlog]
  have hupper : (Real.log 2)⁻¹ * Real.log (criticalMass N)⁻¹ + 2 = (N : ℝ) + 2 := by
    rw [log_criticalMass_inv]
    field_simp [ne_of_gt hlog]
  constructor
  · rw [hlower]
    exact (criticalDualEnergy_ge N).trans' (by nlinarith)
  · rw [hupper]
    exact criticalDualEnergy_le N

/-- No constant repairs the direct three-halves estimate from the reversible
logarithmic window alone.  The same fixed spectrum and source multiplier are
used throughout; this is an obstruction to an implication between generic
spectral estimates, not a counterexample on the intended square-ice law. -/
theorem exists_criticalSkewEnergy_gt_threeHalves (C : ℝ) :
    ∃ N : ℕ, C * criticalDualEnergy N * Real.sqrt (criticalDualEnergy N) <
      criticalSkewEnergy N := by
  by_cases hC : C ≤ 0
  · refine ⟨0, ?_⟩
    have hleft : C * criticalDualEnergy 0 * Real.sqrt (criticalDualEnergy 0) ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hC (criticalDualEnergy_nonneg 0))
        (Real.sqrt_nonneg _)
    exact hleft.trans_lt (criticalSkewEnergy_pos 0)
  · have hC0 : 0 ≤ C := le_of_not_ge hC
    obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (128 * C) (show (1 : ℝ) < 2 by norm_num)
    let N : ℕ := n₀ + 5
    let M : ℕ := 2 ^ N
    have hCN : 128 * C < (2 : ℝ) ^ N := by
      exact hn₀.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n₀ 5))
    have hN5 : 5 ≤ N := Nat.le_add_left 5 n₀
    have hM : (M : ℝ) = (2 : ℝ) ^ N := by simp [M]
    have hM2 : ((M ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ (2 * N) := by
      simp [M, pow_mul]
      simp only [← pow_mul, Nat.mul_comm N 2]
    have hM1 : (1 : ℝ) ≤ M := by
      exact_mod_cast (Nat.one_le_two_pow : 1 ≤ M)
    have ha : criticalDualEnergy M ≤ 4 * (M : ℝ) := by
      exact (criticalDualEnergy_le M).trans (by nlinarith)
    have hsqrt : Real.sqrt (criticalDualEnergy M) ≤ 4 * (M : ℝ) := by
      apply (Real.sqrt_le_sqrt ha).trans
      exact sqrt_le_self_of_one_le (by nlinarith)
    have hlhs : C * criticalDualEnergy M * Real.sqrt (criticalDualEnergy M) ≤
        16 * C * (M : ℝ) ^ 2 := by
      calc
        C * criticalDualEnergy M * Real.sqrt (criticalDualEnergy M) ≤
            C * criticalDualEnergy M * (4 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt
            (mul_nonneg hC0 (criticalDualEnergy_nonneg M))
        _ ≤ C * (4 * (M : ℝ)) * (4 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hC0) (by positivity)
        _ = 16 * C * (M : ℝ) ^ 2 := by ring
    have hstrict : 16 * C * (M : ℝ) ^ 2 < (2 : ℝ) ^ (3 * N) / 8 := by
      have hmul := mul_lt_mul_of_pos_right hCN
        (show 0 < (2 : ℝ) ^ (2 * N) / 8 by positivity)
      calc
        16 * C * (M : ℝ) ^ 2 = 128 * C * (2 : ℝ) ^ (2 * N) / 8 := by
          rw [← hM2]
          push_cast
          ring
        _ < (2 : ℝ) ^ N * (2 : ℝ) ^ (2 * N) / 8 := by
          simpa only [mul_div_assoc] using hmul
        _ = (2 : ℝ) ^ (3 * N) / 8 := by
          rw [← pow_add, show N + 2 * N = 3 * N by omega]
    have hexp : (2 : ℝ) ^ (3 * N) ≤ (2 : ℝ) ^ (2 ^ N) :=
      pow_le_pow_right₀ (by norm_num) (three_mul_le_two_pow_of_five_le hN5)
    have hdiv : (2 : ℝ) ^ (3 * N) / 8 ≤ (2 : ℝ) ^ (2 ^ N) / 8 :=
      div_le_div_of_nonneg_right hexp (by norm_num)
    have hlow : (2 : ℝ) ^ (2 ^ N) / 8 ≤ criticalSkewEnergy M := by
      convert criticalSkewEnergy_ge M using 1
    exact ⟨M, hlhs.trans_lt (hstrict.trans_le (hdiv.trans hlow))⟩

lemma no_uniform_threeHalves_from_log_window :
    ¬ ∃ C : ℝ, ∀ N : ℕ, criticalSkewEnergy N ≤
      C * criticalDualEnergy N * Real.sqrt (criticalDualEnergy N) := by
  rintro ⟨C, hC⟩
  obtain ⟨N, hN⟩ := exists_criticalSkewEnergy_gt_threeHalves C
  exact (not_lt_of_ge (hC N)) hN

end

end SquareIce.Analysis.DirectSkewSpectralObstruction
