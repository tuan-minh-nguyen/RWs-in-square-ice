import SquareIce.RaySpinka.Estimates.LoopDomain

set_option autoImplicit false
set_option warningAsError true

/-!
# The probability of missing a boundary at height zero modulo six

We deduce the dyadic case of Ray–Spinka, Corollary 4.2, with zero
boundary data, from the lower bound (4.2) in Proposition 4.1. We
increase the inner radius by a factor of 256 to cover all scales.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight EvenDomainPadding NestedLoss Coupling DiagonalLoop

private theorem inverse_pow (c : ℝ) (u : ℕ) :
    2 / (2 ^ ⌊c * (u : ℝ)⌋₊ : ℝ) ≤ 4 * Real.exp (-(c * Real.log 2) * u) := by
  have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (c * (u : ℝ)))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  rw [div_eq_mul_inv, ← Real.exp_log (by positivity : 0 < (2 ^ ⌊c * (u : ℝ)⌋₊ : ℝ)),
    ← Real.exp_neg, Real.log_pow]
  calc
    _ ≤ 2 * Real.exp (Real.log 2 + -(c * Real.log 2) * u) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h])) (by norm_num)
    _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring

private theorem smaller_annulus {D : Finset Lattice} {q u : ℕ} {y : Height01 D}
    (hu : 8 ≤ u) (h : miss q u y) : miss (q + 8) (u - 8) y := by
  unfold miss
  rw [show q + 8 + (u - 8) = q + u by omega]
  rintro ⟨I, hi, hb⟩
  exact h ⟨I, hi, (vertexBox_subset_vertexBox 0
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right q 8))).trans hb⟩

/-- We choose constants independent of the domain, the inner radius and
the width of the annulus. -/
theorem exists_miss_bound {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hlower : ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
      FiniteSimplyConnected D → EvenBoundary D → ∀ q u : ℕ, 200 ≤ 2 ^ q → 1 ≤ u →
      vertexBox 0 (2 ^ (q + u)) ⊆ D →
      probability (PMF.uniformOfFintype (Height01 D))
        {y | ¬ CountAtLeast (Contained (2 ^ q) (2 ^ (q + u))) y
          (⌊c * (u : ℝ)⌋₊ + 1) D 0} ≤ C * Real.exp (-c * u)) :
    ∃ B d : ℝ, 1 ≤ B ∧ 0 < d ∧
      ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
        FiniteSimplyConnected D → EvenBoundary D → ∀ q u : ℕ, vertexBox 0 (2 ^ (q + u)) ⊆ D →
        probability (PMF.uniformOfFintype (Height01 D)) {y | miss q u y} ≤
          B * Real.exp (-d * u) := by
  let d := c * Real.log 2
  have hd : 0 < d := mul_pos hc (Real.log_pos (by norm_num))
  have hdc : d ≤ c := mul_le_of_le_one_right hc.le
    ((Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num))
  have hC' : 1 ≤ C + 4 := by linarith only [hC]
  refine ⟨(C + 4) * Real.exp (d * 8), d, one_le_mul_of_one_le_of_one_le hC'
    (Real.one_le_exp_iff.mpr (by positivity)), hd, ?_⟩
  intro D _ _ hD he q u hbox
  rw [mul_assoc, ← Real.exp_add]
  by_cases hu : 9 ≤ u
  · let v := u - 8
    have hv : 1 ≤ v := by unfold v; omega
    have hu' : q + 8 + v = q + u := by unfold v; omega
    have hq : 200 ≤ (2 : ℕ) ^ (q + 8) :=
      (by decide : 200 ≤ (2 : ℕ) ^ 8).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hbox' : vertexBox 0 (2 ^ (q + 8 + v)) ⊆ D := by rwa [hu']
    have ht := hlower D hD he (q + 8) v hq hv hbox'
    have hcomp : Real.exp (-c * v) ≤ Real.exp (-d * v) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hdc) (Nat.cast_nonneg v))
    rw [show d * 8 + -d * (u : ℝ) = -d * v by
      unfold v
      rw [Nat.cast_sub (by omega : 8 ≤ u)]
      push_cast
      ring, add_mul]
    refine (probability_mono (fun y hy => smaller_annulus (q := q) (u := u)
      (y := y) (by omega) hy)).trans ?_
    refine (probability_miss_le_nested hD he (q + 8) v ⌊c * (v : ℝ)⌋₊ hbox').trans
      (add_le_add ((probability_mono ?_).trans
        (ht.trans (mul_le_mul_of_nonneg_left hcomp hC.le))) (inverse_pow c v))
    exact fun _ hn hl => hn (nestedBoundaries_of_loops hD hl)
  · have hu' : (u : ℝ) ≤ 8 := by exact_mod_cast (show u ≤ 8 by omega)
    exact (probability_le_one _ _).trans (one_le_mul_of_one_le_of_one_le hC'
      (Real.one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left hu' hd.le])))

end SquareIce.RaySpinka.SelectedZero
