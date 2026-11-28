import SquareIce.TorusLimit.NativeBalancedWidthTwoObstruction

set_option autoImplicit false

/-!
# Exponential growth radius of actual width-two square-ice realizations

The marked transfer trace evaluates to the exact number of states on the
literal `2 × (l+1)` rectangular torus.  This module converts that count into
finite-scale exponential enclosures and two asymptotic growth statements.
It concerns only the complete fixed-width-two family, not balanced
conditioning, arbitrary rectangles, full-plane realization or any statistical
limit theorem.
-/

open scoped BigOperators Polynomial
open Filter Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeBalancedWidthTwoGrowth

open SquareIce.TorusLimit
open SquareIce.TorusLimit.NativeBalancedWidthTwoObstruction

/-- Real-valued form of the exact cardinality of all actual width-two ice
states.  The carrier is unchanged from `card_all_widthTwo`. -/
theorem card_all_widthTwo_real (l : ℕ) :
    (Fintype.card (RectIceEnvironment 2 (l + 1)) : ℝ) =
      2 * 2 ^ (l + 1) + 3 ^ (l + 1) + 1 := by
  exact_mod_cast card_all_widthTwo l

/-- Exact normalization by the dominant transfer eigenvalue.  This is an
identity for the actual torus realization count, not an approximate matrix
norm surrogate. -/
theorem card_all_div_three_pow (l : ℕ) :
    (Fintype.card (RectIceEnvironment 2 (l + 1)) : ℝ) / (3 : ℝ) ^ (l + 1) =
      2 * (2 / 3 : ℝ) ^ (l + 1) + 1 + (1 / 3 : ℝ) ^ (l + 1) := by
  rw [card_all_widthTwo_real]
  simp only [div_pow]
  field_simp
  ring

/-- Uniform finite-scale exponential enclosure of the actual configuration
count.  Both comparisons are in the natural numbers. -/
theorem card_all_growth_bounds (l : ℕ) :
    3 ^ (l + 1) ≤ Fintype.card (RectIceEnvironment 2 (l + 1)) ∧
      Fintype.card (RectIceEnvironment 2 (l + 1)) ≤ 4 * 3 ^ (l + 1) := by
  rw [card_all_widthTwo]
  have h23 : 2 ^ (l + 1) ≤ 3 ^ (l + 1) :=
    Nat.pow_le_pow_left (by omega) _
  have h3 : 0 < 3 ^ (l + 1) := pow_pos (by omega) _
  omega

/-- Every transverse size has an actual rectangular ice realization.  This
uses the positive exact count rather than enumerating configurations. -/
theorem nonempty_rectIceEnvironment (l : ℕ) :
    Nonempty (RectIceEnvironment 2 (l + 1)) := by
  apply Fintype.card_pos_iff.mp
  rw [card_all_widthTwo]
  positivity

/-- The complete actual width-two configuration count is asymptotic to
`3^(l+1)` in the normalized exponential sense. -/
theorem tendsto_card_all_div_three_pow :
    Tendsto (fun l : ℕ =>
      (Fintype.card (RectIceEnvironment 2 (l + 1)) : ℝ) / (3 : ℝ) ^ (l + 1))
      atTop (𝓝 1) := by
  simp_rw [card_all_div_three_pow]
  have h2 : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h3 : Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2' := h2.comp (tendsto_add_atTop_nat 1)
  have h3' := h3.comp (tendsto_add_atTop_nat 1)
  have h := ((h2'.const_mul 2).add (tendsto_const_nhds (x := (1 : ℝ)))).add h3'
  norm_num at h
  simpa only [Function.comp_apply] using h

/-- The exponential growth radius of the actual complete width-two torus
configuration space is exactly three.  At index `l`, the root is taken at the
positive transverse length `l+1`; real exponentiation is used for that root. -/
theorem tendsto_card_all_root :
    Tendsto (fun l : ℕ =>
      (Fintype.card (RectIceEnvironment 2 (l + 1)) : ℝ) ^
        (((l + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 3) := by
  let c : ℕ → ℝ := fun l => Fintype.card (RectIceEnvironment 2 (l + 1))
  let q : ℕ → ℝ := fun l => c l / (3 : ℝ) ^ (l + 1)
  let e : ℕ → ℝ := fun l => (((l + 1 : ℕ) : ℝ)⁻¹)
  have hc (l : ℕ) : c l = (3 : ℝ) ^ (l + 1) * q l := by
    dsimp [q]
    field_simp
  have hroot (l : ℕ) : c l ^ e l = 3 * q l ^ e l := by
    rw [hc, Real.mul_rpow (by positivity) (by positivity)]
    dsimp [e]
    rw [Real.pow_rpow_inv_natCast (by norm_num) (Nat.succ_ne_zero l)]
  have hnat : Tendsto (fun l : ℕ => ((l + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have he : Tendsto e atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp hnat
  have hq : Tendsto q atTop (𝓝 1) := by
    exact tendsto_card_all_div_three_pow
  have hqr : Tendsto (fun l => q l ^ e l) atTop (𝓝 1) := by
    have h := hq.rpow he (Or.inl one_ne_zero)
    simpa only [Real.rpow_zero] using h
  change Tendsto (fun l => c l ^ e l) atTop (𝓝 3)
  simp_rw [hroot]
  simpa only [mul_one] using (tendsto_const_nhds (x := (3 : ℝ))).mul hqr

end SquareIce.TorusLimit.NativeBalancedWidthTwoGrowth
