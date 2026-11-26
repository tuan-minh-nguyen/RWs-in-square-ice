import SquareIce.TorusLimit.BalancedMaximalWindingComplement

/-!
# The striped maximal-winding lower bound has zero asymptotic mass

The even--even unit faces of the checkerboard configuration are directed
four-cycles.  Reversing any selection of these edge-disjoint faces preserves
the ice rule and both zero-winding conditions.  There are `m^2` independent
faces on the `2*m` torus, and the selected bits can be recovered from their
lower-left horizontal arrows.  Consequently the both-zero-winding sector has
at least `2^(m^2)` configurations.

The two striped maximal-winding sectors contain `2*choose(2*m,m)` elements.
Their proportion of the balanced sector is therefore eventually bounded by
`2*(1/2)^m`, and tends to zero.  This rules out a uniform positive floor from
that particular injection only; it says nothing about a lower bound for the
full complementary-winding event.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

noncomputable section

private lemma pos_of_neZero_two_mul (m : ℕ) [NeZero (2 * m)] : 0 < m := by
  have h := NeZero.ne (2 * m)
  omega

/-- The block coordinate containing an ordinary torus coordinate. -/
private def blockCoordinate (m : ℕ) (a : ZMod (2 * m)) : ZMod m :=
  (a.val / 2 : ℕ)

/-- The lower-left coordinate of block `i`. -/
private def doubledCoordinate (m : ℕ) (i : ZMod m) : ZMod (2 * m) :=
  (2 * i.val : ℕ)

private lemma one_val_at_two_mul (m : ℕ) [NeZero (2 * m)] :
    (1 : ZMod (2 * m)).val = 1 := by
  apply ZMod.val_one''
  have := pos_of_neZero_two_mul m
  omega

private lemma val_pred_of_odd (m : ℕ) [NeZero (2 * m)]
    {a : ZMod (2 * m)} (ha : a.val % 2 = 1) : (a - 1).val = a.val - 1 := by
  have hle : (1 : ZMod (2 * m)).val ≤ a.val := by
    rw [one_val_at_two_mul]
    omega
  simpa only [one_val_at_two_mul] using ZMod.val_sub hle

private lemma pred_parity_of_odd (m : ℕ) [NeZero (2 * m)]
    {a : ZMod (2 * m)} (ha : a.val % 2 = 1) : (a - 1).val % 2 = 0 := by
  rw [val_pred_of_odd m ha]
  omega

private lemma pred_parity_of_even (m : ℕ) [NeZero (2 * m)]
    {a : ZMod (2 * m)} (ha : a.val % 2 = 0) : (a - 1).val % 2 = 1 := by
  have hm := pos_of_neZero_two_mul m
  by_cases hzero : a = 0
  · subst a
    have hval : (-1 : ZMod (2 * m)).val = 2 * m - 1 := by
      rw [ZMod.neg_val', one_val_at_two_mul,
        Nat.mod_eq_of_lt (by omega)]
    rw [zero_sub, hval]
    omega
  · have hpos : 0 < a.val := ZMod.val_pos.mpr hzero
    rw [ZMod.val_sub (by rw [one_val_at_two_mul]; omega), one_val_at_two_mul]
    omega

private lemma blockCoordinate_pred_of_odd (m : ℕ) [NeZero (2 * m)]
    {a : ZMod (2 * m)} (ha : a.val % 2 = 1) :
    blockCoordinate m (a - 1) = blockCoordinate m a := by
  unfold blockCoordinate
  rw [val_pred_of_odd m ha]
  congr 1
  omega

private lemma doubledCoordinate_val (m : ℕ) [NeZero m] (i : ZMod m) :
    (doubledCoordinate m i).val = 2 * i.val := by
  apply ZMod.val_cast_of_lt
  have hi := i.val_lt
  omega

private lemma doubledCoordinate_even (m : ℕ) [NeZero m] (i : ZMod m) :
    (doubledCoordinate m i).val % 2 = 0 := by
  rw [doubledCoordinate_val]
  omega

private lemma blockCoordinate_doubled (m : ℕ) [NeZero m] (i : ZMod m) :
    blockCoordinate m (doubledCoordinate m i) = i := by
  unfold blockCoordinate
  rw [doubledCoordinate_val]
  simp

/-- Reverse the selected edge-disjoint directed checkerboard faces. -/
private def tiledConfiguration (m : ℕ)
    (ε : ZMod m × ZMod m → Bool) : Configuration (2 * m) where
  arrow x i :=
    if i = 0 then
      if x.1.val % 2 = 0 ∧ ε (blockCoordinate m x.1, blockCoordinate m x.2) then
        arrowFlip ((checkerConfiguration (2 * m)).arrow x i)
      else (checkerConfiguration (2 * m)).arrow x i
    else
      if x.2.val % 2 = 0 ∧ ε (blockCoordinate m x.1, blockCoordinate m x.2) then
        arrowFlip ((checkerConfiguration (2 * m)).arrow x i)
      else (checkerConfiguration (2 * m)).arrow x i

private lemma ice_tiledConfiguration (m : ℕ) [NeZero (2 * m)]
    (ε : ZMod m × ZMod m → Bool) : IceConfiguration (tiledConfiguration m ε) := by
  intro x
  simp only [IceAt, Fin.sum_univ_two]
  rcases Nat.mod_two_eq_zero_or_one (n := x.1.val) with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one (n := x.2.val) with hb | hb <;>
    by_cases hε : ε (blockCoordinate m x.1, blockCoordinate m x.2) <;>
    simp [tiledConfiguration, step, checkerConfiguration, ha, hb, hε,
      pred_parity_of_even m, pred_parity_of_odd m,
      blockCoordinate_pred_of_odd m, Arrow.value, arrowFlip]


/-- An ordinary natural-number coordinate on the even torus. -/
private def natCoordinate (m : ℕ) (k : ℕ) : ZMod (2 * m) := k

private lemma natCoordinate_val_of_lt {m k : ℕ} (hk : k < 2 * m) :
    (natCoordinate m k).val = k := by
  exact ZMod.val_cast_of_lt hk

private lemma blockCoordinate_odd_eq_even (m : ℕ) [NeZero (2 * m)]
    {j : ℕ} (hj : j < m) :
    blockCoordinate m (natCoordinate m (2 * j + 1)) =
      blockCoordinate m (natCoordinate m (2 * j)) := by
  unfold blockCoordinate
  rw [natCoordinate_val_of_lt (by omega), natCoordinate_val_of_lt (by omega)]
  congr 1
  omega

private lemma tiled_horizontal_pair (m : ℕ) [NeZero (2 * m)]
    (ε : ZMod m × ZMod m → Bool) {j : ℕ} (hj : j < m) :
    arrowIntValue ((tiledConfiguration m ε).arrow
        (0, natCoordinate m (2 * j)) 0) +
      arrowIntValue ((tiledConfiguration m ε).arrow
        (0, natCoordinate m (2 * j + 1)) 0) = 0 := by
  have hblock := blockCoordinate_odd_eq_even m hj
  have heven := natCoordinate_val_of_lt (m := m) (k := 2 * j) (by omega)
  have hodd := natCoordinate_val_of_lt (m := m) (k := 2 * j + 1) (by omega)
  by_cases hε : ε (blockCoordinate m (0 : ZMod (2 * m)),
      blockCoordinate m (natCoordinate m (2 * j))) <;>
    simp [tiledConfiguration, checkerConfiguration,
      heven, hodd, hblock, hε, arrowFlip, arrowIntValue]

private lemma tiled_vertical_pair (m : ℕ) [NeZero (2 * m)]
    (ε : ZMod m × ZMod m → Bool) {j : ℕ} (hj : j < m) :
    arrowIntValue ((tiledConfiguration m ε).arrow
        (natCoordinate m (2 * j), 0) 1) +
      arrowIntValue ((tiledConfiguration m ε).arrow
        (natCoordinate m (2 * j + 1), 0) 1) = 0 := by
  have hblock := blockCoordinate_odd_eq_even m hj
  have heven := natCoordinate_val_of_lt (m := m) (k := 2 * j) (by omega)
  have hodd := natCoordinate_val_of_lt (m := m) (k := 2 * j + 1) (by omega)
  by_cases hε : ε (blockCoordinate m (natCoordinate m (2 * j)),
      blockCoordinate m (0 : ZMod (2 * m))) <;>
    simp [tiledConfiguration, checkerConfiguration,
      heven, hodd, hblock, hε, arrowFlip, arrowIntValue]

private lemma sum_range_two_mul_of_pair_cancel (f : ℕ → ℤ) (m : ℕ)
    (hf : ∀ j < m, f (2 * j) + f (2 * j + 1) = 0) :
    (∑ k ∈ Finset.range (2 * m), f k) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      rw [ih (fun j hj => hf j (by omega))]
      have hlast := hf m (by omega)
      omega

private lemma tiled_horizontal_base_sum (m : ℕ) [NeZero (2 * m)]
    (ε : ZMod m × ZMod m → Bool) :
    (∑ b : ZMod (2 * m), arrowIntValue
      ((tiledConfiguration m ε).arrow (0, b) 0)) = 0 := by
  let f : ℕ → ℤ := fun k => arrowIntValue
    ((tiledConfiguration m ε).arrow (0, natCoordinate m k) 0)
  calc
    (∑ b : ZMod (2 * m), arrowIntValue
        ((tiledConfiguration m ε).arrow (0, b) 0)) = ∑ k : Fin (2 * m), f k := by
      apply Fintype.sum_equiv (ZMod.finEquiv (2 * m)).symm
      intro b
      simp [f, natCoordinate, finEquiv_symm_val]
    _ = ∑ k ∈ Finset.range (2 * m), f k := by
      simpa using Fin.sum_univ_eq_sum_range f (2 * m)
    _ = 0 := sum_range_two_mul_of_pair_cancel f m
      (fun j hj => tiled_horizontal_pair m ε hj)

private lemma tiled_vertical_base_sum (m : ℕ) [NeZero (2 * m)]
    (ε : ZMod m × ZMod m → Bool) :
    (∑ a : ZMod (2 * m), arrowIntValue
      ((tiledConfiguration m ε).arrow (a, 0) 1)) = 0 := by
  let f : ℕ → ℤ := fun k => arrowIntValue
    ((tiledConfiguration m ε).arrow (natCoordinate m k, 0) 1)
  calc
    (∑ a : ZMod (2 * m), arrowIntValue
        ((tiledConfiguration m ε).arrow (a, 0) 1)) = ∑ k : Fin (2 * m), f k := by
      apply Fintype.sum_equiv (ZMod.finEquiv (2 * m)).symm
      intro a
      simp [f, natCoordinate, finEquiv_symm_val]
    _ = ∑ k ∈ Finset.range (2 * m), f k := by
      simpa using Fin.sum_univ_eq_sum_range f (2 * m)
    _ = 0 := sum_range_two_mul_of_pair_cancel f m
      (fun j hj => tiled_vertical_pair m ε hj)

private def tiledEnvironment (m : ℕ) [NeZero (2 * m)]
    (ε : ZMod m × ZMod m → Bool) : IceEnvironment (2 * m) :=
  ⟨tiledConfiguration m ε, ice_tiledConfiguration m ε⟩

private lemma zeroWinding_tiledEnvironment (m : ℕ) [NeZero (2 * m)]
    (ε : ZMod m × ZMod m → Bool) : ZeroWinding (tiledEnvironment m ε) := by
  rw [zeroWinding_iff_balanced_and_zeroHorizontalWinding]
  constructor
  · exact (balanced_iff_base _).2 (tiled_horizontal_base_sum m ε)
  · exact (zeroHorizontalWinding_iff_base _).2 (tiled_vertical_base_sum m ε)


private def tiledZeroWindingEnvironment (m : ℕ) [NeZero (2 * m)]
    (ε : ZMod m × ZMod m → Bool) : ZeroWindingEnvironment (2 * m) :=
  ⟨tiledEnvironment m ε, zeroWinding_tiledEnvironment m ε⟩

private lemma tiledZeroWindingEnvironment_lowerLeft (m : ℕ)
    [NeZero (2 * m)] [NeZero m] (ε : ZMod m × ZMod m → Bool)
    (p : ZMod m × ZMod m) :
    (tiledZeroWindingEnvironment m ε).1.1.arrow
        (doubledCoordinate m p.1, doubledCoordinate m p.2) 0 =
      if ε p then Arrow.forward else Arrow.backward := by
  simp [tiledZeroWindingEnvironment, tiledEnvironment, tiledConfiguration,
    checkerConfiguration, doubledCoordinate_even, blockCoordinate_doubled,
    arrowFlip]

private lemma tiledZeroWindingEnvironment_injective (m : ℕ)
    [NeZero (2 * m)] [NeZero m] :
    Function.Injective (tiledZeroWindingEnvironment m) := by
  intro ε δ h
  funext p
  have ha := congrArg (fun z : ZeroWindingEnvironment (2 * m) =>
    z.1.1.arrow (doubledCoordinate m p.1, doubledCoordinate m p.2) 0) h
  cases hp : ε p <;> cases hq : δ p <;>
    simp [tiledZeroWindingEnvironment_lowerLeft, hp, hq] at ha ⊢

/-- Independent reversals of the `m^2` even--even checkerboard faces inject
into the actual both-zero-winding state space. -/
theorem two_pow_sq_le_card_zeroWinding (m : ℕ) [NeZero (2 * m)] :
    2 ^ (m ^ 2) ≤ Fintype.card (ZeroWindingEnvironment (2 * m)) := by
  let _ : NeZero m := ⟨Nat.ne_of_gt (pos_of_neZero_two_mul m)⟩
  have hcard := Fintype.card_le_of_injective
    (tiledZeroWindingEnvironment m) (tiledZeroWindingEnvironment_injective m)
  simpa only [Fintype.card_fun, Fintype.card_prod, ZMod.card,
    Fintype.card_bool, pow_two] using hcard

/-- The same exponential-in-area lower bound applies to the balanced state
space, which contains the both-zero-winding sector. -/
theorem two_pow_sq_le_card_balanced (m : ℕ) [NeZero (2 * m)] :
    2 ^ (m ^ 2) ≤ Fintype.card (BalancedEnvironment (2 * m)) := by
  have hzero := two_pow_sq_le_card_zeroWinding m
  have hbal := card_zeroWinding_add_two_mul_choose_le_card_balanced m
  omega


/-- The proportion of the balanced state space supplied by the two striped
maximal-winding sectors from `BalancedMaximalWindingComplement`. -/
noncomputable def stripedWindingRatio (m : ℕ) [NeZero (2 * m)] : ℝ :=
  (2 * Nat.choose (2 * m) m : ℝ) / Fintype.card (BalancedEnvironment (2 * m))

private lemma stripedWindingRatio_le_aux (m : ℕ) [NeZero (2 * m)] (hm : 3 ≤ m) :
    stripedWindingRatio m ≤
      ((2 ^ (2 * m + 1) : ℕ) : ℝ) / ((2 ^ (3 * m) : ℕ) : ℝ) := by
  have hexp : 3 * m ≤ m ^ 2 := by nlinarith
  have hden : 2 ^ (3 * m) ≤ Fintype.card (BalancedEnvironment (2 * m)) :=
    le_trans (Nat.pow_le_pow_right (by decide) hexp) (two_pow_sq_le_card_balanced m)
  have hnum : 2 * Nat.choose (2 * m) m ≤ 2 ^ (2 * m + 1) := by
    calc
      2 * Nat.choose (2 * m) m ≤ 2 * 2 ^ (2 * m) :=
        Nat.mul_le_mul_left 2 (Nat.choose_le_two_pow _ _)
      _ = 2 ^ (2 * m + 1) := by rw [pow_succ]; omega
  unfold stripedWindingRatio
  calc
    (2 * Nat.choose (2 * m) m : ℝ) / Fintype.card (BalancedEnvironment (2 * m)) ≤
        ((2 ^ (2 * m + 1) : ℕ) : ℝ) /
          Fintype.card (BalancedEnvironment (2 * m)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hnum
    _ ≤ ((2 ^ (2 * m + 1) : ℕ) : ℝ) / ((2 ^ (3 * m) : ℕ) : ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast hden

private lemma two_pow_ratio_eq (m : ℕ) :
    ((2 ^ (2 * m + 1) : ℕ) : ℝ) / ((2 ^ (3 * m) : ℕ) : ℝ) =
      2 * (1 / 2 : ℝ) ^ m := by
  norm_num only [Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow]
  rw [show 3 * m = m + 2 * m by omega, pow_add, pow_add]
  field_simp

/-- For `m ≥ 3`, the old striped sector ratio is exponentially small. -/
theorem stripedWindingRatio_le_two_mul_half_pow (m : ℕ) [NeZero (2 * m)]
    (hm : 3 ≤ m) : stripedWindingRatio m ≤ 2 * (1 / 2 : ℝ) ^ m := by
  rw [← two_pow_ratio_eq]
  exact stripedWindingRatio_le_aux m hm

/-- On the positive-even sequence `2*(k+1)`, the explicit striped lower bound
from Wave 95 tends to zero. -/
theorem tendsto_stripedWindingRatio :
    Tendsto (fun k => stripedWindingRatio (k + 1)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hmajor : Tendsto (fun k : ℕ => 2 * (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
    have hshift := (tendsto_add_atTop_iff_nat 1).2 hpow
    simpa using hshift.const_mul 2
  apply squeeze_zero' _ _ hmajor
  · exact Eventually.of_forall (fun k => (maximalWindingRatio_pos k).le)
  · filter_upwards [eventually_ge_atTop 2] with k hk
    exact stripedWindingRatio_le_two_mul_half_pow (k + 1) (by omega)


/-- The same limit, written with the exact ratio used by Wave 95 rather than
its named abbreviation. -/
theorem tendsto_wave95_maximalWindingRatio :
    Tendsto (fun k =>
      (2 * Nat.choose (2 * (k + 1)) (k + 1) : ℝ) /
        Fintype.card (BalancedEnvironment (2 * (k + 1)))) atTop (𝓝 0) :=
  tendsto_stripedWindingRatio

/-- Consequently, no positive constant is a volume-uniform lower bound for
this particular striped injection. -/
theorem stripedWindingRatio_has_no_uniform_positive_floor :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ k, c ≤ stripedWindingRatio (k + 1) := by
  rintro ⟨c, hc, hfloor⟩
  have hevent : ∀ᶠ k in atTop, stripedWindingRatio (k + 1) < c :=
    (tendsto_order.1 tendsto_stripedWindingRatio).2 c hc
  obtain ⟨k, hk⟩ := (hevent.and (eventually_ge_atTop 0)).exists
  exact (not_lt_of_ge (hfloor k)) hk.1

end

end SquareIce.TorusLimit
