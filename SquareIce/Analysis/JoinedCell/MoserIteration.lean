import SquareIce.Analysis.JoinedCell.MoserDoubling

set_option warningAsError true

/-!
# Uniform maximum from the dyadic shifted moments

We iterate the actual normalized inequality with exponents doubling at each
step. A finite positive vertex mass suffices to pass to a pointwise bound;
no lower bound on that mass uniform in the cell size is required.

The deterministic generator and source hypotheses of the doubling step
are retained. See paper/main.tex, Lemma lem:cell.maximum, Step 2.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

private lemma dyadicWeight_ge_nat_succ (j : ℕ) : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith

/-- The polynomial factors in the dyadic recurrence are summable in the
logarithmic iteration. We use an exact integer-power induction instead of
introducing roots or a separate infinite product. -/
theorem dyadic_moser_sequence_bound (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j)
    (hrec : ∀ j, a (j + 1) ≤ (2 : ℝ) ^ (14 + 2 * j) * a j ^ 2) :
    ∀ j, (2 : ℝ) ^ (2 * j + 16) * a j ≤
      ((2 : ℝ) ^ 16 * a 0) ^ (2 ^ j) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hs := mul_le_mul_of_nonneg_left (hrec j)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * (j + 1) + 16))
    have hsq := (sq_le_sq₀ (mul_nonneg (by positivity) (ha j))
      (pow_nonneg (mul_nonneg (by norm_num) (ha 0)) _)).mpr ih
    calc
      (2 : ℝ) ^ (2 * (j + 1) + 16) * a (j + 1) ≤
          2 ^ (2 * (j + 1) + 16) * (2 ^ (14 + 2 * j) * a j ^ 2) := hs
      _ = (2 ^ (2 * j + 16) * a j) ^ 2 := by
        calc
          _ = (2 : ℝ) ^ ((2 * (j + 1) + 16) + (14 + 2 * j)) * a j ^ 2 := by
            rw [pow_add]
            ring
          _ = (2 : ℝ) ^ ((2 * j + 16) * 2) * a j ^ 2 := by
            rw [show (2 * (j + 1) + 16) + (14 + 2 * j) = (2 * j + 16) * 2 by omega]
          _ = _ := by rw [pow_mul, mul_pow]
      _ ≤ (((2 : ℝ) ^ 16 * a 0) ^ (2 ^ j)) ^ 2 := hsq
      _ = _ := by rw [← pow_mul, pow_succ (2 : ℕ)]

/-- Positive point masses turn the strengthened moment bound into a pointwise
bound with an absolute constant, independently of the point mass. -/
theorem dyadic_moser_pointwise_bound (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (ha0 : 0 < a 0)
    (hrec : ∀ j, a (j + 1) ≤ (2 : ℝ) ^ (14 + 2 * j) * a j ^ 2)
    (w v : ℝ) (hw : 0 < w)
    (hpoint : ∀ j, w * v ^ (2 ^ j) ≤ a j) :
    v ≤ (2 : ℝ) ^ 16 * a 0 := by
  by_contra! hv
  let C : ℝ := (2 : ℝ) ^ 16 * a 0
  have hC : 0 < C := mul_pos (by norm_num) ha0
  have hvC : C ≤ v := hv.le
  have hbound := dyadic_moser_sequence_bound a ha hrec
  have hsmall (j : ℕ) : (2 : ℝ) ^ (2 * j + 16) * w ≤ 1 := by
    have hp : C ^ (2 ^ j) ≤ v ^ (2 ^ j) :=
      pow_le_pow_left₀ hC.le hvC _
    have hh := (mul_le_mul_of_nonneg_left hp hw.le).trans (hpoint j)
    have hi := (mul_le_mul_of_nonneg_left hh
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)).trans (hbound j)
    apply le_of_mul_le_mul_right ?_ (pow_pos hC (2 ^ j))
    calc
      (2 : ℝ) ^ (2 * j + 16) * w * C ^ (2 ^ j) =
          2 ^ (2 * j + 16) * (w * C ^ (2 ^ j)) := by ring
      _ ≤ C ^ (2 ^ j) := hi
      _ = 1 * C ^ (2 ^ j) := by ring
  obtain ⟨j, hj⟩ := exists_nat_gt w⁻¹
  have hpow : (2 : ℝ) ^ j ≤ 2 ^ (2 * j + 16) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hlt : 1 < (j : ℝ) * w := by
    have hh := mul_lt_mul_of_pos_right hj hw
    rw [inv_mul_cancel₀ hw.ne'] at hh
    exact hh
  have hjle : (j : ℝ) ≤ (2 : ℝ) ^ (2 * j + 16) :=
    (by linarith : (j : ℝ) ≤ (j : ℝ) + 1).trans
      ((dyadicWeight_ge_nat_succ j).trans hpow)
  exact (not_lt_of_ge (hsmall j))
    (hlt.trans_le (mul_le_mul_of_nonneg_right hjle hw.le))

private lemma dyadic_doubling_constant (j : ℕ) :
    4 + 4096 * ((2 : ℕ) ^ j : ℝ) ^ 2 ≤ (2 : ℝ) ^ (14 + 2 * j) := by
  push_cast
  rw [pow_add, pow_mul]
  norm_num only [show (2 : ℝ) ^ 14 = 16384 by norm_num, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have h := dyadicWeight_ge_nat_succ j
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hp : 1 ≤ (2 : ℝ) ^ j := by linarith
  have hs := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (by positivity)).mpr hp
  rw [show (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 by
    rw [← pow_mul, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    congr 1
    omega]
  nlinarith only [hs]

/-- The normalized exponent-doubling estimate implies a uniform maximum
estimate for every vertex of the joined graph. The assumptions refer to the
same field, source and generator at all powers. -/
theorem joinedMoser_shift_sq_le_of_generator
    (U : Rect) (hU : U.m = U.n) {b β : ℝ}
    (hb : 0 < b) (hβ : 0 ≤ β) (hshift : (U.m : ℝ) * β ≤ b)
    (L : JoinedVertex U → JoinedVertex U → ℝ)
    (hL : ∀ x y, x ≠ y → 0 ≤ L x y)
    (hrow : ∀ x, ∑ y, L x y = 0)
    (hcol : ∀ y, ∑ x, joinedWeight U x * L x y = 0)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hbond : ∀ n : ℕ, weightedHalfPowerSum (n + 1) b (joinedWeight U) (offDiag L) f =
      2 * bondHalfPowerSum U (n + 1) b f)
    (hqjoin : ∀ n : ℕ,
      -∑ x, joinedWeight U x * phiDeriv (n + 1) b (f x) *
        generatorIncrement L f x = bondDerivativeSource U (n + 1) b f B)
    (x : JoinedVertex U) :
    shift b (f x) ^ 2 ≤ (2 : ℝ) ^ 16 *
      ((2 * area U)⁻¹ * joinedShiftPowerMoment U 2 b f) := by
  let m : ℝ := 2 * area U
  let a : ℕ → ℝ := fun j => joinedShiftPowerMoment U (2 * 2 ^ j) b f / m
  have hm : 0 < m := mul_pos (by norm_num) (area_pos U)
  have hmoment (n : ℕ) : 0 ≤ joinedShiftPowerMoment U n b f := by
    unfold joinedShiftPowerMoment
    exact Finset.sum_nonneg fun z _ =>
      mul_nonneg (joinedWeight_pos U z).le (pow_nonneg (shift_nonneg hb _) _)
  have ha (j : ℕ) : 0 ≤ a j := div_nonneg (hmoment _) hm.le
  have hpoint (j : ℕ) :
      joinedWeight U x / m * (shift b (f x) ^ 2) ^ (2 ^ j) ≤ a j := by
    have hle : joinedWeight U x * shift b (f x) ^ (2 * 2 ^ j) ≤
        joinedShiftPowerMoment U (2 * 2 ^ j) b f := by
      unfold joinedShiftPowerMoment
      exact Finset.single_le_sum
        (fun z _ => mul_nonneg (joinedWeight_pos U z).le
          (pow_nonneg (shift_nonneg hb _) _)) (Finset.mem_univ x)
    rw [← pow_mul]
    change joinedWeight U x / m * shift b (f x) ^ (2 * 2 ^ j) ≤ _
    rw [div_mul_eq_mul_div]
    exact (div_le_div_iff_of_pos_right hm).mpr hle
  have ha0 : 0 < a 0 := by
    have hp := hpoint 0
    exact (mul_pos (div_pos (joinedWeight_pos U x) hm)
      (pow_pos (pow_pos (shift_pos hb _) 2) (2 ^ 0))).trans_le hp
  have hrec (j : ℕ) : a (j + 1) ≤ (2 : ℝ) ^ (14 + 2 * j) * a j ^ 2 := by
    let n : ℕ := 2 ^ j - 1
    have hn : n + 1 = 2 ^ j := by
      have hpos : 0 < (2 : ℕ) ^ j := by positivity
      dsimp [n]
      omega
    have hd := joinedMoser_doubling_of_generator U hU n hb hβ hshift
      L hL hrow hcol f B hB (hbond n) (hqjoin n)
    rw [hn] at hd
    push_cast at hd
    have hc := dyadic_doubling_constant j
    have hmul := mul_le_mul_of_nonneg_right hc
      (sq_nonneg (joinedShiftPowerMoment U (2 * 2 ^ j) b f))
    have h := hd.trans hmul
    change m * joinedShiftPowerMoment U (4 * 2 ^ j) b f ≤ _ at h
    have he : 2 * (2 : ℕ) ^ (j + 1) = 4 * 2 ^ j := by
      rw [pow_succ]
      ring
    dsimp [a]
    rw [he]
    -- Clear the exact positive normalization on both sides.
    have hh := (div_le_div_iff_of_pos_right (pow_pos hm 2)).mpr h
    calc
      joinedShiftPowerMoment U (4 * 2 ^ j) b f / m =
          (m * joinedShiftPowerMoment U (4 * 2 ^ j) b f) / m ^ 2 := by
        field_simp [hm.ne']
      _ ≤ _ := hh
      _ = _ := by rw [div_pow]; ring
  have h := dyadic_moser_pointwise_bound a ha ha0 hrec
    (joinedWeight U x / m) (shift b (f x) ^ 2)
    (div_pos (joinedWeight_pos U x) hm) hpoint
  simpa [a, m, div_eq_mul_inv, mul_comm] using h

end

end SquareIce.CellGrid.Rect
