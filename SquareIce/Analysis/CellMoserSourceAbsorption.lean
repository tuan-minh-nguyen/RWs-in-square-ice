import SquareIce.Analysis.CellJoinedGraph

/-!
# The source-absorption step of the finite-cell Moser iteration

This file adds the second scalar shifted-power inequality used after `qconv` in
`main.tex`. It then proves the resulting absorption inequality on the literal
boundary-identified two-copy rectangular cell, including both copies of every
bond and the original boundary weights.

The nonzero-stream joined Euler identity is *not* constructed here. The final
conditional theorem separately displays the candidate generator's rate and
invariance laws, its positive-bond expansion, and that identity as `hqjoin`,
with its normalization made explicit. The discrete Sobolev estimate and the
resulting `qmax`/`qmom` scale bounds are not asserted.
-/

namespace SquareIce.CellMoserConvex

open scoped BigOperators

/-- Factor the odd-power difference into its half-power part and the remaining
mixed term. Natural-number truncated subtraction is intentional: at `n = 0`
both sides of the later estimate vanish. -/
lemma pow_two_mul_sub_one_sub_factor {n : ℕ} (hn : 0 < n) (A B : ℝ) :
    A ^ (2 * n - 1) - B ^ (2 * n - 1) =
      (A ^ n - B ^ n) * (A ^ (n - 1) + B ^ (n - 1)) -
        (A - B) * A ^ (n - 1) * B ^ (n - 1) := by
  cases n with
  | zero => simp at hn
  | succ n =>
      have hpow (C : ℝ) : C ^ (2 * (n + 1) - 1) = C ^ (n + 1) * C ^ n := by
        rw [← pow_add]
        congr 1
        omega
      have hsucc (C : ℝ) : C ^ (n + 1) = C * C ^ n := by
        rw [pow_succ]
        ring
      simp only [Nat.add_sub_cancel]
      rw [hpow, hpow, hsucc A, hsucc B]
      ring

/-- Ordered form of the second shifted-power estimate. -/
lemma ordered_abs_pow_two_mul_sub_one_sub_le {n : ℕ} (hn : 0 < n) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hBA : B ≤ A) :
    |A ^ (2 * n - 1) - B ^ (2 * n - 1)| ≤
      2 * |A ^ n - B ^ n| * (A ^ (n - 1) + B ^ (n - 1)) := by
  have hD : 0 ≤ A ^ n - B ^ n :=
    sub_nonneg.mpr (pow_le_pow_left₀ hB hBA n)
  have hR : 0 ≤ (A - B) * A ^ (n - 1) * B ^ (n - 1) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hBA) (pow_nonneg hA _))
      (pow_nonneg hB _)
  have hcompare : A ^ (2 * n - 1) - B ^ (2 * n - 1) ≤
      (A ^ n - B ^ n) * (A ^ (n - 1) + B ^ (n - 1)) := by
    rw [pow_two_mul_sub_one_sub_factor hn]
    linarith
  have hnonneg : 0 ≤ A ^ (2 * n - 1) - B ^ (2 * n - 1) :=
    sub_nonneg.mpr (pow_le_pow_left₀ hB hBA (2 * n - 1))
  rw [abs_of_nonneg hnonneg, abs_of_nonneg hD]
  have hQ : 0 ≤ A ^ (n - 1) + B ^ (n - 1) :=
    add_nonneg (pow_nonneg hA _) (pow_nonneg hB _)
  nlinarith [mul_nonneg hD hQ]

/-- The paper's estimate
`|w(s)^(k-1)-w(t)^(k-1)| ≤ 2 |w(s)^(k/2)-w(t)^(k/2)|`
`(w(s)^((k-2)/2)+w(t)^((k-2)/2))` for nonnegative `w(s), w(t)` and even
`k = 2*n`. -/
lemma abs_pow_two_mul_sub_one_sub_le (n : ℕ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |A ^ (2 * n - 1) - B ^ (2 * n - 1)| ≤
      2 * |A ^ n - B ^ n| * (A ^ (n - 1) + B ^ (n - 1)) := by
  cases n with
  | zero => simp
  | succ n =>
      rcases le_total A B with hAB | hBA
      · have h := ordered_abs_pow_two_mul_sub_one_sub_le (Nat.succ_pos n)
          hB hA hAB
        simpa only [abs_sub_comm, add_comm] using h
      · exact ordered_abs_pow_two_mul_sub_one_sub_le (Nat.succ_pos n)
          hA hB hBA

/-- The second scalar estimate for the literal positive-part shift. -/
lemma abs_shift_pow_two_mul_sub_one_sub_le (n : ℕ) {b s t : ℝ} (hb : 0 < b) :
    |shift b s ^ (2 * n - 1) - shift b t ^ (2 * n - 1)| ≤
      2 * |shift b s ^ n - shift b t ^ n| *
        (shift b s ^ (n - 1) + shift b t ^ (n - 1)) := by
  exact abs_pow_two_mul_sub_one_sub_le n (shift_nonneg hb s) (shift_nonneg hb t)

/-- The one-sided `phi` derivative has the same shifted-power formula on both
sides of zero. -/
lemma phiDeriv_eq_shift (n : ℕ) {b t : ℝ} :
    phiDeriv n b t = (2 * n : ℝ) *
      (shift b t ^ (2 * n - 1) - b ^ (2 * n - 1)) := by
  by_cases ht : 0 < t
  · simp [phiDeriv, ht]
  · have ht' : t ≤ 0 := le_of_not_gt ht
    simp [phiDeriv, ht, shift_of_nonpos ht']

end SquareIce.CellMoserConvex

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

/-- Vertex moment multiplying the half-power gradient in the Moser source
absorption. The sums run over both copies of every original cell bond. -/
def bondShiftMomentSum (U : Rect) (n : ℕ) (b : ℝ)
    (f : JoinedVertex U → ℝ) : ℝ :=
  ∑ z : Bool × Edge U, edgeWeight U z.2 *
    (shift b (f (copyVertex U z.1 (rightEndpoint U z.2))) ^ (n - 1) +
      shift b (f (copyVertex U z.1 (leftEndpoint U z.2))) ^ (n - 1)) ^ 2

/-- Source pairing in the normalization in which the symmetric generator
pairing controls `2 * bondHalfPowerSum`. -/
def bondDerivativeSource (U : Rect) (n : ℕ) (b : ℝ)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ) : ℝ :=
  ∑ z : Bool × Edge U, edgeWeight U z.2 *
    (phiDeriv n b (f (copyVertex U z.1 (rightEndpoint U z.2))) -
      phiDeriv n b (f (copyVertex U z.1 (leftEndpoint U z.2)))) * B z

lemma bondHalfPowerSum_nonneg (U : Rect) (n : ℕ) (b : ℝ)
    (f : JoinedVertex U → ℝ) : 0 ≤ bondHalfPowerSum U n b f := by
  unfold bondHalfPowerSum halfPowerIncrementSq
  apply Finset.sum_nonneg
  intro z _
  exact mul_nonneg (edgeWeight_pos U z.2).le (sq_nonneg _)

lemma bondShiftMomentSum_nonneg (U : Rect) (n : ℕ) (b : ℝ)
    (f : JoinedVertex U → ℝ) : 0 ≤ bondShiftMomentSum U n b f := by
  unfold bondShiftMomentSum
  apply Finset.sum_nonneg
  intro z _
  exact mul_nonneg (edgeWeight_pos U z.2).le (sq_nonneg _)

/-- Weighted Cauchy--Schwarz on the literal two-copy cell bonds. -/
lemma bond_halfPower_mul_shift_le_sqrt (U : Rect) (n : ℕ) {b : ℝ}
    (f : JoinedVertex U → ℝ) :
    (∑ z : Bool × Edge U, edgeWeight U z.2 *
      |shift b (f (copyVertex U z.1 (rightEndpoint U z.2))) ^ n -
        shift b (f (copyVertex U z.1 (leftEndpoint U z.2))) ^ n| *
      (shift b (f (copyVertex U z.1 (rightEndpoint U z.2))) ^ (n - 1) +
        shift b (f (copyVertex U z.1 (leftEndpoint U z.2))) ^ (n - 1))) ≤
      Real.sqrt (bondHalfPowerSum U n b f) *
        Real.sqrt (bondShiftMomentSum U n b f) := by
  let w : Bool × Edge U → ℝ := fun z => edgeWeight U z.2
  let D : Bool × Edge U → ℝ := fun z =>
    shift b (f (copyVertex U z.1 (rightEndpoint U z.2))) ^ n -
      shift b (f (copyVertex U z.1 (leftEndpoint U z.2))) ^ n
  let Q : Bool × Edge U → ℝ := fun z =>
    shift b (f (copyVertex U z.1 (rightEndpoint U z.2))) ^ (n - 1) +
      shift b (f (copyVertex U z.1 (leftEndpoint U z.2))) ^ (n - 1)
  have hw (z : Bool × Edge U) : 0 ≤ w z := (edgeWeight_pos U z.2).le
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun z : Bool × Edge U => Real.sqrt (w z) * |D z|)
    (fun z : Bool × Edge U => Real.sqrt (w z) * Q z)
  have hleft : (∑ z : Bool × Edge U, w z * |D z| * Q z) =
      ∑ z : Bool × Edge U,
        (Real.sqrt (w z) * |D z|) * (Real.sqrt (w z) * Q z) := by
    apply Finset.sum_congr rfl
    intro z _
    calc
      w z * |D z| * Q z = (Real.sqrt (w z) * Real.sqrt (w z)) * (|D z| * Q z) := by
        rw [Real.mul_self_sqrt (hw z)]
        ring
      _ = _ := by ring
  have hfirst : (∑ z : Bool × Edge U, (Real.sqrt (w z) * |D z|) ^ 2) =
      bondHalfPowerSum U n b f := by
    unfold bondHalfPowerSum halfPowerIncrementSq
    apply Finset.sum_congr rfl
    intro z _
    simp only [mul_pow, Real.sq_sqrt (hw z), sq_abs]
    rfl
  have hsecond : (∑ z : Bool × Edge U, (Real.sqrt (w z) * Q z) ^ 2) =
      bondShiftMomentSum U n b f := by
    unfold bondShiftMomentSum
    apply Finset.sum_congr rfl
    intro z _
    simp only [mul_pow, Real.sq_sqrt (hw z)]
    rfl
  change (∑ z : Bool × Edge U, w z * |D z| * Q z) ≤ _
  rw [hleft, ← hfirst, ← hsecond]
  exact hcs

/-- Absolute-value and Cauchy--Schwarz bound for the source pairing. The
constant `β` is a bound on the source on each actual oriented cell bond. -/
lemma bondDerivativeSource_le_sqrt (U : Rect) (n : ℕ) {b β : ℝ}
    (hb : 0 < b) (hβ : 0 ≤ β) (f : JoinedVertex U → ℝ)
    (B : Bool × Edge U → ℝ) (hB : ∀ z, |B z| ≤ β) :
    bondDerivativeSource U n b f B ≤
      4 * (n : ℝ) * β * Real.sqrt (bondHalfPowerSum U n b f) *
        Real.sqrt (bondShiftMomentSum U n b f) := by
  let D : Bool × Edge U → ℝ := fun z =>
    shift b (f (copyVertex U z.1 (rightEndpoint U z.2))) ^ n -
      shift b (f (copyVertex U z.1 (leftEndpoint U z.2))) ^ n
  let Q : Bool × Edge U → ℝ := fun z =>
    shift b (f (copyVertex U z.1 (rightEndpoint U z.2))) ^ (n - 1) +
      shift b (f (copyVertex U z.1 (leftEndpoint U z.2))) ^ (n - 1)
  have hQ (z : Bool × Edge U) : 0 ≤ Q z :=
    add_nonneg (pow_nonneg (shift_nonneg hb _) _) (pow_nonneg (shift_nonneg hb _) _)
  have hpoint (z : Bool × Edge U) :
      edgeWeight U z.2 *
        (phiDeriv n b (f (copyVertex U z.1 (rightEndpoint U z.2))) -
          phiDeriv n b (f (copyVertex U z.1 (leftEndpoint U z.2)))) * B z ≤
        4 * (n : ℝ) * β * (edgeWeight U z.2 * |D z| * Q z) := by
    let A := shift b (f (copyVertex U z.1 (rightEndpoint U z.2)))
    let C := shift b (f (copyVertex U z.1 (leftEndpoint U z.2)))
    have hder :
        phiDeriv n b (f (copyVertex U z.1 (rightEndpoint U z.2))) -
          phiDeriv n b (f (copyVertex U z.1 (leftEndpoint U z.2))) =
        (2 * n : ℝ) * (A ^ (2 * n - 1) - C ^ (2 * n - 1)) := by
      rw [phiDeriv_eq_shift n, phiDeriv_eq_shift n]
      ring
    have hscalar := abs_shift_pow_two_mul_sub_one_sub_le n
      (b := b)
      (s := f (copyVertex U z.1 (rightEndpoint U z.2)))
      (t := f (copyVertex U z.1 (leftEndpoint U z.2))) hb
    change |A ^ (2 * n - 1) - C ^ (2 * n - 1)| ≤ 2 * |D z| * Q z at hscalar
    calc
      _ ≤ |edgeWeight U z.2 *
          (phiDeriv n b (f (copyVertex U z.1 (rightEndpoint U z.2))) -
            phiDeriv n b (f (copyVertex U z.1 (leftEndpoint U z.2)))) * B z| :=
        le_abs_self _
      _ = edgeWeight U z.2 * ((2 * n : ℝ) *
          |A ^ (2 * n - 1) - C ^ (2 * n - 1)|) * |B z| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (edgeWeight_pos U z.2).le, hder,
          abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * n : ℝ))]
      _ ≤ edgeWeight U z.2 * ((2 * n : ℝ) * (2 * |D z| * Q z)) * β := by
        apply mul_le_mul _ (hB z) (abs_nonneg _)
        · exact mul_nonneg (edgeWeight_pos U z.2).le
            (mul_nonneg (by positivity)
              (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (hQ z)))
        · have hscalar' := mul_le_mul_of_nonneg_left hscalar
            (by positivity : (0 : ℝ) ≤ (2 * n : ℝ))
          exact mul_le_mul_of_nonneg_left hscalar' (edgeWeight_pos U z.2).le
      _ = _ := by ring
  calc
    bondDerivativeSource U n b f B ≤
        ∑ z : Bool × Edge U, 4 * (n : ℝ) * β *
          (edgeWeight U z.2 * |D z| * Q z) := by
      unfold bondDerivativeSource
      exact Finset.sum_le_sum (fun z _ => hpoint z)
    _ = 4 * (n : ℝ) * β * ∑ z : Bool × Edge U,
          edgeWeight U z.2 * |D z| * Q z := by
      rw [Finset.mul_sum]
    _ ≤ 4 * (n : ℝ) * β *
          (Real.sqrt (bondHalfPowerSum U n b f) *
            Real.sqrt (bondShiftMomentSum U n b f)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact bond_halfPower_mul_shift_le_sqrt U n f
    _ = _ := by ring

/-- Conditional source-absorption step on the actual two-copy cell. The
candidate `L` must still be identified with the paper's nonzero-stream joined
operator; this file does not make that identification. The hypotheses separate

* `hL`, `hrow`, `hcol`: the jump-rate and invariant-mass laws used by `qconv`;
* `hbond`: equality of its off-diagonal half-power form with the literal
  positive-bond sum, including duplicated boundary bonds;
* `hqjoin`: the Euler-source identity for that same `L`, in the displayed
  normalization.

No Sobolev estimate for `bondShiftMomentSum`, `qmax`, `qmom`, or a cell-scale
bound is assumed or concluded. -/
theorem bondHalfPowerSum_le_four_source_sq_mul_shiftMoment_of_generator
    (U : Rect) (n : ℕ) {b β : ℝ} (hb : 0 < b)
    (L : JoinedVertex U → JoinedVertex U → ℝ)
    (hL : ∀ x y, x ≠ y → 0 ≤ L x y)
    (hrow : ∀ x, ∑ y, L x y = 0)
    (hcol : ∀ y, ∑ x, joinedWeight U x * L x y = 0)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hbond : weightedHalfPowerSum n b (joinedWeight U) (offDiag L) f =
      2 * bondHalfPowerSum U n b f)
    (hqjoin :
      -∑ x, joinedWeight U x * phiDeriv n b (f x) * generatorIncrement L f x =
        bondDerivativeSource U n b f B) :
    bondHalfPowerSum U n b f ≤
      4 * (n : ℝ) ^ 2 * β ^ 2 * bondShiftMomentSum U n b f := by
  let z0 : Bool × Edge U :=
    (false, Sum.inl (⟨0, U.hm⟩, ⟨0, Nat.succ_pos U.n⟩))
  have hβ : 0 ≤ β := (abs_nonneg (B z0)).trans (hB z0)
  have hE := bondHalfPowerSum_nonneg U n b f
  have hQ := bondShiftMomentSum_nonneg U n b f
  have hbase := weightedHalfPowerSum_le_generatorPairing n hb
    (joinedWeight U) L (fun x => (joinedWeight_pos U x).le) hL hrow hcol f
  rw [hbond, hqjoin] at hbase
  have hsource := bondDerivativeSource_le_sqrt U n hb hβ f B hB
  have hsqrtE : Real.sqrt (bondHalfPowerSum U n b f) ^ 2 =
      bondHalfPowerSum U n b f := Real.sq_sqrt hE
  have hsqrtQ : Real.sqrt (bondShiftMomentSum U n b f) ^ 2 =
      bondShiftMomentSum U n b f := Real.sq_sqrt hQ
  have hyoung : 0 ≤
      bondHalfPowerSum U n b f + 4 * (n : ℝ) ^ 2 * β ^ 2 *
          bondShiftMomentSum U n b f -
        4 * (n : ℝ) * β * Real.sqrt (bondHalfPowerSum U n b f) *
          Real.sqrt (bondShiftMomentSum U n b f) := by
    have hid :
        (Real.sqrt (bondHalfPowerSum U n b f) -
          2 * (n : ℝ) * β * Real.sqrt (bondShiftMomentSum U n b f)) ^ 2 =
        bondHalfPowerSum U n b f + 4 * (n : ℝ) ^ 2 * β ^ 2 *
            bondShiftMomentSum U n b f -
          4 * (n : ℝ) * β * Real.sqrt (bondHalfPowerSum U n b f) *
            Real.sqrt (bondShiftMomentSum U n b f) := by
      calc
        _ = Real.sqrt (bondHalfPowerSum U n b f) ^ 2 +
            4 * (n : ℝ) ^ 2 * β ^ 2 *
              Real.sqrt (bondShiftMomentSum U n b f) ^ 2 -
            4 * (n : ℝ) * β * Real.sqrt (bondHalfPowerSum U n b f) *
              Real.sqrt (bondShiftMomentSum U n b f) := by ring
        _ = _ := by rw [hsqrtE, hsqrtQ]
    rw [← hid]
    exact sq_nonneg _
  nlinarith

#print axioms abs_shift_pow_two_mul_sub_one_sub_le
#print axioms bondDerivativeSource_le_sqrt
#print axioms bondHalfPowerSum_le_four_source_sq_mul_shiftMoment_of_generator

end

end SquareIce.CellGrid.Rect
