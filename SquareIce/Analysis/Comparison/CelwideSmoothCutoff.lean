import SquareIce.Analysis.Comparison.CelwideScalarCutoffMoments

/-!
# A cutoff with bounded first and second differences

The kinked plateau ramp used by `O3CelwideScalarCutoffMoments` has a uniform
first-difference bound, but its second differences are only `O(a⁻¹)`.  This
module constructs a replacement by averaging a padded copy of that ramp over
the centered window of radius `a`.  The padding preserves the two-layer zero
boundary.  The second-difference estimate is a telescoping calculation, not a
smoothness assumption.

The one-axis construction has first differences at most `1/a`, all second
differences at most `1/a²`, vanishes at distance at most two from either
endpoint, and equals one at distance at least `3*a+2`.  Its two-dimensional
product has the same first- and second-difference scales, including mixed
differences.  No probabilistic or energy assertion is made here.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory

namespace SquareIce.Analysis.O3CelwideSmoothCutoff

open SquareIce SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2StationaryComparison
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.Analysis.O3CelwideScalarTrial
open SquareIce.Analysis.O3CelwideScalarCutoffMoments

noncomputable section

/-- Padded one-axis ramp: `b` removes a further boundary layer before the
existing `plateauRamp` is evaluated. -/
def paddedAxisPlateauCutoff (L a b : ℕ) (z : ℤ) : ℝ :=
  if 0 ≤ z ∧ z ≤ (L : ℤ) then
    plateauRamp a (min z.toNat (L - z.toNat) - b) else 0

lemma paddedAxisPlateauCutoff_nonneg (L a b : ℕ) (z : ℤ) :
    0 ≤ paddedAxisPlateauCutoff L a b z := by
  unfold paddedAxisPlateauCutoff
  split_ifs
  · exact plateauRamp_nonneg _ _
  · exact le_rfl

lemma paddedAxisPlateauCutoff_le_one (L a b : ℕ) (z : ℤ) :
    paddedAxisPlateauCutoff L a b z ≤ 1 := by
  unfold paddedAxisPlateauCutoff
  split_ifs
  · exact plateauRamp_le_one _ _
  · exact zero_le_one

lemma abs_paddedAxisPlateauCutoff_succ_sub_le_nat {L a b i : ℕ} (ha : 0 < a)
    (hi : i < L) :
    |paddedAxisPlateauCutoff L a b (i + 1) -
      paddedAxisPlateauCutoff L a b i| ≤ (1 : ℝ) / a := by
  have hi0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
  have hi1 : (0 : ℤ) ≤ ((i + 1 : ℕ) : ℤ) := Int.natCast_nonneg (i + 1)
  have hiL : (i : ℤ) ≤ (L : ℤ) := by exact_mod_cast hi.le
  have hi1L : ((i + 1 : ℕ) : ℤ) ≤ (L : ℤ) := by exact_mod_cast hi
  unfold paddedAxisPlateauCutoff
  rw [if_pos ⟨hi1, hi1L⟩, if_pos ⟨hi0, hiL⟩]
  change |plateauRamp a (min (i + 1) (L - (i + 1)) - b) -
    plateauRamp a (min i (L - i) - b)| ≤ (1 : ℝ) / a
  apply abs_plateauRamp_sub_le_of_adjacent ha <;> omega

lemma abs_paddedAxisPlateauCutoff_succ_sub_le (L a b : ℕ) {z : ℤ}
    (ha : 0 < a) :
    |paddedAxisPlateauCutoff L a b (z + 1) -
      paddedAxisPlateauCutoff L a b z| ≤ (1 : ℝ) / a := by
  by_cases hcur : 0 ≤ z ∧ z ≤ (L : ℤ)
  · by_cases hnext : 0 ≤ z + 1 ∧ z + 1 ≤ (L : ℤ)
    · have hi : z.toNat < L := by omega
      have hn := abs_paddedAxisPlateauCutoff_succ_sub_le_nat
        (L := L) (a := a) (b := b) (i := z.toNat) ha hi
      have hz : z = (z.toNat : ℤ) := (Int.toNat_of_nonneg hcur.1).symm
      have hz1 : z + 1 = ((z.toNat + 1 : ℕ) : ℤ) := by omega
      rw [hz1]
      conv_lhs => rw [hz]
      exact hn
    · have hz : z = (L : ℤ) := by omega
      subst z
      simp [paddedAxisPlateauCutoff, plateauRamp_eq_zero_of_le_two]
  · by_cases hnext : 0 ≤ z + 1 ∧ z + 1 ≤ (L : ℤ)
    · have hz : z = -1 := by omega
      subst z
      simp [paddedAxisPlateauCutoff, plateauRamp_eq_zero_of_le_two]
    · rw [show paddedAxisPlateauCutoff L a b (z + 1) = 0 from if_neg hnext,
        show paddedAxisPlateauCutoff L a b z = 0 from if_neg hcur,
        sub_self, abs_zero]
      positivity

/-- Unnormalized centered window sum, indexed by `k = 0, …, 2*b`; the
corresponding spatial shifts are `-b, …, b`. -/
def axisWindowSum (b : ℕ) (g : ℤ → ℝ) (z : ℤ) : ℝ :=
  ∑ k ∈ Finset.range (2 * b + 1), g (z + (k : ℤ) - (b : ℤ))

/-- Centered discrete moving average. -/
def smoothAxis (b : ℕ) (g : ℤ → ℝ) (z : ℤ) : ℝ :=
  axisWindowSum b g z / ((2 * b + 1 : ℕ) : ℝ)

lemma smoothAxis_nonneg {g : ℤ → ℝ} (hg : ∀ z, 0 ≤ g z) (b : ℕ) (z : ℤ) :
    0 ≤ smoothAxis b g z := by
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun k _ => hg _

lemma smoothAxis_le_one {g : ℤ → ℝ} (hg : ∀ z, g z ≤ 1) (b : ℕ) (z : ℤ) :
    smoothAxis b g z ≤ 1 := by
  rw [smoothAxis, div_le_one (by positivity)]
  calc
    axisWindowSum b g z ≤ ∑ _k ∈ Finset.range (2 * b + 1), (1 : ℝ) := by
      exact Finset.sum_le_sum fun k _ => hg _
    _ = ((2 * b + 1 : ℕ) : ℝ) := by simp

/-- The forward difference of a window sum telescopes to its two endpoints. -/
lemma axisWindowSum_first_difference (b : ℕ) (g : ℤ → ℝ) (z : ℤ) :
    axisWindowSum b g (z + 1) - axisWindowSum b g z =
      g (z + (b : ℤ) + 1) - g (z - (b : ℤ)) := by
  unfold axisWindowSum
  rw [← Finset.sum_sub_distrib]
  let f : ℕ → ℝ := fun k => g (z + (k : ℤ) - (b : ℤ))
  have h := Finset.sum_range_sub f (2 * b + 1)
  have hshift (k : ℕ) :
      g (z + 1 + (k : ℤ) - (b : ℤ)) - g (z + (k : ℤ) - (b : ℤ)) =
        f (k + 1) - f k := by
    dsimp [f]
    congr 2
    all_goals ring
  simp_rw [hshift]
  rw [h]
  dsimp [f]
  congr 2
  all_goals ring

/-- Exact first-difference formula for the centered moving average. -/
lemma smoothAxis_first_difference (b : ℕ) (g : ℤ → ℝ) (z : ℤ) :
    smoothAxis b g (z + 1) - smoothAxis b g z =
      (g (z + (b : ℤ) + 1) - g (z - (b : ℤ))) / ((2 * b + 1 : ℕ) : ℝ) := by
  rw [smoothAxis, smoothAxis, ← sub_div, axisWindowSum_first_difference]

/-- A centered moving average inherits every Lipschitz bound. -/
lemma abs_smoothAxis_succ_sub_le (b : ℕ) {c : ℝ}
    {g : ℤ → ℝ} (hg : ∀ z, |g (z + 1) - g z| ≤ c) (z : ℤ) :
    |smoothAxis b g (z + 1) - smoothAxis b g z| ≤ c := by
  have hN : (0 : ℝ) < ((2 * b + 1 : ℕ) : ℝ) := by positivity
  have heq : smoothAxis b g (z + 1) - smoothAxis b g z =
      (∑ k ∈ Finset.range (2 * b + 1),
        (g (z + 1 + (k : ℤ) - (b : ℤ)) - g (z + (k : ℤ) - (b : ℤ)))) /
        ((2 * b + 1 : ℕ) : ℝ) := by
    rw [smoothAxis, smoothAxis, ← sub_div, Finset.sum_sub_distrib]
    rfl
  rw [heq, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  calc
    |∑ k ∈ Finset.range (2 * b + 1),
        (g (z + 1 + (k : ℤ) - (b : ℤ)) - g (z + (k : ℤ) - (b : ℤ)))| ≤
        ∑ k ∈ Finset.range (2 * b + 1),
          |g (z + 1 + (k : ℤ) - (b : ℤ)) - g (z + (k : ℤ) - (b : ℤ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (2 * b + 1), c := by
      apply Finset.sum_le_sum
      intro k _hk
      have h := hg (z + (k : ℤ) - (b : ℤ))
      rw [show z + 1 + (k : ℤ) - (b : ℤ) =
        (z + (k : ℤ) - (b : ℤ)) + 1 by ring]
      exact h
    _ = c * ((2 * b + 1 : ℕ) : ℝ) := by simp [mul_comm]

/-- Second forward difference on one axis. -/
def axisSecondDifference (g : ℤ → ℝ) (z : ℤ) : ℝ :=
  g (z + 2) - 2 * g (z + 1) + g z

/-- The second difference of a moving average is the difference of its two
endpoint first differences. -/
lemma smoothAxis_secondDifference (b : ℕ) (g : ℤ → ℝ) (z : ℤ) :
    axisSecondDifference (smoothAxis b g) z =
      ((g (z + (b : ℤ) + 2) - g (z + (b : ℤ) + 1)) -
        (g (z - (b : ℤ) + 1) - g (z - (b : ℤ)))) /
          ((2 * b + 1 : ℕ) : ℝ) := by
  unfold axisSecondDifference
  rw [show smoothAxis b g (z + 2) - 2 * smoothAxis b g (z + 1) + smoothAxis b g z =
      (smoothAxis b g (z + 2) - smoothAxis b g (z + 1)) -
        (smoothAxis b g (z + 1) - smoothAxis b g z) by ring]
  have h₁ : smoothAxis b g (z + 2) - smoothAxis b g (z + 1) =
      (g (z + 1 + (b : ℤ) + 1) - g (z + 1 - (b : ℤ))) /
        ((2 * b + 1 : ℕ) : ℝ) := by
    convert smoothAxis_first_difference b g (z + 1) using 1
    all_goals ring
  rw [h₁, smoothAxis_first_difference]
  ring_nf

/-- Quantitative second-difference bound, with the averaging length retained. -/
lemma abs_smoothAxis_secondDifference_le (b : ℕ) {c : ℝ}
    {g : ℤ → ℝ} (hg : ∀ z, |g (z + 1) - g z| ≤ c) (z : ℤ) :
    |axisSecondDifference (smoothAxis b g) z| ≤
      2 * c / ((2 * b + 1 : ℕ) : ℝ) := by
  have hN : (0 : ℝ) < ((2 * b + 1 : ℕ) : ℝ) := by positivity
  rw [smoothAxis_secondDifference, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  have h₁ : |g (z + (b : ℤ) + 2) - g (z + (b : ℤ) + 1)| ≤ c := by
    have h := hg (z + (b : ℤ) + 1)
    convert h using 1
    all_goals ring
  have h₂ : |g (z - (b : ℤ) + 1) - g (z - (b : ℤ))| ≤ c := hg _
  calc
    |(g (z + (b : ℤ) + 2) - g (z + (b : ℤ) + 1)) -
        (g (z - (b : ℤ) + 1) - g (z - (b : ℤ)))| ≤
        |g (z + (b : ℤ) + 2) - g (z + (b : ℤ) + 1)| +
          |g (z - (b : ℤ) + 1) - g (z - (b : ℤ))| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (g (z + (b : ℤ) + 2) - g (z + (b : ℤ) + 1))
          (-(g (z - (b : ℤ) + 1) - g (z - (b : ℤ))))
    _ ≤ c + c := add_le_add h₁ h₂
    _ = 2 * c / ((2 * b + 1 : ℕ) : ℝ) * ((2 * b + 1 : ℕ) : ℝ) := by
      field_simp
      ring

/-- Smooth the ramp padded by the same radius `a` as the averaging window. -/
def smoothPaddedAxisCutoff (L a : ℕ) (z : ℤ) : ℝ :=
  smoothAxis a (paddedAxisPlateauCutoff L a a) z

lemma smoothPaddedAxisCutoff_nonneg (L a : ℕ) (z : ℤ) :
    0 ≤ smoothPaddedAxisCutoff L a z :=
  smoothAxis_nonneg (paddedAxisPlateauCutoff_nonneg L a a) a z

lemma smoothPaddedAxisCutoff_le_one (L a : ℕ) (z : ℤ) :
    smoothPaddedAxisCutoff L a z ≤ 1 :=
  smoothAxis_le_one (paddedAxisPlateauCutoff_le_one L a a) a z

lemma abs_smoothPaddedAxisCutoff_succ_sub_le {L a : ℕ} (ha : 0 < a) (z : ℤ) :
    |smoothPaddedAxisCutoff L a (z + 1) - smoothPaddedAxisCutoff L a z| ≤
      (1 : ℝ) / a := by
  exact abs_smoothAxis_succ_sub_le a
    (fun z => abs_paddedAxisPlateauCutoff_succ_sub_le L a a ha (z := z)) z

/-- Exact second-difference budget with the `2*a+1` averaging length. -/
lemma abs_smoothPaddedAxisCutoff_secondDifference_le_precise {L a : ℕ}
    (ha : 0 < a) (z : ℤ) :
    |axisSecondDifference (smoothPaddedAxisCutoff L a) z| ≤
      2 / ((a : ℝ) * (2 * a + 1)) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have h := abs_smoothAxis_secondDifference_le (b := a) (c := (1 : ℝ) / a)
    (fun z => abs_paddedAxisPlateauCutoff_succ_sub_le L a a ha (z := z)) z
  calc
    |axisSecondDifference (smoothPaddedAxisCutoff L a) z| ≤
        2 * ((1 : ℝ) / a) / ((2 * a + 1 : ℕ) : ℝ) := h
    _ = 2 / ((a : ℝ) * (2 * a + 1)) := by
      push_cast
      field_simp

/-- The actual `O(a⁻²)` second-difference bound for the smooth axis cutoff. -/
lemma abs_smoothPaddedAxisCutoff_secondDifference_le {L a : ℕ}
    (ha : 0 < a) (z : ℤ) :
    |axisSecondDifference (smoothPaddedAxisCutoff L a) z| ≤
      1 / (a : ℝ) ^ 2 := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  calc
    _ ≤ 2 / ((a : ℝ) * (2 * a + 1)) :=
      abs_smoothPaddedAxisCutoff_secondDifference_le_precise ha z
    _ ≤ 1 / (a : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos haR (by positivity)) (sq_pos_of_pos haR)]
      nlinarith

lemma paddedAxisPlateauCutoff_eq_zero_of_near {L a b : ℕ} {z : ℤ}
    (hz : 0 ≤ z ∧ z ≤ (L : ℤ))
    (hd : min z.toNat (L - z.toNat) ≤ b + 2) :
    paddedAxisPlateauCutoff L a b z = 0 := by
  unfold paddedAxisPlateauCutoff
  rw [if_pos hz, plateauRamp_eq_zero_of_le_two (by omega)]

lemma paddedAxisPlateauCutoff_eq_one_of_interior {L a b : ℕ} (ha : 0 < a)
    {z : ℤ} (hz : 0 ≤ z ∧ z ≤ (L : ℤ))
    (hd : a + b + 2 ≤ min z.toNat (L - z.toNat)) :
    paddedAxisPlateauCutoff L a b z = 1 := by
  unfold paddedAxisPlateauCutoff
  rw [if_pos hz, plateauRamp_eq_one_of_large ha (by omega)]

/-- Centered smoothing retains the two-layer zero boundary. -/
lemma smoothPaddedAxisCutoff_eq_zero_of_near {L a i : ℕ}
    (_hi0 : 0 ≤ (i : ℤ)) (hiL : (i : ℤ) ≤ (L : ℤ))
    (hd : min i (L - i) ≤ 2) : smoothPaddedAxisCutoff L a i = 0 := by
  unfold smoothPaddedAxisCutoff smoothAxis
  have hsum : axisWindowSum a (paddedAxisPlateauCutoff L a a) (i : ℤ) = 0 := by
    unfold axisWindowSum
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k ≤ 2 * a := by
      have := Finset.mem_range.mp hk
      omega
    let y : ℤ := (i : ℤ) + (k : ℤ) - (a : ℤ)
    change paddedAxisPlateauCutoff L a a y = 0
    by_cases hy : 0 ≤ y ∧ y ≤ (L : ℤ)
    · apply paddedAxisPlateauCutoff_eq_zero_of_near hy
      have hiy : y = (i : ℤ) + (k : ℤ) - (a : ℤ) := rfl
      have hy' : y = (y.toNat : ℤ) := (Int.toNat_of_nonneg hy.1).symm
      have hi' : (i : ℤ) = ((i : ℕ) : ℤ) := rfl
      have hyx : y.toNat ≤ i + a := by omega
      have hyL : L - y.toNat ≤ L - i + a := by omega
      have hdist : min y.toNat (L - y.toNat) ≤ min i (L - i) + a := by
        rcases le_total i (L - i) with h | h
        · rw [min_eq_left h]
          exact (min_le_left _ _).trans (by omega)
        · rw [min_eq_right h]
          exact (min_le_right _ _).trans (by omega)
      omega
    · exact if_neg hy
  rw [hsum, zero_div]

/-- The plateau starts at distance `3*a+2`; both the padding and the other
half-window are accounted for in this literal index. -/
lemma smoothPaddedAxisCutoff_eq_one_of_interior {L a i : ℕ} (ha : 0 < a)
    (hi0 : 0 ≤ (i : ℤ)) (hiL : (i : ℤ) ≤ (L : ℤ))
    (hd : 3 * a + 2 ≤ min i (L - i)) : smoothPaddedAxisCutoff L a i = 1 := by
  unfold smoothPaddedAxisCutoff smoothAxis axisWindowSum
  have hterm (k : ℕ) (hk : k ∈ Finset.range (2 * a + 1)) :
      paddedAxisPlateauCutoff L a a ((i : ℤ) + (k : ℤ) - (a : ℤ)) = 1 := by
    have hk' : k ≤ 2 * a := by
      have := Finset.mem_range.mp hk
      omega
    let y : ℤ := (i : ℤ) + (k : ℤ) - (a : ℤ)
    change paddedAxisPlateauCutoff L a a y = 1
    have hiy : y = (i : ℤ) + (k : ℤ) - (a : ℤ) := rfl
    have hleft : 3 * a + 2 ≤ i := hd.trans (min_le_left _ _)
    have hright : 3 * a + 2 ≤ L - i := hd.trans (min_le_right _ _)
    have hy : 0 ≤ y ∧ y ≤ (L : ℤ) := by constructor <;> omega
    apply paddedAxisPlateauCutoff_eq_one_of_interior ha hy
    have hy' : y = (y.toNat : ℤ) := (Int.toNat_of_nonneg hy.1).symm
    have hxy : y.toNat ≤ i + a := by omega
    have hyx : i ≤ y.toNat + a := by omega
    have hxLy : L - y.toNat ≤ L - i + a := by omega
    have hLxy : L - i ≤ L - y.toNat + a := by omega
    have hdist : min i (L - i) ≤ min y.toNat (L - y.toNat) + a := by
      rcases le_total i (L - i) with hi | hi <;>
        rcases le_total y.toNat (L - y.toNat) with hyi | hyi
      · rw [min_eq_left hi, min_eq_left hyi]
        omega
      · rw [min_eq_left hi, min_eq_right hyi]
        omega
      · rw [min_eq_right hi, min_eq_left hyi]
        omega
      · rw [min_eq_right hi, min_eq_right hyi]
        omega
    omega
  rw [show (∑ k ∈ Finset.range (2 * a + 1),
      paddedAxisPlateauCutoff L a a ((i : ℤ) + (k : ℤ) - (a : ℤ))) =
      ∑ _k ∈ Finset.range (2 * a + 1), (1 : ℝ) from
    Finset.sum_congr rfl hterm]
  simp
  positivity

/-- Natural-index wrapper used by rectangular vertices. -/
lemma smoothPaddedAxisCutoff_eq_zero_of_near_nat {L a i : ℕ}
    (hiL : i ≤ L) (hd : min i (L - i) ≤ 2) :
    smoothPaddedAxisCutoff L a i = 0 :=
  smoothPaddedAxisCutoff_eq_zero_of_near (by positivity) (by exact_mod_cast hiL) hd

/-- The two-dimensional smooth rectangular cutoff. -/
def latticeSmoothCutoff (U : Rect) (a : ℕ) (z : Lattice) : ℝ :=
  smoothPaddedAxisCutoff U.m a z.1 * smoothPaddedAxisCutoff U.n a z.2

lemma latticeSmoothCutoff_nonneg (U : Rect) (a : ℕ) (z : Lattice) :
    0 ≤ latticeSmoothCutoff U a z :=
  mul_nonneg (smoothPaddedAxisCutoff_nonneg _ _ _)
    (smoothPaddedAxisCutoff_nonneg _ _ _)

lemma latticeSmoothCutoff_le_one (U : Rect) (a : ℕ) (z : Lattice) :
    latticeSmoothCutoff U a z ≤ 1 := by
  have h₁ := smoothPaddedAxisCutoff_nonneg U.m a z.1
  have h₂ := smoothPaddedAxisCutoff_le_one U.m a z.1
  have h₃ := smoothPaddedAxisCutoff_nonneg U.n a z.2
  have h₄ := smoothPaddedAxisCutoff_le_one U.n a z.2
  exact (mul_le_mul h₂ h₄ h₃ (by norm_num)).trans_eq (one_mul 1)

lemma abs_latticeSmoothCutoff_le_one (U : Rect) (a : ℕ) (z : Lattice) :
    |latticeSmoothCutoff U a z| ≤ 1 := by
  rw [abs_of_nonneg (latticeSmoothCutoff_nonneg U a z)]
  exact latticeSmoothCutoff_le_one U a z

/-- Uniform first-difference bound for the actual rectangular cutoff. -/
lemma abs_latticeSmoothCutoff_forwardDifference_le (U : Rect) {a : ℕ}
    (ha : 0 < a) (i : Fin 2) (z : Lattice) :
    |forwardDifference i (latticeSmoothCutoff U a) z| ≤ (1 : ℝ) / a := by
  have haR : (0 : ℝ) ≤ 1 / (a : ℝ) := by positivity
  fin_cases i
  · have hx := abs_smoothPaddedAxisCutoff_succ_sub_le (L := U.m) ha z.1
    have hy' : |smoothPaddedAxisCutoff U.n a z.2| ≤ 1 := by
      rw [abs_of_nonneg (smoothPaddedAxisCutoff_nonneg U.n a z.2)]
      exact smoothPaddedAxisCutoff_le_one U.n a z.2
    change |latticeSmoothCutoff U a (z + (1, 0)) - latticeSmoothCutoff U a z| ≤ _
    simp only [latticeSmoothCutoff, Prod.fst_add, Prod.snd_add]
    calc
      _ = |smoothPaddedAxisCutoff U.m a (z.1 + 1) -
          smoothPaddedAxisCutoff U.m a z.1| *
          |smoothPaddedAxisCutoff U.n a z.2| := by
        rw [show smoothPaddedAxisCutoff U.m a (z.1 + 1) *
            smoothPaddedAxisCutoff U.n a (z.2 + 0) -
            smoothPaddedAxisCutoff U.m a z.1 * smoothPaddedAxisCutoff U.n a z.2 =
          (smoothPaddedAxisCutoff U.m a (z.1 + 1) -
            smoothPaddedAxisCutoff U.m a z.1) * smoothPaddedAxisCutoff U.n a z.2 by
          simp; ring, abs_mul]
      _ ≤ (1 / (a : ℝ)) * 1 := mul_le_mul hx hy' (abs_nonneg _) haR
      _ = _ := by ring
  · have hy := abs_smoothPaddedAxisCutoff_succ_sub_le (L := U.n) ha z.2
    have hx' : |smoothPaddedAxisCutoff U.m a z.1| ≤ 1 := by
      rw [abs_of_nonneg (smoothPaddedAxisCutoff_nonneg U.m a z.1)]
      exact smoothPaddedAxisCutoff_le_one U.m a z.1
    change |latticeSmoothCutoff U a (z + (0, 1)) - latticeSmoothCutoff U a z| ≤ _
    simp only [latticeSmoothCutoff, Prod.fst_add, Prod.snd_add]
    calc
      _ = |smoothPaddedAxisCutoff U.m a z.1| *
          |smoothPaddedAxisCutoff U.n a (z.2 + 1) -
            smoothPaddedAxisCutoff U.n a z.2| := by
        rw [show smoothPaddedAxisCutoff U.m a (z.1 + 0) *
            smoothPaddedAxisCutoff U.n a (z.2 + 1) -
            smoothPaddedAxisCutoff U.m a z.1 * smoothPaddedAxisCutoff U.n a z.2 =
          smoothPaddedAxisCutoff U.m a z.1 *
            (smoothPaddedAxisCutoff U.n a (z.2 + 1) -
              smoothPaddedAxisCutoff U.n a z.2) by simp; ring, abs_mul]
      _ ≤ 1 * (1 / (a : ℝ)) := mul_le_mul hx' hy (abs_nonneg _) (by norm_num)
      _ = _ := by ring

/-- Forward second difference, with both native coordinate directions kept. -/
def latticeSecondDifference (i j : Fin 2) (χ : Lattice → ℝ) (z : Lattice) : ℝ :=
  χ (z + step i + step j) - χ (z + step i) - χ (z + step j) + χ z

lemma norm_add_three_le {V : Type*} [NormedAddCommGroup V] (x y z : V) :
    ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
  calc
    ‖x + y + z‖ ≤ ‖x + y‖ + ‖z‖ := norm_add_le _ _
    _ ≤ (‖x‖ + ‖y‖) + ‖z‖ := add_le_add (norm_add_le _ _) le_rfl

lemma norm_add_four_le {V : Type*} [NormedAddCommGroup V] (x y z w : V) :
    ‖x + y + z + w‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ := by
  calc
    ‖x + y + z + w‖ ≤ ‖x + y + z‖ + ‖w‖ := norm_add_le _ _
    _ ≤ (‖x‖ + ‖y‖ + ‖z‖) + ‖w‖ := add_le_add (norm_add_three_le _ _ _) le_rfl

/-- Second forward difference of an augmented spatial `Lp` observable, in
 exactly the nested `differenceLp` form used by the resolvent estimates. -/
def spatialSecondDifferenceLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (D : StationaryModel) (u : Lp ℂ p (law D)) (i j : Fin 2) (z : Lattice) :
    Lp ℂ p (law D) :=
  spatialLp D (differenceLp D p (step j) (differenceLp D p (step i) u)) z

/-- The four-term second product rule for the cutoff potential.  The first
coefficient multiplies the genuine second resolvent difference, the two middle
coefficients are the cutoff differences at `z+step i` and `z+step j`, and the
last coefficient is the pure or mixed cutoff second difference. -/
def cutoffSecondDifferenceLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (D : StationaryModel) (χ : Lattice → ℝ) (u : Lp ℂ p (law D))
    (i j : Fin 2) (z : Lattice) : Lp ℂ p (law D) :=
  χ (z + step i + step j) • spatialSecondDifferenceLp D u i j z +
    (χ (z + step i + step j) - χ (z + step i)) •
      spatialLp D (differenceLp D p (step i) u) z +
    (χ (z + step i + step j) - χ (z + step j)) •
      spatialLp D (differenceLp D p (step j) u) z +
    latticeSecondDifference i j χ z • spatialLp D u z

/-- Exact identification with the second difference of the actual cutoff
spatial field.  No real-part projection or replacement field is involved. -/
theorem cutoffSecondDifferenceLp_eq_product {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (D : StationaryModel) (χ : Lattice → ℝ) (u : Lp ℂ p (law D))
    (i j : Fin 2) (z : Lattice) :
    cutoffSecondDifferenceLp D χ u i j z =
      χ (z + step i + step j) • spatialLp D u (z + step i + step j) -
      χ (z + step i) • spatialLp D u (z + step i) -
      χ (z + step j) • spatialLp D u (z + step j) +
      χ z • spatialLp D u z := by
  unfold cutoffSecondDifferenceLp spatialSecondDifferenceLp
  rw [← spatialLp_forwardDifference D (differenceLp D p (step i) u) z j]
  have hi (y : Lattice) : spatialLp D (differenceLp D p (step i) u) y =
      spatialLp D u (y + step i) - spatialLp D u y :=
    (spatialLp_forwardDifference D u y i).symm
  have hj : spatialLp D (differenceLp D p (step j) u) z =
      spatialLp D u (z + step j) - spatialLp D u z :=
    (spatialLp_forwardDifference D u z j).symm
  rw [hi, hi, hj]
  rw [show z + step j + step i = z + step i + step j by abel]
  simp only [latticeSecondDifference]
  module

lemma latticeSmoothCutoff_secondDifference_zero_zero (U : Rect) (a : ℕ)
    (z : Lattice) :
    latticeSecondDifference 0 0 (latticeSmoothCutoff U a) z =
      axisSecondDifference (smoothPaddedAxisCutoff U.m a) z.1 *
        smoothPaddedAxisCutoff U.n a z.2 := by
  simp only [latticeSecondDifference, latticeSmoothCutoff, axisSecondDifference,
    step_zero, Prod.fst_add, Prod.snd_add]
  ring

lemma latticeSmoothCutoff_secondDifference_zero_one (U : Rect) (a : ℕ)
    (z : Lattice) :
    latticeSecondDifference 0 1 (latticeSmoothCutoff U a) z =
      (smoothPaddedAxisCutoff U.m a (z.1 + 1) - smoothPaddedAxisCutoff U.m a z.1) *
        (smoothPaddedAxisCutoff U.n a (z.2 + 1) - smoothPaddedAxisCutoff U.n a z.2) := by
  simp only [latticeSecondDifference, latticeSmoothCutoff, step_zero, step_one,
    Prod.fst_add, Prod.snd_add]
  ring

lemma latticeSmoothCutoff_secondDifference_one_zero (U : Rect) (a : ℕ)
    (z : Lattice) :
    latticeSecondDifference 1 0 (latticeSmoothCutoff U a) z =
      (smoothPaddedAxisCutoff U.m a (z.1 + 1) - smoothPaddedAxisCutoff U.m a z.1) *
        (smoothPaddedAxisCutoff U.n a (z.2 + 1) - smoothPaddedAxisCutoff U.n a z.2) := by
  simp only [latticeSecondDifference, latticeSmoothCutoff, step_zero, step_one,
    Prod.fst_add, Prod.snd_add]
  ring

lemma latticeSmoothCutoff_secondDifference_one_one (U : Rect) (a : ℕ)
    (z : Lattice) :
    latticeSecondDifference 1 1 (latticeSmoothCutoff U a) z =
      smoothPaddedAxisCutoff U.m a z.1 *
        axisSecondDifference (smoothPaddedAxisCutoff U.n a) z.2 := by
  simp only [latticeSecondDifference, latticeSmoothCutoff, axisSecondDifference,
    step_one, Prod.fst_add, Prod.snd_add]
  ring

/-- Pure and mixed second differences of the rectangular cutoff are `O(a⁻²)`. -/
lemma abs_latticeSmoothCutoff_secondDifference_le (U : Rect) {a : ℕ}
    (ha : 0 < a) (i j : Fin 2) (z : Lattice) :
    |latticeSecondDifference i j (latticeSmoothCutoff U a) z| ≤
      1 / (a : ℝ) ^ 2 := by
  have hsmall : (0 : ℝ) ≤ 1 / (a : ℝ) := by positivity
  have hx : |smoothPaddedAxisCutoff U.m a (z.1 + 1) -
      smoothPaddedAxisCutoff U.m a z.1| ≤ 1 / (a : ℝ) :=
    abs_smoothPaddedAxisCutoff_succ_sub_le ha z.1
  have hy : |smoothPaddedAxisCutoff U.n a (z.2 + 1) -
      smoothPaddedAxisCutoff U.n a z.2| ≤ 1 / (a : ℝ) :=
    abs_smoothPaddedAxisCutoff_succ_sub_le ha z.2
  fin_cases i <;> fin_cases j
  · change |latticeSecondDifference (0 : Fin 2) (0 : Fin 2)
      (latticeSmoothCutoff U a) z| ≤ _
    rw [latticeSmoothCutoff_secondDifference_zero_zero, abs_mul]
    have hs := abs_smoothPaddedAxisCutoff_secondDifference_le (L := U.m) ha z.1
    have ht : |smoothPaddedAxisCutoff U.n a z.2| ≤ 1 := by
      rw [abs_of_nonneg (smoothPaddedAxisCutoff_nonneg U.n a z.2)]
      exact smoothPaddedAxisCutoff_le_one U.n a z.2
    calc
      _ ≤ (1 / (a : ℝ) ^ 2) * 1 :=
        mul_le_mul hs ht (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  · change |latticeSecondDifference (0 : Fin 2) (1 : Fin 2)
      (latticeSmoothCutoff U a) z| ≤ _
    rw [latticeSmoothCutoff_secondDifference_zero_one, abs_mul]
    calc
      _ ≤ (1 / (a : ℝ)) * (1 / (a : ℝ)) :=
        mul_le_mul hx hy (abs_nonneg _) hsmall
      _ = _ := by ring
  · change |latticeSecondDifference (1 : Fin 2) (0 : Fin 2)
      (latticeSmoothCutoff U a) z| ≤ _
    rw [latticeSmoothCutoff_secondDifference_one_zero, abs_mul]
    calc
      _ ≤ (1 / (a : ℝ)) * (1 / (a : ℝ)) :=
        mul_le_mul hx hy (abs_nonneg _) hsmall
      _ = _ := by ring
  · change |latticeSecondDifference (1 : Fin 2) (1 : Fin 2)
      (latticeSmoothCutoff U a) z| ≤ _
    rw [latticeSmoothCutoff_secondDifference_one_one, abs_mul]
    have hs := abs_smoothPaddedAxisCutoff_secondDifference_le (L := U.n) ha z.2
    have ht : |smoothPaddedAxisCutoff U.m a z.1| ≤ 1 := by
      rw [abs_of_nonneg (smoothPaddedAxisCutoff_nonneg U.m a z.1)]
      exact smoothPaddedAxisCutoff_le_one U.m a z.1
    calc
      _ ≤ 1 * (1 / (a : ℝ) ^ 2) :=
        mul_le_mul ht hs (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _

lemma latticeSmoothCutoff_boundary (U : Rect) (a : ℕ) :
    BoundaryZero U (restrictVertex U (latticeSmoothCutoff U a)) := by
  intro x hx
  rcases hx with hx | hx | hx | hx
  · have hz : smoothPaddedAxisCutoff U.m a (x.1.val : ℤ) = 0 :=
      smoothPaddedAxisCutoff_eq_zero_of_near_nat (by omega) (by simp [hx])
    simp [restrictVertex, latticeSmoothCutoff, hz]
  · have hz : smoothPaddedAxisCutoff U.m a (x.1.val : ℤ) = 0 :=
      smoothPaddedAxisCutoff_eq_zero_of_near_nat (by omega) (by omega)
    simp [restrictVertex, latticeSmoothCutoff, hz]
  · have hz : smoothPaddedAxisCutoff U.n a (x.2.val : ℤ) = 0 :=
      smoothPaddedAxisCutoff_eq_zero_of_near_nat (by omega) (by simp [hx])
    simp [restrictVertex, latticeSmoothCutoff, hz]
  · have hz : smoothPaddedAxisCutoff U.n a (x.2.val : ℤ) = 0 :=
      smoothPaddedAxisCutoff_eq_zero_of_near_nat (by omega) (by omega)
    simp [restrictVertex, latticeSmoothCutoff, hz]

lemma latticeSmoothCutoff_far (U : Rect) (a : ℕ) :
    AwayFromFarBoundary U (restrictVertex U (latticeSmoothCutoff U a)) := by
  intro x hx
  rcases hx with hx | hx
  · have hz : smoothPaddedAxisCutoff U.m a (x.1.val : ℤ) = 0 :=
      smoothPaddedAxisCutoff_eq_zero_of_near_nat (by omega) (by omega)
    simp [restrictVertex, latticeSmoothCutoff, hz]
  · have hz : smoothPaddedAxisCutoff U.n a (x.2.val : ℤ) = 0 :=
      smoothPaddedAxisCutoff_eq_zero_of_near_nat (by omega) (by omega)
    simp [restrictVertex, latticeSmoothCutoff, hz]

/-- Exact two-dimensional plateau statement on the native rectangular vertices. -/
lemma latticeSmoothCutoff_eq_one_of_interior (U : Rect) {a : ℕ} (ha : 0 < a)
    (x : Vertex U)
    (hx : 3 * a + 2 ≤ min x.1.val (U.m - x.1.val))
    (hy : 3 * a + 2 ≤ min x.2.val (U.n - x.2.val)) :
    restrictVertex U (latticeSmoothCutoff U a) x = 1 := by
  have hx' : smoothPaddedAxisCutoff U.m a (x.1.val : ℤ) = 1 :=
    smoothPaddedAxisCutoff_eq_one_of_interior ha (by positivity)
      (by exact_mod_cast (Nat.le_of_lt_succ x.1.isLt)) hx
  have hy' : smoothPaddedAxisCutoff U.n a (x.2.val : ℤ) = 1 :=
    smoothPaddedAxisCutoff_eq_one_of_interior ha (by positivity)
      (by exact_mod_cast (Nat.le_of_lt_succ x.2.isLt)) hy
  simp [restrictVertex, latticeSmoothCutoff, hx', hy']

/-- The second forward difference of the cutoff potential is controlled by
the second difference, the two first differences and the potential itself. -/
theorem norm_cutoffSecondDifferenceLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (D : StationaryModel) (u : Lp ℂ p (law D)) (U : Rect) {a : ℕ} (ha : 0 < a)
    (i j : Fin 2) (z : Lattice) :
    ‖cutoffSecondDifferenceLp D (latticeSmoothCutoff U a) u i j z‖ ≤
      ‖differenceLp D p (step j) (differenceLp D p (step i) u)‖ +
      ((1 : ℝ) / a) * (‖differenceLp D p (step i) u‖ + ‖differenceLp D p (step j) u‖) +
      ((1 : ℝ) / a ^ 2) * ‖u‖ := by
  have hχ := abs_latticeSmoothCutoff_le_one U a (z + step i + step j)
  have hi : |latticeSmoothCutoff U a (z + step i + step j) -
      latticeSmoothCutoff U a (z + step i)| ≤ 1 / (a : ℝ) :=
    abs_latticeSmoothCutoff_forwardDifference_le U ha j (z + step i)
  have hj : |latticeSmoothCutoff U a (z + step i + step j) -
      latticeSmoothCutoff U a (z + step j)| ≤ 1 / (a : ℝ) := by
    rw [show z + step i + step j = z + step j + step i by abel]
    exact abs_latticeSmoothCutoff_forwardDifference_le U ha i (z + step j)
  have hdd := abs_latticeSmoothCutoff_secondDifference_le U ha i j z
  unfold cutoffSecondDifferenceLp
  refine (norm_add_four_le _ _ _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, spatialSecondDifferenceLp, spatialLp_eq_translateLp,
    norm_translateLp, mul_add]
  have hχ' := mul_le_mul_of_nonneg_right hχ
    (norm_nonneg (differenceLp D p (step j) (differenceLp D p (step i) u)))
  have hi' := mul_le_mul_of_nonneg_right hi (norm_nonneg (differenceLp D p (step i) u))
  have hj' := mul_le_mul_of_nonneg_right hj (norm_nonneg (differenceLp D p (step j) u))
  have hdd' := mul_le_mul_of_nonneg_right hdd (norm_nonneg u)
  exact (add_le_add (add_le_add (add_le_add hχ' hi') hj') hdd').trans_eq (by ring)

private theorem norm_forwardDifference_eq_backwardDifference (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : Lattice) (u : Lp ℂ p (law D)) :
    ‖differenceLp D p z u‖ = ‖differenceLp D p (-z) u‖ := by
  have h : translateLp D p z (differenceLp D p (-z) u) = -differenceLp D p z u := by
    simp only [differenceLp, sub_apply, LinearIsometry.coe_toContinuousLinearMap,
      ContinuousLinearMap.id_apply, map_sub, ← translateLp_add, neg_add_cancel, translateLp_zero]
    abel
  rw [← norm_neg (differenceLp D p z u), ← h, norm_translateLp]

/-- Second-order `celslow` budget for the actual massive primal resolvent.
The outer stream difference is retained verbatim, while the smooth cutoff
contributes exactly two `1/a` cross terms and one `1/a²` potential term. -/
theorem norm_smooth_cutoffSecondDifference_comparisonV_le {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D))
    (q : Fin 2 → ℝ) (U : Rect) {a : ℕ} (ha : 0 < a)
    (i j : Fin 2) (z : Lattice) :
    let u := comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ)
    ‖cutoffSecondDifferenceLp D (latticeSmoothCutoff U a) u i j z‖ ≤
      (‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
          streamGradientMassUniformConstant p) *
        ‖differenceLp D p (step j) ψ‖ * (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖) +
      (2 / (a : ℝ)) *
        ((‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
          streamGradientMassUniformConstant p) * ‖ψ‖ *
            (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖)) +
      (1 / (a : ℝ) ^ 2) *
        ((8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ *
          (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖)) := by
  intro u
  have h₂ := (norm_secondDifference_comparison_le D p hp hμ ψ (q 0 : ℂ) (q 1 : ℂ) i
    (step j)).1
  have hi := norm_difference_comparisonV_le D p hp hμ ψ (q 0 : ℂ) (q 1 : ℂ) i
  have hj := norm_difference_comparisonV_le D p hp hμ ψ (q 0 : ℂ) (q 1 : ℂ) j
  have h₀ := norm_comparisonV_le D p hμ ψ (q 0 : ℂ) (q 1 : ℂ)
  refine (norm_cutoffSecondDifferenceLp_le D u U ha i j z).trans ?_
  have hsum := add_le_add (add_le_add h₂ (mul_le_mul_of_nonneg_left (add_le_add hi hj)
    (by positivity : 0 ≤ (1 : ℝ) / (a : ℝ)))) (mul_le_mul_of_nonneg_left h₀
      (by positivity : 0 ≤ (1 : ℝ) / (a : ℝ) ^ 2))
  exact hsum.trans_eq (by ring)

/-- The same second-difference bound for the curl potential. Both signs of
the first difference have the same stationary norm. -/
theorem norm_smooth_cutoffSecondDifference_comparisonW_le {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D))
    (v : Fin 2 → ℝ) (U : Rect) {a : ℕ} (ha : 0 < a)
    (i j : Fin 2) (z : Lattice) :
    let u := comparisonW D p μ ψ (v 0 : ℂ) (v 1 : ℂ)
    ‖cutoffSecondDifferenceLp D (latticeSmoothCutoff U a) u i j z‖ ≤
      (4 + ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
          streamGradientMassUniformConstant p) *
        ‖differenceLp D p (step j) ψ‖ * (‖(v 0 : ℂ)‖ + ‖(v 1 : ℂ)‖) +
      (2 / (a : ℝ)) *
        ((4 + ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
          streamGradientMassUniformConstant p) * ‖ψ‖ *
            (‖(v 0 : ℂ)‖ + ‖(v 1 : ℂ)‖)) +
      (1 / (a : ℝ) ^ 2) *
        (8 * Real.sqrt (Real.pi / μ) * ‖ψ‖ * (‖(v 0 : ℂ)‖ + ‖(v 1 : ℂ)‖)) := by
  intro u
  have h₂ := (norm_secondDifference_comparison_le D p hp hμ ψ (v 0 : ℂ) (v 1 : ℂ) i
    (step j)).2
  have hi := norm_difference_comparisonW_le D p hp hμ ψ (v 0 : ℂ) (v 1 : ℂ) i
  have hj := norm_difference_comparisonW_le D p hp hμ ψ (v 0 : ℂ) (v 1 : ℂ) j
  have h₀ := norm_comparisonW_le D p hμ ψ (v 0 : ℂ) (v 1 : ℂ)
  have he :
      ‖differenceLp D p (step j) (differenceLp D p (step i) u)‖ =
        ‖differenceLp D p (step j) (differenceLp D p (-step i) u)‖ := by
    rw [differenceLp_comm D p (step j) (step i), differenceLp_comm D p (step j) (-step i)]
    exact norm_forwardDifference_eq_backwardDifference D p (step i) _
  refine (norm_cutoffSecondDifferenceLp_le D u U ha i j z).trans ?_
  rw [he, norm_forwardDifference_eq_backwardDifference D p (step i) u,
    norm_forwardDifference_eq_backwardDifference D p (step j) u]
  have hsum := add_le_add (add_le_add h₂ (mul_le_mul_of_nonneg_left (add_le_add hi hj)
    (by positivity : 0 ≤ (1 : ℝ) / (a : ℝ)))) (mul_le_mul_of_nonneg_left h₀
      (by positivity : 0 ≤ (1 : ℝ) / (a : ℝ) ^ 2))
  exact hsum.trans_eq (by ring)

end

end SquareIce.Analysis.O3CelwideSmoothCutoff
