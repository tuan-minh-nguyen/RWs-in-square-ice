import Mathlib.Algebra.BigOperators.Fin
import SquareIce.Components.Geometry.ZeroEvenModel

/-!
# Finite level-line costs

This file isolates the deterministic cost identity in DKKLM, Definition 20.1
and Lemma 20.4(iv).  At depth `2k+1` an odd vertex contributes a sign cost;
at depth `2k+2` the following even vertex repeats that cost.  Consequently an
even vertex of depth `2k` has height twice the sum of the first `k` costs.
The formula is also written relative to an earlier even vertex, which is the
form used when two root paths separate at their lowest common ancestor.

No component law, circuit estimate, full-plane limit, or branching-function
bound is assumed here.  `LevelLineCostPath` records only the local recurrences.
The final section checks the first two steps on an explicit full-plane
square-ice height.
-/

open scoped BigOperators
open Classical

namespace SquareIce
namespace LevelLine

/-- The local height/cost recurrences along a root path in the finite
level-line tree.  `spin k` is used at both depths `2k+1` and `2k+2`. -/
structure LevelLineCostPath where
  height : ℕ → ℤ
  spin : ℕ → ℤ
  root : height 0 = 0
  odd_step (k : ℕ) : height (2 * k + 1) - height (2 * k) = spin k
  even_step (k : ℕ) : height (2 * k + 2) - height (2 * k + 1) = spin k
  spin_pm (k : ℕ) : spin k = 1 ∨ spin k = -1

namespace LevelLineCostPath

variable (P : LevelLineCostPath)

/-- Sum of the odd-vertex costs strictly below depth `2k`. -/
def cumulativeCost (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, P.spin i

@[simp] lemma cumulativeCost_zero : P.cumulativeCost 0 = 0 := by
  simp [cumulativeCost]

lemma cumulativeCost_succ (k : ℕ) :
    P.cumulativeCost (k + 1) = P.cumulativeCost k + P.spin k := by
  simp [cumulativeCost, Finset.sum_range_succ]

/-- The exact height at an even tree vertex. -/
theorem height_even (k : ℕ) :
    P.height (2 * k) = 2 * P.cumulativeCost k := by
  induction k with
  | zero => simpa using P.root
  | succ k ih =>
      have hod := P.odd_step k
      have hev := P.even_step k
      rw [Nat.mul_succ, P.cumulativeCost_succ]
      calc
        P.height (2 * k + 2) =
            P.height (2 * k) +
              (P.height (2 * k + 1) - P.height (2 * k)) +
              (P.height (2 * k + 2) - P.height (2 * k + 1)) := by ring
        _ = 2 * (P.cumulativeCost k + P.spin k) := by
          rw [hod, hev, ih]
          ring

/-- The exact height at an odd tree vertex. -/
theorem height_odd (k : ℕ) :
    P.height (2 * k + 1) = 2 * P.cumulativeCost k + P.spin k := by
  have h := P.odd_step k
  rw [P.height_even k] at h
  linarith

/-- Only the costs below an earlier even vertex contribute to the subsequent
height increment.  This is the shared-ancestor form of the cost identity. -/
theorem height_even_sub_height_even {j k : ℕ} (hjk : j ≤ k) :
    P.height (2 * k) - P.height (2 * j) =
      2 * ∑ i ∈ Finset.Ico j k, P.spin i := by
  rw [P.height_even, P.height_even, Finset.sum_Ico_eq_sub _ hjk]
  simp only [cumulativeCost]
  ring

/-- Equivalent shifted-range form, convenient for a pair of paths which agree
on their first `j` costs. -/
theorem height_even_sub_height_even_shifted {j k : ℕ} (hjk : j ≤ k) :
    P.height (2 * k) - P.height (2 * j) =
      2 * ∑ t ∈ Finset.range (k - j), P.spin (j + t) := by
  rw [P.height_even_sub_height_even hjk, Finset.sum_Ico_eq_sum_range]

/-- If two paths share their costs through depth `2j`, every later even height
increment is determined by the displayed tail costs. -/
theorem height_even_sub_eq_of_eq_on_prefix
    {Q : LevelLineCostPath} {j k : ℕ} (hjk : j ≤ k)
    (hprefix : ∀ i < j, P.spin i = Q.spin i) :
    P.height (2 * k) - Q.height (2 * k) =
      2 * ∑ i ∈ Finset.Ico j k, (P.spin i - Q.spin i) := by
  have hprefix_sum : P.cumulativeCost j = Q.cumulativeCost j := by
    unfold cumulativeCost
    apply Finset.sum_congr rfl
    intro i hi
    exact hprefix i (Finset.mem_range.mp hi)
  have hAtj : P.height (2 * j) = Q.height (2 * j) := by
    rw [P.height_even, Q.height_even, hprefix_sum]
  have hsum : ∑ i ∈ Finset.Ico j k, (P.spin i - Q.spin i) =
      (∑ i ∈ Finset.Ico j k, P.spin i) - ∑ i ∈ Finset.Ico j k, Q.spin i :=
    Finset.sum_sub_distrib P.spin Q.spin
  calc
    P.height (2 * k) - Q.height (2 * k) =
        (P.height (2 * k) - P.height (2 * j)) -
          (Q.height (2 * k) - Q.height (2 * j)) := by
      rw [hAtj]
      ring
    _ = 2 * ∑ i ∈ Finset.Ico j k, (P.spin i - Q.spin i) := by
      rw [P.height_even_sub_height_even hjk,
        Q.height_even_sub_height_even hjk, hsum]
      ring


@[simp] lemma spin_sq (k : ℕ) : P.spin k ^ 2 = 1 := by
  rcases P.spin_pm k with h | h <;> simp [h]

lemma even_height (k : ℕ) : Even (P.height (2 * k)) := by
  rw [P.height_even]
  exact ⟨P.cumulativeCost k, by ring⟩

lemma odd_height (k : ℕ) : Odd (P.height (2 * k + 1)) := by
  rcases P.spin_pm k with h | h
  · exact ⟨P.cumulativeCost k, by rw [P.height_odd, h]⟩
  · exact ⟨P.cumulativeCost k - 1, by rw [P.height_odd, h]; ring⟩

end LevelLineCostPath

/-- Height obtained by repeating each prescribed cost at two consecutive
steps.  This constructor shows that the local recurrences are consistent for
arbitrary sign sequences. -/
def spinHeight (spin : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, spin (j / 2)

/-- The path generated by an arbitrary sequence of `±1` costs. -/
def ofSpin (spin : ℕ → ℤ) (hspin : ∀ k, spin k = 1 ∨ spin k = -1) :
    LevelLineCostPath where
  height := spinHeight spin
  spin := spin
  root := by simp [spinHeight]
  odd_step k := by
    unfold spinHeight
    rw [Finset.sum_range_succ]
    have hdiv : 2 * k / 2 = k := Nat.mul_div_right k (by norm_num)
    rw [hdiv]
    ring
  even_step k := by
    unfold spinHeight
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Finset.sum_range_succ]
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    ring
  spin_pm := hspin

/-- Integer representative of a Boolean symmetric sign. -/
def boolSpin (b : Bool) : ℤ := if b then 1 else -1

/-- A length-`k` Boolean sign vector, extended by `+1` after its end. -/
def extendedBoolSpin {k : ℕ} (ε : Fin k → Bool) (i : ℕ) : ℤ :=
  if h : i < k then boolSpin (ε ⟨i, h⟩) else 1

/-- The level-line path whose first `k` costs are independent fair signs on
the uniform Boolean product space. -/
def boolCostPath (k : ℕ) (ε : Fin k → Bool) : LevelLineCostPath :=
  ofSpin (extendedBoolSpin ε) (by
    intro i
    unfold extendedBoolSpin
    split
    · cases ε ⟨i, ‹_›⟩ <;> simp [boolSpin]
    · simp)

lemma boolCostPath_cumulativeCost (k : ℕ) (ε : Fin k → Bool) :
    (boolCostPath k ε).cumulativeCost k = ∑ i : Fin k, boolSpin (ε i) := by
  change (∑ i ∈ Finset.range k, extendedBoolSpin ε i) = ∑ i : Fin k, boolSpin (ε i)
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i < k := Finset.mem_range.mp hi
  simp [extendedBoolSpin, hik]

lemma cast_boolSpin (b : Bool) : (boolSpin b : ℝ) = ComponentSigns.spin b := by
  cases b <;> norm_num [boolSpin, ComponentSigns.spin]

lemma boolCostPath_height_even_cast (k : ℕ) (ε : Fin k → Bool) :
    ((boolCostPath k ε).height (2 * k) : ℝ) =
      2 * ComponentSigns.band Finset.univ (fun _ => 1) ε := by
  rw [LevelLineCostPath.height_even, boolCostPath_cumulativeCost]
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, cast_boolSpin]
  unfold ComponentSigns.band
  simp

/-- Exact conditional second moment at even depth, for the independent fair
costs in DKKLM Lemma 20.4(ii),(iv). -/
theorem expect_boolCostPath_height_even_sq (k : ℕ) :
    (𝔼 ε : Fin k → Bool, ((boolCostPath k ε).height (2 * k) : ℝ) ^ 2) =
      4 * k := by
  simp_rw [boolCostPath_height_even_cast, mul_pow]
  calc
    (𝔼 ε : Fin k → Bool,
        2 ^ 2 * (ComponentSigns.band Finset.univ (fun _ => 1) ε) ^ 2) =
        2 ^ 2 * (𝔼 ε : Fin k → Bool,
          (ComponentSigns.band Finset.univ (fun _ => 1) ε) ^ 2) := by
      rw [← Finset.mul_expect]
    _ = 4 * ComponentSigns.energy Finset.univ (fun _ : Fin k => (1 : ℝ)) := by
      rw [ComponentSigns.expect_band_sq]
      norm_num
    _ = 4 * k := by simp [ComponentSigns.energy]

lemma boolCostPath_cumulativeCost_prefix (k : ℕ) (ε : Fin (k + 1) → Bool) :
    (boolCostPath (k + 1) ε).cumulativeCost k =
      ∑ i : Fin k, boolSpin (ε i.castSucc) := by
  change (∑ i ∈ Finset.range k, extendedBoolSpin ε i) =
    ∑ i : Fin k, boolSpin (ε i.castSucc)
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i < k := Finset.mem_range.mp hi
  have hik' : i ≤ k := Nat.le_of_lt hik
  simp [extendedBoolSpin, hik, hik', Fin.castSucc]

/-- Coefficients `2,...,2,1` for the odd depth `2k+1`. -/
def oddCostCoeff (k : ℕ) (i : Fin (k + 1)) : ℝ :=
  if (i : ℕ) < k then 2 else 1

lemma extendedBoolSpin_last (k : ℕ) (ε : Fin (k + 1) → Bool) :
    extendedBoolSpin ε k = boolSpin (ε (Fin.last k)) := by
  simp [extendedBoolSpin, Fin.last]

lemma boolCostPath_height_odd_cast (k : ℕ) (ε : Fin (k + 1) → Bool) :
    ((boolCostPath (k + 1) ε).height (2 * k + 1) : ℝ) =
      ComponentSigns.band Finset.univ (oddCostCoeff k) ε := by
  rw [LevelLineCostPath.height_odd, boolCostPath_cumulativeCost_prefix]
  change ((2 * ∑ i : Fin k, boolSpin (ε i.castSucc) + extendedBoolSpin ε k : ℤ) : ℝ) = _
  rw [extendedBoolSpin_last]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum,
    cast_boolSpin]
  change 2 * ∑ i : Fin k, ComponentSigns.spin (ε i.castSucc) +
    ComponentSigns.spin (ε (Fin.last k)) =
      ∑ i, oddCostCoeff k i * ComponentSigns.spin (ε i)
  rw [Fin.sum_univ_castSucc (fun i => oddCostCoeff k i * ComponentSigns.spin (ε i))]
  rw [Finset.mul_sum]
  simp [oddCostCoeff, Fin.castSucc, Fin.last]

/-- Exact conditional second moment at odd depth: the unpaired last cost adds
one to the even-depth value. -/
theorem expect_boolCostPath_height_odd_sq (k : ℕ) :
    (𝔼 ε : Fin (k + 1) → Bool,
      ((boolCostPath (k + 1) ε).height (2 * k + 1) : ℝ) ^ 2) = 4 * k + 1 := by
  simp_rw [boolCostPath_height_odd_cast]
  rw [ComponentSigns.expect_band_sq]
  unfold ComponentSigns.energy
  rw [Fin.sum_univ_castSucc]
  simp [oddCostCoeff, Fin.castSucc, Fin.last]
  ring

/-- A common sign multiple of the already constructed diagonal square-ice
height. -/
def scaledDiagonalHeight (s : ℤ) (x : ℤ × ℤ) : ℤ := s * diagonalHeight x

@[simp] lemma scaledDiagonalHeight_zero (s : ℤ) : scaledDiagonalHeight s 0 = 0 := by
  simp [scaledDiagonalHeight, diagonalHeight]

lemma scaledDiagonalHeight_oneLipschitz {s : ℤ} (hs : s = 1 ∨ s = -1) :
    OneLipschitz (scaledDiagonalHeight s) := by
  intro x y hxy
  have h := diagonalHeight_oneLipschitz x y hxy
  have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  change |s * diagonalHeight x - s * diagonalHeight y| = 1
  rw [← mul_sub, abs_mul, h, hsabs, one_mul]

/-- A normalized explicit height, carrying its actual square-ice proof. -/
def normalizedScaledDiagonalHeight {s : ℤ} (hs : s = 1 ∨ s = -1) :
    NormalizedHeight :=
  ⟨scaledDiagonalHeight s, scaledDiagonalHeight_zero s,
    scaledDiagonalHeight_oneLipschitz hs⟩

/-- The straight east root path in the explicit diagonal height.  Its cost is
constantly `s`, and its height at depth `n` is `s*n`. -/
def scaledDiagonalCostPath {s : ℤ} (hs : s = 1 ∨ s = -1) : LevelLineCostPath where
  height n := scaledDiagonalHeight s ((n : ℤ), 0)
  spin _ := s
  root := by simp [scaledDiagonalHeight, diagonalHeight]
  odd_step k := by simp [scaledDiagonalHeight, diagonalHeight]; ring
  even_step k := by simp [scaledDiagonalHeight, diagonalHeight]; ring
  spin_pm _ := hs

/-- The first odd cost really is the opposite spin of the explicit height. -/
theorem spin_zero_eq_actual_oddSpin {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (scaledDiagonalCostPath hs).spin 0 =
      oddSpin (scaledDiagonalHeight s) (1, 0) := by
  rcases hs with rfl | rfl <;>
    simp [scaledDiagonalCostPath, oddSpin, scaledDiagonalHeight,
      diagonalHeight, signPow]

/-- The first two increments in the actual height are `(s,s)`, hence the
non-root even vertex at depth two has height `2*s`. -/
theorem actual_depth_one_and_two {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (scaledDiagonalCostPath hs).height 1 = s ∧
      (scaledDiagonalCostPath hs).height 2 = 2 * s := by
  constructor <;>
    simp [scaledDiagonalCostPath, scaledDiagonalHeight, diagonalHeight, mul_comm]

/-- The same depth-two value is obtained by the general cost formula. -/
theorem actual_depth_two_cost_identity {s : ℤ} (hs : s = 1 ∨ s = -1) :
    scaledDiagonalHeight s (2, 0) = 2 * (scaledDiagonalCostPath hs).cumulativeCost 1 := by
  have h := (scaledDiagonalCostPath hs).height_even 1
  norm_num at h ⊢
  exact h

end LevelLine
end SquareIce
