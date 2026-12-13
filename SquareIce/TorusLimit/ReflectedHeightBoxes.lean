import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import SquareIce.Height

/-!
# Gluing square-ice heights by reflection

We tile the plane with squares of side `m` in lattice units. We choose a height
independently in each square from a family with a common boundary and reflect
it in the directions for which the square index is odd. Unit increments hold
across seams. A periodic array with an even number of squares in each direction
produces a periodic height, and every interior value can be read back.
-/

namespace SquareIce.TorusLimit

/-- Position within an interval of length `m`, reflected on odd intervals. -/
def reflectedIndex (m x : ℤ) : ℤ :=
  if (x / m) % 2 = 0 then x % m else m - x % m

lemma reflectedIndex_mem {m : ℤ} (hm : 0 < m) (x : ℤ) :
    0 ≤ reflectedIndex m x ∧ reflectedIndex m x ≤ m := by
  have hr₀ := Int.emod_nonneg x (ne_of_gt hm)
  have hr₁ := Int.emod_lt_of_pos x hm
  unfold reflectedIndex
  split <;> omega

private lemma div_rem_add_one {m : ℤ} (hm : 0 < m) (x : ℤ) :
    (if x % m + 1 = m then
      (x + 1) / m = x / m + 1 ∧ (x + 1) % m = 0
    else
      (x + 1) / m = x / m ∧ (x + 1) % m = x % m + 1) := by
  have hr₀ := Int.emod_nonneg x (ne_of_gt hm)
  have hr₁ := Int.emod_lt_of_pos x hm
  have he := Int.emod_add_mul_ediv x m
  split
  · rename_i hr
    apply (Int.ediv_emod_unique hm).2
    refine ⟨?_, by omega, hm⟩
    rw [mul_add, mul_one]
    omega
  · apply (Int.ediv_emod_unique hm).2
    exact ⟨by omega, by omega, by omega⟩

private lemma abs_sub_reflected_line {m : ℤ} (hm : 0 < m)
    (f : ℤ → ℤ → ℤ)
    (hstep : ∀ i a : ℤ, 0 ≤ a → a < m → |f i (a + 1) - f i a| = 1)
    (hleft : ∀ i j : ℤ, f i 0 = f j 0)
    (hright : ∀ i j : ℤ, f i m = f j m) (x : ℤ) :
    |f ((x + 1) / m) (reflectedIndex m (x + 1)) -
      f (x / m) (reflectedIndex m x)| = 1 := by
  have hr₀ := Int.emod_nonneg x (ne_of_gt hm)
  have hr₁ := Int.emod_lt_of_pos x hm
  have hdiv := div_rem_add_one hm x
  by_cases hseam : x % m + 1 = m
  · rw [if_pos hseam] at hdiv
    rcases hdiv with ⟨hquot, hrem⟩
    unfold reflectedIndex
    rw [hquot, hrem]
    by_cases he : (x / m) % 2 = 0
    · have ho : (x / m + 1) % 2 ≠ 0 := by omega
      rw [if_pos he, if_neg ho, sub_zero, hright (x / m + 1) (x / m)]
      simpa only [hseam] using hstep (x / m) (x % m) hr₀ hr₁
    · have hn : (x / m + 1) % 2 = 0 := by omega
      rw [if_neg he, if_pos hn, hleft (x / m + 1) (x / m)]
      have hs : m - x % m = 0 + 1 := by omega
      rw [hs, abs_sub_comm]
      exact hstep _ 0 (by omega) hm
  · rw [if_neg hseam] at hdiv
    rcases hdiv with ⟨hquot, hrem⟩
    unfold reflectedIndex
    rw [hquot, hrem]
    by_cases he : (x / m) % 2 = 0
    · rw [if_pos he, if_pos he]
      exact hstep _ _ hr₀ hr₁
    · rw [if_neg he, if_neg he]
      have hs : m - x % m = (m - (x % m + 1)) + 1 := by omega
      rw [hs, abs_sub_comm]
      exact hstep _ _ (by omega) (by omega)

private lemma oneLipschitz_of_axis_steps (h : ℤ × ℤ → ℤ)
    (horizontal : ∀ x y : ℤ, |h (x + 1, y) - h (x, y)| = 1)
    (vertical : ∀ x y : ℤ, |h (x, y + 1) - h (x, y)| = 1) :
    OneLipschitz h := by
  intro z w hadj
  rcases hadj with hw | hz | hw | hz
  · subst w
    rcases z with ⟨x, y⟩
    rw [abs_sub_comm, Prod.mk_add_mk, add_zero]
    exact horizontal x y
  · subst z
    rcases w with ⟨x, y⟩
    rw [Prod.mk_add_mk, add_zero]
    exact horizontal x y
  · subst w
    rcases z with ⟨x, y⟩
    rw [abs_sub_comm, Prod.mk_add_mk, add_zero]
    exact vertical x y
  · subst z
    rcases w with ⟨x, y⟩
    rw [Prod.mk_add_mk, add_zero]
    exact vertical x y

/-- The height obtained by placing one reflected box at each pair of indices.
In `H i j a b`, the first two arguments identify the square and the last two
give the position in the box before reflection. -/
def reflectedBoxHeight (m : ℤ) (H : ℤ → ℤ → ℤ → ℤ → ℤ) (z : ℤ × ℤ) : ℤ :=
  H (z.1 / m) (z.2 / m) (reflectedIndex m z.1) (reflectedIndex m z.2)

/-- Common boundary values and unit increments in the boxes suffice for the
reflected height to have unit increments on the entire square lattice. -/
theorem reflectedBoxHeight_oneLipschitz {m : ℤ} (hm : 0 < m)
    (H : ℤ → ℤ → ℤ → ℤ → ℤ)
    (hx : ∀ i j a b : ℤ, 0 ≤ a → a < m → 0 ≤ b → b ≤ m →
      |H i j (a + 1) b - H i j a b| = 1)
    (hy : ∀ i j a b : ℤ, 0 ≤ a → a ≤ m → 0 ≤ b → b < m →
      |H i j a (b + 1) - H i j a b| = 1)
    (hboundary : ∀ i j a b : ℤ, 0 ≤ a → a ≤ m → 0 ≤ b → b ≤ m →
      a = 0 ∨ a = m ∨ b = 0 ∨ b = m → H i j a b = H 0 0 a b) :
    OneLipschitz (reflectedBoxHeight m H) := by
  have horizontal (x y : ℤ) :
      |reflectedBoxHeight m H (x + 1, y) - reflectedBoxHeight m H (x, y)| = 1 := by
    rcases reflectedIndex_mem hm y with ⟨hb₀, hb₁⟩
    apply abs_sub_reflected_line hm (fun i a => H i (y / m) a (reflectedIndex m y))
    · exact fun i a ha ha' => hx i _ a _ ha ha' hb₀ hb₁
    · intro i j
      rw [hboundary i _ 0 _ (by omega) hm.le hb₀ hb₁ (Or.inl rfl),
        hboundary j _ 0 _ (by omega) hm.le hb₀ hb₁ (Or.inl rfl)]
    · intro i j
      rw [hboundary i _ m _ hm.le le_rfl hb₀ hb₁ (Or.inr (Or.inl rfl)),
        hboundary j _ m _ hm.le le_rfl hb₀ hb₁ (Or.inr (Or.inl rfl))]
  have vertical (x y : ℤ) :
      |reflectedBoxHeight m H (x, y + 1) - reflectedBoxHeight m H (x, y)| = 1 := by
    rcases reflectedIndex_mem hm x with ⟨ha₀, ha₁⟩
    apply abs_sub_reflected_line hm (fun j b => H (x / m) j (reflectedIndex m x) b)
    · exact fun j b hb hb' => hy _ j _ b ha₀ ha₁ hb hb'
    · intro i j
      rw [hboundary _ i _ 0 ha₀ ha₁ (by omega) hm.le (Or.inr (Or.inr (Or.inl rfl))),
        hboundary _ j _ 0 ha₀ ha₁ (by omega) hm.le (Or.inr (Or.inr (Or.inl rfl)))]
    · intro i j
      rw [hboundary _ i _ m ha₀ ha₁ hm.le le_rfl (Or.inr (Or.inr (Or.inr rfl))),
        hboundary _ j _ m ha₀ ha₁ hm.le le_rfl (Or.inr (Or.inr (Or.inr rfl)))]
  exact oneLipschitz_of_axis_steps _ horizontal vertical

private lemma reflectedIndex_period {m : ℤ} (hm : 0 < m) (x q : ℤ) :
    reflectedIndex m (x + (2 * q) * m) = reflectedIndex m x := by
  unfold reflectedIndex
  rw [Int.add_mul_ediv_right _ _ (ne_of_gt hm), Int.add_mul_emod_self_right]
  have he : (x / m + 2 * q) % 2 = (x / m) % 2 := by omega
  rw [he]

/-- An even horizontal period of the array of boxes is a horizontal period
of the glued height after multiplying by the box side length. -/
theorem reflectedBoxHeight_horizontal_period {m : ℤ} (hm : 0 < m)
    (H : ℤ → ℤ → ℤ → ℤ → ℤ) (q : ℤ)
    (hp : ∀ i j a b, H (i + 2 * q) j a b = H i j a b) (x y : ℤ) :
    reflectedBoxHeight m H (x + (2 * q) * m, y) = reflectedBoxHeight m H (x, y) := by
  unfold reflectedBoxHeight
  simp only [Int.add_mul_ediv_right _ _ (ne_of_gt hm), reflectedIndex_period hm, hp]

/-- The corresponding vertical period of the glued height. -/
theorem reflectedBoxHeight_vertical_period {m : ℤ} (hm : 0 < m)
    (H : ℤ → ℤ → ℤ → ℤ → ℤ) (q : ℤ)
    (hp : ∀ i j a b, H i (j + 2 * q) a b = H i j a b) (x y : ℤ) :
    reflectedBoxHeight m H (x, y + (2 * q) * m) = reflectedBoxHeight m H (x, y) := by
  unfold reflectedBoxHeight
  simp only [Int.add_mul_ediv_right _ _ (ne_of_gt hm), reflectedIndex_period hm, hp]

/-- Lattice point where an interior position of a given interval is placed. -/
def reflectedBoxPosition (m i a : ℤ) : ℤ :=
  (if i % 2 = 0 then a else m - a) + i * m

private lemma reflectedBoxPosition_div_index {m : ℤ} (hm : 0 < m)
    (i : ℤ) {a : ℤ} (ha₀ : 0 < a) (ha₁ : a < m) :
    reflectedBoxPosition m i a / m = i ∧
      reflectedIndex m (reflectedBoxPosition m i a) = a := by
  let r := if i % 2 = 0 then a else m - a
  have hr₀ : 0 ≤ r := by dsimp [r]; split <;> omega
  have hr₁ : r < m := by dsimp [r]; split <;> omega
  have hpos : reflectedBoxPosition m i a = r + m * i := by
    simp [reflectedBoxPosition, r, mul_comm]
  obtain ⟨hdiv, hrem⟩ := (Int.ediv_emod_unique hm).2 ⟨hpos.symm, hr₀, hr₁⟩
  refine ⟨hdiv, ?_⟩
  unfold reflectedIndex
  rw [hdiv, hrem]
  dsimp [r]
  split <;> simp_all

/-- The glued height recovers each chosen box at all of its interior points.
The boundary was fixed before gluing. -/
theorem reflectedBoxHeight_at_interior {m : ℤ} (hm : 0 < m)
    (H : ℤ → ℤ → ℤ → ℤ → ℤ) (i j : ℤ) {a b : ℤ}
    (ha₀ : 0 < a) (ha₁ : a < m) (hb₀ : 0 < b) (hb₁ : b < m) :
    reflectedBoxHeight m H (reflectedBoxPosition m i a, reflectedBoxPosition m j b) =
      H i j a b := by
  obtain ⟨hi, ha⟩ := reflectedBoxPosition_div_index hm i ha₀ ha₁
  obtain ⟨hj, hb⟩ := reflectedBoxPosition_div_index hm j hb₀ hb₁
  simp only [reflectedBoxHeight, hi, ha, hj, hb]

/-- The interior position belongs to its interval in the reflected array. -/
theorem reflectedBoxPosition_bounds {m : ℤ} (i : ℤ) {a : ℤ}
    (ha₀ : 0 < a) (ha₁ : a < m) :
    i * m < reflectedBoxPosition m i a ∧
      reflectedBoxPosition m i a < (i + 1) * m := by
  unfold reflectedBoxPosition
  rw [add_mul, one_mul]
  split <;> omega

private def paddedPeriodicIndex (m k x : ℤ) : ℤ :=
  let r := x % (m + 2 * k)
  if r < m then r else (r - m) % 2

private lemma abs_sub_padded_line {m k : ℤ} (hm : 1 < m) (hk : 0 ≤ k)
    (f : ℤ → ℤ) (hstep : ∀ a, |f (a + 1) - f a| = 1)
    (hperiod : f m = f 0) (x : ℤ) :
    |f (paddedPeriodicIndex m k (x + 1)) - f (paddedPeriodicIndex m k x)| = 1 := by
  have hp : 0 < m + 2 * k := by omega
  let r := x % (m + 2 * k)
  have hr : r < m + 2 * k := Int.emod_lt_of_pos x hp
  have hdiv := div_rem_add_one hp x
  change (if r + 1 = m + 2 * k then _ else _) at hdiv
  change |f (paddedPeriodicIndex m k (x + 1)) - f (if r < m then r else (r - m) % 2)| = 1
  unfold paddedPeriodicIndex
  by_cases hwrap : r + 1 = m + 2 * k
  · rw [if_pos hwrap] at hdiv
    rw [hdiv.2, if_pos (by omega : (0 : ℤ) < m)]
    by_cases hinside : r < m
    · rw [if_pos hinside]
      have he : r + 1 = m := by omega
      simpa only [he, hperiod] using hstep r
    · rw [if_neg hinside, show (r - m) % 2 = 1 by omega, abs_sub_comm]
      exact hstep 0
  · rw [if_neg hwrap] at hdiv
    rw [hdiv.2]
    change |f (if r + 1 < m then r + 1 else (r + 1 - m) % 2) -
      f (if r < m then r else (r - m) % 2)| = 1
    by_cases hbefore : r + 1 < m
    · rw [if_pos hbefore, if_pos (by omega : r < m)]
      exact hstep r
    by_cases hinside : r < m
    · have he : r + 1 = m := by omega
      rw [if_neg hbefore, if_pos hinside, he, sub_self, Int.zero_emod]
      simpa only [he, hperiod] using hstep r
    · rw [if_neg hbefore, if_neg hinside]
      by_cases he : (r - m) % 2 = 0
      · rw [he, show (r + 1 - m) % 2 = 1 by omega]
        exact hstep 0
      · rw [show (r - m) % 2 = 1 by omega, show (r + 1 - m) % 2 = 0 by omega,
          abs_sub_comm]
        exact hstep 0

/-- Extend a height of period `m` to period `m + 2*k` in both directions.
Each added strip alternates between the first two positions of the original
period, so it reconnects to the original period after an even number of steps. -/
def paddedPeriodicHeight (m k : ℤ) (h : ℤ × ℤ → ℤ) (z : ℤ × ℤ) : ℤ :=
  h (paddedPeriodicIndex m k z.1, paddedPeriodicIndex m k z.2)

private lemma paddedPeriodicIndex_add_period (m k x : ℤ) :
    paddedPeriodicIndex m k (x + (m + 2 * k)) = paddedPeriodicIndex m k x := by
  unfold paddedPeriodicIndex
  rw [Int.add_emod_right]

/-- The horizontal period of the enlarged height. -/
theorem paddedPeriodicHeight_horizontal_period (m k : ℤ) (h : ℤ × ℤ → ℤ) (x y : ℤ) :
    paddedPeriodicHeight m k h (x + (m + 2 * k), y) =
      paddedPeriodicHeight m k h (x, y) := by
  simp only [paddedPeriodicHeight, paddedPeriodicIndex_add_period]

/-- The vertical period of the enlarged height. -/
theorem paddedPeriodicHeight_vertical_period (m k : ℤ) (h : ℤ × ℤ → ℤ) (x y : ℤ) :
    paddedPeriodicHeight m k h (x, y + (m + 2 * k)) =
      paddedPeriodicHeight m k h (x, y) := by
  simp only [paddedPeriodicHeight, paddedPeriodicIndex_add_period]

/-- No height in the original period is changed by adding the even strips. -/
theorem paddedPeriodicHeight_eq_on_square {m k : ℤ} (hk : 0 ≤ k)
    (h : ℤ × ℤ → ℤ) {x y : ℤ} (hx₀ : 0 ≤ x) (hx₁ : x < m)
    (hy₀ : 0 ≤ y) (hy₁ : y < m) :
    paddedPeriodicHeight m k h (x, y) = h (x, y) := by
  unfold paddedPeriodicHeight paddedPeriodicIndex
  rw [Int.emod_eq_of_lt hx₀ (by omega : x < m + 2 * k), if_pos hx₁,
    Int.emod_eq_of_lt hy₀ (by omega : y < m + 2 * k), if_pos hy₁]

/-- Extending a periodic height by even strips preserves unit increments. -/
theorem paddedPeriodicHeight_oneLipschitz {m k : ℤ} (hm : 1 < m) (hk : 0 ≤ k)
    (h : ℤ × ℤ → ℤ) (hh : OneLipschitz h)
    (horizontal : ∀ x y, h (x + m, y) = h (x, y))
    (vertical : ∀ x y, h (x, y + m) = h (x, y)) :
    OneLipschitz (paddedPeriodicHeight m k h) := by
  apply oneLipschitz_of_axis_steps
  · intro x y
    apply abs_sub_padded_line hm hk (fun a => h (a, paddedPeriodicIndex m k y))
    · intro a
      apply hh
      right
      left
      simp
    · simpa only [zero_add] using horizontal 0 (paddedPeriodicIndex m k y)
  · intro x y
    apply abs_sub_padded_line hm hk (fun b => h (paddedPeriodicIndex m k x, b))
    · intro b
      apply hh
      right
      right
      right
      simp
    · simpa only [zero_add] using vertical (paddedPeriodicIndex m k x) 0

end SquareIce.TorusLimit
