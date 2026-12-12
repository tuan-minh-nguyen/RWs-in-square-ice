import SquareIce.RaySpinka.Exploration.FiniteExploration

/-! Finite lattice diamonds and their relation to the square observation boxes. -/

namespace SquareIce.RaySpinka

open SquareIce
noncomputable section

/-- Lattice points of Manhattan radius at most `n`. -/
def diamond (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ
    (Finset.Icc (-(n : ℤ)) (n : ℤ))).filter fun z =>
      z.1.natAbs + z.2.natAbs ≤ n

lemma mem_diamond {n : ℕ} {z : ℤ × ℤ} :
    z ∈ diamond n ↔
      (-(n : ℤ) ≤ z.1 ∧ z.1 ≤ n ∧ -(n : ℤ) ≤ z.2 ∧ z.2 ≤ n) ∧
        z.1.natAbs + z.2.natAbs ≤ n := by
  simp [diamond, and_assoc]

lemma diamond_mono {m n : ℕ} (hmn : m ≤ n) : diamond m ⊆ diamond n := by
  intro z hz
  rw [mem_diamond] at hz ⊢
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, hz.2.trans (by omega)⟩

/-- Membership in a diamond is equivalent to its defining Manhattan-radius bound. -/
lemma mem_diamond_iff_radius {n : ℕ} {z : ℤ × ℤ} :
    z ∈ diamond n ↔ z.1.natAbs + z.2.natAbs ≤ n := by
  rw [mem_diamond]
  constructor
  · exact fun h => h.2
  · intro hr
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, hr⟩

/-- Manhattan distance to the origin, as a natural number. -/
def latticeRadius (z : ℤ × ℤ) : ℕ := z.1.natAbs + z.2.natAbs

lemma mem_diamond_iff_latticeRadius {n : ℕ} {z : ℤ × ℤ} :
    z ∈ diamond n ↔ latticeRadius z ≤ n := mem_diamond_iff_radius

/-- A centered closed square box is contained in a Manhattan diamond exactly
when its corner is contained. -/
lemma vertexBox_subset_diamond_iff (r n : ℕ) :
    vertexBox 0 r ⊆ diamond n ↔ 2 * r ≤ n := by
  constructor
  · intro hsub
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := by positivity
    have hz : (((r : ℤ), (r : ℤ)) : ℤ × ℤ) ∈ vertexBox 0 r := by
      simp only [vertexBox, Finset.mem_product, Finset.mem_Icc]
      norm_num
    have hm := hsub hz
    rw [mem_diamond_iff_latticeRadius] at hm
    simp only [latticeRadius, Int.natAbs_natCast] at hm
    omega
  · intro hr z hz
    rw [mem_diamond_iff_latticeRadius]
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc] at hz
    norm_num only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at hz
    have hx : z.1.natAbs ≤ r := by omega
    have hy : z.2.natAbs ≤ r := by omega
    simp only [latticeRadius]
    omega

/-- Adjacent lattice steps change Manhattan radius by exactly one. -/
lemma latticeRadius_adjacent {z w : ℤ × ℤ} (h : ColoringAdjacent z w) :
    latticeRadius w + 1 = latticeRadius z ∨
      latticeRadius z + 1 = latticeRadius w := by
  rcases z with ⟨x, y⟩
  rcases h with h | h | h | h
  · subst w
    simp only [latticeRadius, east]
    by_cases hx : 0 ≤ x
    · right
      omega
    · left
      omega
  · have hw : w = (x - 1, y) := by
      apply Prod.ext <;> simp [east, Prod.ext_iff] at h ⊢ <;> omega
    subst w
    simp only [latticeRadius, east]
    by_cases hx : 0 < x
    · left
      omega
    by_cases hx' : x < 0
    · right
      omega
    have hx0 : x = 0 := by omega
    subst x
    right
    omega
  · subst w
    simp only [latticeRadius, north]
    by_cases hy : 0 ≤ y
    · right
      omega
    · left
      omega
  · have hw : w = (x, y - 1) := by
      apply Prod.ext <;> simp [north, Prod.ext_iff] at h ⊢ <;> omega
    subst w
    simp only [latticeRadius, north]
    by_cases hy : 0 < y
    · left
      omega
    by_cases hy' : y < 0
    · right
      omega
    have hy0 : y = 0 := by omega
    subst y
    right
    omega

end

end SquareIce.RaySpinka
