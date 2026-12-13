import SquareIce.Components.Geometry.AgreementComponents
import PicksTheorem.Defs

/-! # Geometry of intersecting even and odd diagonals -/

namespace SquareIce

/-- Coordinate form of a diagonal step. -/
lemma diagonalAdjacent_iff_coords {u v : ℤ × ℤ} :
    DiagonalAdjacent u v ↔
      (v.1 = u.1 + 1 ∧ v.2 = u.2 + 1) ∨
      (v.1 = u.1 - 1 ∧ v.2 = u.2 - 1) ∨
      (v.1 = u.1 + 1 ∧ v.2 = u.2 - 1) ∨
      (v.1 = u.1 - 1 ∧ v.2 = u.2 + 1) := by
  simp only [DiagonalAdjacent, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub]
  omega

/-- Coordinate form of an ordinary nearest-neighbour step. -/
lemma adjacent_iff_coords {u v : ℤ × ℤ} :
    Adjacent u v ↔
      (v.1 = u.1 + 1 ∧ v.2 = u.2) ∨
      (u.1 = v.1 + 1 ∧ u.2 = v.2) ∨
      (v.1 = u.1 ∧ v.2 = u.2 + 1) ∨
      (u.1 = v.1 ∧ u.2 = v.2 + 1) := by
  simp only [Adjacent, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  omega

/-- The other two corners of the unit square around an odd diagonal form the
other diagonal, with the same midpoint. -/
lemma common_neighbours_diagonal {v w u z : ℤ × ℤ}
    (hvw : DiagonalAdjacent v w)
    (huv : Adjacent u v) (huw : Adjacent u w)
    (hzv : Adjacent z v) (hzw : Adjacent z w) (hne : u ≠ z) :
    DiagonalAdjacent u z ∧ u + z = v + w := by
  have hdiff : v.1 ≠ w.1 ∧ v.2 ≠ w.2 := by
    rw [diagonalAdjacent_iff_coords] at hvw
    omega
  have corner {p : ℤ × ℤ} (hpv : Adjacent p v) (hpw : Adjacent p w) :
      p = (v.1, w.2) ∨ p = (w.1, v.2) := by
    have align {q : ℤ × ℤ} (h : Adjacent p q) : p.1 = q.1 ∨ p.2 = q.2 := by
      rw [adjacent_iff_coords] at h
      omega
    rcases align hpv with h | h <;> rcases align hpw with k | k
    · exact (hdiff.1 (h.symm.trans k)).elim
    · exact Or.inl (Prod.ext h k)
    · exact Or.inr (Prod.ext k h)
    · exact (hdiff.2 (h.symm.trans k)).elim
  have opp : DiagonalAdjacent (v.1, w.2) (w.1, v.2) := by
    rw [diagonalAdjacent_iff_coords] at hvw ⊢
    dsimp
    omega
  rcases corner huv huw with rfl | rfl <;> rcases corner hzv hzw with rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨opp, Prod.ext rfl (add_comm _ _)⟩
  · exact ⟨diagonalAdjacent_symm opp, Prod.ext (add_comm _ _) rfl⟩
  · exact (hne rfl).elim

/-- Two same-parity diagonals in a unit square with the same midpoint are the
same unoriented diagonal. -/
lemma eq_or_swap_of_diagonal_midpoint {u z u' z' : ℤ × ℤ}
    (huz : DiagonalAdjacent u z) (huz' : DiagonalAdjacent u' z')
    (hu : EvenFace u) (hu' : EvenFace u')
    (hmid : u + z = u' + z') :
    (u = u' ∧ z = z') ∨ (u = z' ∧ z = u') := by
  have align {a b c d : ℤ} (h : a + b = c + d)
      (hb : b = a + 1 ∨ b = a - 1) (hd : d = c + 1 ∨ d = c - 1) :
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by omega
  rw [diagonalAdjacent_iff_coords] at huz huz'
  have hx := align (a := u.1) (b := z.1) (c := u'.1) (d := z'.1)
    (congrArg Prod.fst hmid) (by omega) (by omega)
  have hy := align (a := u.2) (b := z.2) (c := u'.2) (d := z'.2)
    (congrArg Prod.snd hmid) (by omega) (by omega)
  obtain ⟨a, ha⟩ := hu
  obtain ⟨a', ha'⟩ := hu'
  rcases hx with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;> rcases hy with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
  · exact Or.inl ⟨Prod.ext hx hy, Prod.ext hx' hy'⟩
  · omega
  · omega
  · exact Or.inr ⟨Prod.ext hx hy, Prod.ext hx' hy'⟩

lemma eq_half_of_two_mul_eq_odd_source {s : ℝ} {m : ℤ}
    (hm : Odd m) (hs : s ∈ Set.Icc 0 1) (heq : 2 * s = (m : ℝ)) :
    s = 1 / 2 := by
  have hm0R : (0 : ℝ) ≤ (m : ℝ) := by rw [← heq]; linarith [hs.1]
  have hm2R : (m : ℝ) ≤ (2 : ℝ) := by rw [← heq]; linarith [hs.2]
  have hm0 : 0 ≤ m := by exact_mod_cast hm0R
  have hm2 : m ≤ 2 := by exact_mod_cast hm2R
  obtain ⟨k, hk⟩ := hm
  have hk0 : k = 0 := by omega
  subst k
  rw [hk] at heq
  norm_num at heq
  linarith

private lemma half_of_odd_difference {x y a : ℤ} {s : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ho : Odd (a - x))
    (hstep : y = x ∨ y = x + 2 ∨ y = x - 2)
    (h : (a : ℝ) = (1 - s) * x + s * y) : s = 1 / 2 := by
  rcases hstep with rfl | rfl | rfl
  · have he : a = y := by exact_mod_cast (show (a : ℝ) = y by linear_combination h)
    obtain ⟨k, hk⟩ := ho
    omega
  · apply eq_half_of_two_mul_eq_odd_source ho hs
    push_cast at h ⊢
    linear_combination -h
  · have ho' : Odd (x - a) := by
      obtain ⟨k, hk⟩ := ho
      exact ⟨-k - 1, by omega⟩
    apply eq_half_of_two_mul_eq_odd_source ho' hs
    push_cast at h ⊢
    linear_combination h

/-- The sum or difference of the two entries is constant on the second
diagonal. On the first diagonal, it changes by two in absolute value. -/
private lemma diagonal_parameter_eq_half {u z v w : ℤ × ℤ}
    (huz : DiagonalAdjacent u z) (hvw : DiagonalAdjacent v w)
    (ho : Odd (v.1 + v.2 - (u.1 + u.2))) {s t : ℝ} (hs : s ∈ Set.Icc 0 1)
    (hx : (1 - t) * v.1 + t * w.1 = (1 - s) * u.1 + s * z.1)
    (hy : (1 - t) * v.2 + t * w.2 = (1 - s) * u.2 + s * z.2) :
    s = 1 / 2 := by
  rw [diagonalAdjacent_iff_coords] at hvw huz
  have h : v.1 + v.2 = w.1 + w.2 ∨ v.1 - v.2 = w.1 - w.2 := by omega
  rcases h with h | h
  · have he : (v.1 : ℝ) + v.2 = w.1 + (w.2 : ℝ) := by exact_mod_cast h
    apply half_of_odd_difference (y := z.1 + z.2) hs ho (by omega)
    push_cast
    linear_combination hx + hy + t * he
  · have he : (v.1 : ℝ) - v.2 = w.1 - (w.2 : ℝ) := by exact_mod_cast h
    have ho' : Odd (v.1 - v.2 - (u.1 - u.2)) := by
      obtain ⟨k, hk⟩ := ho
      exact ⟨k - (v.2 - u.2), by omega⟩
    apply half_of_odd_difference (y := z.1 - z.2) hs ho' (by omega)
    push_cast
    linear_combination hx - hy + t * he

private lemma intersection_eq_midpoint_of_odd_difference {u z v w : ℤ × ℤ}
    (huz : DiagonalAdjacent u z) (hvw : DiagonalAdjacent v w)
    (ho : Odd (v.1 + v.2 - (u.1 + u.2))) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (Pick.toReal u) (Pick.toReal z) ∩
      segment ℝ (Pick.toReal v) (Pick.toReal w)) :
    p = (1 / 2 : ℝ) • Pick.toReal u + (1 / 2 : ℝ) • Pick.toReal z := by
  rw [segment_eq_image, segment_eq_image] at hp
  obtain ⟨⟨s, hs, rfl⟩, t, _, heq⟩ := hp
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  simp only [Pick.toReal, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hx hy
  rw [diagonal_parameter_eq_half huz hvw ho hs hx hy]
  norm_num

/-- A transverse odd diagonal meets the even diagonal at its real midpoint. -/
lemma TorusLimit.eq_real_midpoint_of_even_odd_segment_intersection {u z v w : ℤ × ℤ}
    (huz : DiagonalAdjacent u z) (hu : EvenFace u)
    (hvw : DiagonalAdjacent v w) (hv : OddFace v)
    {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (Pick.toReal u) (Pick.toReal z) ∩
      segment ℝ (Pick.toReal v) (Pick.toReal w)) :
    p = (1 / 2 : ℝ) • Pick.toReal u + (1 / 2 : ℝ) • Pick.toReal z := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  exact intersection_eq_midpoint_of_odd_difference huz hvw ⟨b - a, by omega⟩ hp

/-- Transverse intersection of an even and an odd unit diagonal is their common midpoint. -/
lemma even_odd_segment_intersection_eq_midpoint {u z v w : ℤ × ℤ}
    (huz : DiagonalAdjacent u z) (hu : EvenFace u)
    (hvw : DiagonalAdjacent v w) (hv : OddFace v)
    {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (Pick.toReal u) (Pick.toReal z) ∩
      segment ℝ (Pick.toReal v) (Pick.toReal w)) :
    u + z = v + w := by
  have he := TorusLimit.eq_real_midpoint_of_even_odd_segment_intersection huz hu hvw hv hp
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  have ho := intersection_eq_midpoint_of_odd_difference hvw huz
    ⟨a - b - 1, by omega⟩ (p := p) ⟨hp.2, hp.1⟩
  have hx := congrArg Prod.fst (he.symm.trans ho)
  have hy := congrArg Prod.snd (he.symm.trans ho)
  simp only [Pick.toReal, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hx hy
  have hfst : (u.1 : ℝ) + z.1 = (v.1 : ℝ) + w.1 := by
    linear_combination 2 * hx
  have hsnd : (u.2 : ℝ) + z.2 = (v.2 : ℝ) + w.2 := by
    linear_combination 2 * hy
  exact Prod.ext (by exact_mod_cast hfst) (by exact_mod_cast hsnd)

end SquareIce
