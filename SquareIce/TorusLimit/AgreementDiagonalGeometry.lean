import SquareIce.Components.AgreementComponents
import PicksTheorem.Defs

/-! # Geometry of intersecting even and odd diagonals -/

namespace SquareIce

set_option maxHeartbeats 2000000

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
  have hne' : ¬ (u.1 = z.1 ∧ u.2 = z.2) := by
    intro h
    exact hne (Prod.ext h.1 h.2)
  rw [diagonalAdjacent_iff_coords] at hvw
  rw [adjacent_iff_coords] at huv huw hzv hzw
  rcases hvw with ⟨hvw1, hvw2⟩ | ⟨hvw1, hvw2⟩ | ⟨hvw1, hvw2⟩ | ⟨hvw1, hvw2⟩ <;>
    rcases huv with ⟨huv1, huv2⟩ | ⟨huv1, huv2⟩ | ⟨huv1, huv2⟩ | ⟨huv1, huv2⟩ <;>
    rcases huw with ⟨huw1, huw2⟩ | ⟨huw1, huw2⟩ | ⟨huw1, huw2⟩ | ⟨huw1, huw2⟩ <;>
    rcases hzv with ⟨hzv1, hzv2⟩ | ⟨hzv1, hzv2⟩ | ⟨hzv1, hzv2⟩ | ⟨hzv1, hzv2⟩ <;>
    rcases hzw with ⟨hzw1, hzw2⟩ | ⟨hzw1, hzw2⟩ | ⟨hzw1, hzw2⟩ | ⟨hzw1, hzw2⟩
  all_goals
    have hd : DiagonalAdjacent u z := by
      rw [diagonalAdjacent_iff_coords]
      omega
    refine ⟨hd, ?_⟩
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

/-- Two same-parity diagonals in a unit square with the same midpoint are the
same unoriented diagonal. -/
lemma eq_or_swap_of_diagonal_midpoint {u z u' z' : ℤ × ℤ}
    (huz : DiagonalAdjacent u z) (huz' : DiagonalAdjacent u' z')
    (hu : EvenFace u) (hu' : EvenFace u')
    (hmid : u + z = u' + z') :
    (u = u' ∧ z = z') ∨ (u = z' ∧ z = u') := by
  rw [diagonalAdjacent_iff_coords] at huz huz'
  obtain ⟨a, ha⟩ := hu
  obtain ⟨a', ha'⟩ := hu'
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hmid
  rcases hmid with ⟨hmid1, hmid2⟩
  have hu1 : u.1 = u'.1 ∧ u.2 = u'.2 ∨ u.1 = z'.1 ∧ u.2 = z'.2 := by
    omega
  have hz1 : z.1 = z'.1 ∧ z.2 = z'.2 ∨ z.1 = u'.1 ∧ z.2 = u'.2 := by
    omega
  rcases hu1 with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;>
    rcases hz1 with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
  · exact Or.inl ⟨Prod.ext hu1 hu2, Prod.ext hz1 hz2⟩
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr ⟨Prod.ext hu1 hu2, Prod.ext hz1 hz2⟩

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

/-- Transverse intersection of an even and an odd unit diagonal is their common midpoint. -/
lemma even_odd_segment_intersection_eq_midpoint {u z v w : ℤ × ℤ}
    (huz : DiagonalAdjacent u z) (hu : EvenFace u)
    (hvw : DiagonalAdjacent v w) (hv : OddFace v)
    {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (Pick.toReal u) (Pick.toReal z) ∩
      segment ℝ (Pick.toReal v) (Pick.toReal w)) :
    u + z = v + w := by
  rw [segment_eq_image, segment_eq_image] at hp
  obtain ⟨⟨s, hs, rfl⟩, t, ht, heq⟩ := hp
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  simp only [Pick.toReal, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hx hy
  rw [diagonalAdjacent_iff_coords] at huz hvw
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  have hos : Odd (v.1 + v.2 - (u.1 + u.2)) := ⟨b - a, by omega⟩
  have hos' : Odd (u.1 + u.2 - (v.1 + v.2)) := ⟨a - b - 1, by omega⟩
  have hod : Odd ((v.1 - v.2) - (u.1 - u.2)) :=
    ⟨b - a - (v.2 - u.2), by omega⟩
  have hod' : Odd ((u.1 - u.2) - (v.1 - v.2)) :=
    ⟨a - b - 1 + (v.2 - u.2), by omega⟩
  rcases huz with ⟨huz1, huz2⟩ | ⟨huz1, huz2⟩ | ⟨huz1, huz2⟩ | ⟨huz1, huz2⟩ <;>
    rcases hvw with ⟨hvw1, hvw2⟩ | ⟨hvw1, hvw2⟩ | ⟨hvw1, hvw2⟩ | ⟨hvw1, hvw2⟩
  all_goals
    have huz1R := congrArg (fun q : ℤ => (q : ℝ)) huz1
    have huz2R := congrArg (fun q : ℤ => (q : ℝ)) huz2
    have hvw1R := congrArg (fun q : ℤ => (q : ℝ)) hvw1
    have hvw2R := congrArg (fun q : ℤ => (q : ℝ)) hvw2
    push_cast at huz1R huz2R hvw1R hvw2R
    rw [huz1, hvw1] at hx
    rw [huz2, hvw2] at hy
    push_cast at hx hy
    first
    | (exfalso
       first
       | (have hinvR : (v.1 : ℝ) - (v.2 : ℝ) = (u.1 : ℝ) - (u.2 : ℝ) := by
             nlinarith
          have hinv : v.1 - v.2 = u.1 - u.2 := by exact_mod_cast hinvR
          omega)
       | (have hinvR : (v.1 : ℝ) + (v.2 : ℝ) = (u.1 : ℝ) + (u.2 : ℝ) := by
             nlinarith
          have hinv : v.1 + v.2 = u.1 + u.2 := by exact_mod_cast hinvR
          omega))
    | (have hsHalf : s = 1 / 2 := by
          first
          | exact eq_half_of_two_mul_eq_odd_source hos hs (by push_cast; nlinarith :
              2 * s = ((v.1 + v.2 - (u.1 + u.2) : ℤ) : ℝ))
          | exact eq_half_of_two_mul_eq_odd_source hos' hs (by push_cast; nlinarith :
              2 * s = ((u.1 + u.2 - (v.1 + v.2) : ℤ) : ℝ))
          | exact eq_half_of_two_mul_eq_odd_source hod hs (by push_cast; nlinarith :
              2 * s = (((v.1 - v.2) - (u.1 - u.2) : ℤ) : ℝ))
          | exact eq_half_of_two_mul_eq_odd_source hod' hs (by push_cast; nlinarith :
              2 * s = (((u.1 - u.2) - (v.1 - v.2) : ℤ) : ℝ))
       have htHalf : t = 1 / 2 := by
          first
          | exact eq_half_of_two_mul_eq_odd_source hos ht (by push_cast; nlinarith :
              2 * t = ((v.1 + v.2 - (u.1 + u.2) : ℤ) : ℝ))
          | exact eq_half_of_two_mul_eq_odd_source hos' ht (by push_cast; nlinarith :
              2 * t = ((u.1 + u.2 - (v.1 + v.2) : ℤ) : ℝ))
          | exact eq_half_of_two_mul_eq_odd_source hod ht (by push_cast; nlinarith :
              2 * t = (((v.1 - v.2) - (u.1 - u.2) : ℤ) : ℝ))
          | exact eq_half_of_two_mul_eq_odd_source hod' ht (by push_cast; nlinarith :
              2 * t = (((u.1 - u.2) - (v.1 - v.2) : ℤ) : ℝ))
       rw [hsHalf, htHalf] at hx hy
       have hfstR : ((u.1 + z.1 : ℤ) : ℝ) = ((v.1 + w.1 : ℤ) : ℝ) := by
          push_cast
          nlinarith
       have hsndR : ((u.2 + z.2 : ℤ) : ℝ) = ((v.2 + w.2 : ℤ) : ℝ) := by
          push_cast
          nlinarith
       have hfst : u.1 + z.1 = v.1 + w.1 := by exact_mod_cast hfstR
       have hsnd : u.2 + z.2 = v.2 + w.2 := by exact_mod_cast hsndR
       exact Prod.ext hfst hsnd)

end SquareIce
