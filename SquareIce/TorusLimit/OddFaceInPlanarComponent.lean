import SquareIce.TorusLimit.AgreementPlanarGeometry

/-! # Every planar complementary component contains an odd face -/

open Set

namespace SquareIce.TorusLimit

open InfiniteVolume

/-- The two diagonal directions in the even graph lie on the lines on which
one of (x+y) and (x-y) is an even integer. -/
private theorem even_line_of_mem_embeddedAgreementEdges {h : Lattice → ℤ} {p : ℝ × ℝ}
    (hp : p ∈ embeddedAgreementEdges h) :
    (∃ k : ℤ, p.1 + p.2 = 2 * (k : ℝ)) ∨
      (∃ k : ℤ, p.1 - p.2 = 2 * (k : ℝ)) := by
  obtain ⟨u, z, hdiag, hseg⟩ := hp
  obtain ⟨k, hk⟩ := hdiag.2.1
  have hsum : (u.1 : ℝ) + (u.2 : ℝ) = 2 * (k : ℝ) := by
    exact_mod_cast (show u.1 + u.2 = 2 * k by omega)
  have hsub : (u.1 : ℝ) - (u.2 : ℝ) = 2 * ((k - u.2 : ℤ) : ℝ) := by
    exact_mod_cast (show u.1 - u.2 = 2 * (k - u.2) by omega)
  rw [segment_eq_image] at hseg
  obtain ⟨t, _, heq⟩ := hseg
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  simp only [Pick.toReal, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hx hy
  have hsameSum (he : (z.1 : ℝ) + (z.2 : ℝ) = (u.1 : ℝ) + (u.2 : ℝ)) :
      p.1 + p.2 = 2 * (k : ℝ) := by
    calc
      _ = (1 - t) * ((u.1 : ℝ) + (u.2 : ℝ)) + t * ((z.1 : ℝ) + (z.2 : ℝ)) := by
        rw [← hx, ← hy]
        ring
      _ = _ := by rw [he, hsum]; ring
  have hsameSub (he : (z.1 : ℝ) - (z.2 : ℝ) = (u.1 : ℝ) - (u.2 : ℝ)) :
      p.1 - p.2 = 2 * ((k - u.2 : ℤ) : ℝ) := by
    calc
      _ = (1 - t) * ((u.1 : ℝ) - (u.2 : ℝ)) + t * ((z.1 : ℝ) - (z.2 : ℝ)) := by
        rw [← hx, ← hy]
        ring
      _ = _ := by rw [he, hsub]; ring
  rcases diagonalAdjacent_iff_coords.mp hdiag.1 with hz | hz | hz | hz
  · exact Or.inr ⟨k - u.2, hsameSub (by rw [hz.1, hz.2]; push_cast; ring)⟩
  · exact Or.inr ⟨k - u.2, hsameSub (by rw [hz.1, hz.2]; push_cast; ring)⟩
  · exact Or.inl ⟨k, hsameSum (by rw [hz.1, hz.2]; push_cast; ring)⟩
  · exact Or.inl ⟨k, hsameSum (by rw [hz.1, hz.2]; push_cast; ring)⟩

private theorem not_even_between {a : ℝ} {i : ℤ}
    (ha : 2 * (i : ℝ) < a) (hb : a < 2 * (i : ℝ) + 2) :
    ¬ ∃ k : ℤ, a = 2 * (k : ℝ) := by
  rintro ⟨k, hk⟩
  have hik : i < k := by exact_mod_cast (show (i : ℝ) < (k : ℝ) by linarith)
  have hki : k < i + 1 := by exact_mod_cast (show (k : ℝ) < (i : ℝ) + 1 by linarith)
  omega

private theorem convex_combination_mem_open_interval {a x t : ℝ}
    (hx : a ≤ x) (hy : x < a + 2) (ht : 0 ≤ t) (hu : t < 1) :
    a < (1 - t) * (a + 1) + t * x ∧ (1 - t) * (a + 1) + t * x < a + 2 := by
  constructor
  · nlinarith [mul_nonneg ht (sub_nonneg.mpr hx)]
  · nlinarith [mul_nonneg ht (sub_nonneg.mpr hy.le)]

/-- An odd face can be reached from every point in the complement of the
embedded agreement graph by a segment contained in that complement. -/
theorem exists_oddFace_segment_subset_agreementComplement {h : Lattice → ℤ} {p : ℝ × ℝ}
    (hp : p ∈ (embeddedAgreementEdges h)ᶜ) :
    ∃ v : Lattice, OddFace v ∧ segment ℝ (Pick.toReal v) p ⊆ (embeddedAgreementEdges h)ᶜ := by
  let i := ⌊(p.1 + p.2) / 2⌋
  let j := ⌊(p.1 - p.2) / 2⌋
  let v : Lattice := (i + j + 1, i - j)
  have hodd : OddFace v := ⟨i, by dsimp [v]; omega⟩
  have hvs : (Pick.toReal v).1 + (Pick.toReal v).2 = 2 * (i : ℝ) + 1 := by
    simp only [Pick.toReal, v, Int.cast_add, Int.cast_sub, Int.cast_one]
    ring
  have hvd : (Pick.toReal v).1 - (Pick.toReal v).2 = 2 * (j : ℝ) + 1 := by
    simp only [Pick.toReal, v, Int.cast_add, Int.cast_sub, Int.cast_one]
    ring
  have his : 2 * (i : ℝ) ≤ p.1 + p.2 := by linarith [Int.floor_le ((p.1 + p.2) / 2)]
  have hjs : p.1 + p.2 < 2 * (i : ℝ) + 2 := by linarith [Int.lt_floor_add_one ((p.1 + p.2) / 2)]
  have hid : 2 * (j : ℝ) ≤ p.1 - p.2 := by linarith [Int.floor_le ((p.1 - p.2) / 2)]
  have hjd : p.1 - p.2 < 2 * (j : ℝ) + 2 := by linarith [Int.lt_floor_add_one ((p.1 - p.2) / 2)]
  refine ⟨v, hodd, ?_⟩
  intro q hq
  rw [segment_eq_image] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  by_cases he : t = 1
  · subst t
    simpa using hp
  have ht' := lt_of_le_of_ne ht.2 he
  have hs : ((1 - t) • Pick.toReal v + t • p).1 + ((1 - t) • Pick.toReal v + t • p).2 =
      (1 - t) * (2 * (i : ℝ) + 1) + t * (p.1 + p.2) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (1 - t) * hvs
  have hd : ((1 - t) • Pick.toReal v + t • p).1 - ((1 - t) • Pick.toReal v + t • p).2 =
      (1 - t) * (2 * (j : ℝ) + 1) + t * (p.1 - p.2) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (1 - t) * hvd
  rintro hemb
  rcases even_line_of_mem_embeddedAgreementEdges hemb with heven | heven
  · rw [hs] at heven
    have h := convex_combination_mem_open_interval his hjs ht.1 ht'
    exact not_even_between h.1 h.2 heven
  · rw [hd] at heven
    have h := convex_combination_mem_open_interval hid hjd ht.1 ht'
    exact not_even_between h.1 h.2 heven

/-- Each point of the complement is in the same planar complementary component
as an odd face. -/
theorem exists_oddFace_mem_planarComponent {h : Lattice → ℤ} {p : ℝ × ℝ}
    (hp : p ∈ (embeddedAgreementEdges h)ᶜ) :
    ∃ v : Lattice, OddFace v ∧
      Pick.toReal v ∈ connectedComponentIn (embeddedAgreementEdges h)ᶜ p := by
  obtain ⟨v, hv, hseg⟩ := exists_oddFace_segment_subset_agreementComplement hp
  have hpre : IsPreconnected (segment ℝ (Pick.toReal v) p) := (convex_segment _ _).isPreconnected
  exact ⟨v, hv, hpre.subset_connectedComponentIn (right_mem_segment ℝ _ _) hseg
    (left_mem_segment ℝ _ _)⟩

/-- Boundedness at all odd faces entails boundedness of every planar
complementary component. -/
theorem isBounded_planarComponent_of_allOddFaces
    {h : Lattice → ℤ} (hb : ∀ v, OddFace v →
      Bornology.IsBounded (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal v)))
    {p : ℝ × ℝ} (hp : p ∈ (embeddedAgreementEdges h)ᶜ) :
    Bornology.IsBounded (connectedComponentIn (embeddedAgreementEdges h)ᶜ p) := by
  obtain ⟨v, hv, hmem⟩ := exists_oddFace_mem_planarComponent hp
  rw [connectedComponentIn_eq hmem]
  exact hb v hv

end SquareIce.TorusLimit
