import JordanPick.PicksTheorem.Pick
import SquareIce.TorusLimit.WiredAlternatingArm


set_option maxHeartbeats 2000000

open SquareIce SquareIce.Components
namespace SquareIce

lemma eq_zero_or_one_of_two_mul_eq_even {s : ℝ} {m : ℤ}
    (hm : Even m) (hs : s ∈ Set.Icc 0 1) (heq : 2 * s = (m : ℝ)) :
    s = 0 ∨ s = 1 := by
  have hm0R : (0 : ℝ) ≤ (m : ℝ) := by rw [← heq]; linarith [hs.1]
  have hm2R : (m : ℝ) ≤ (2 : ℝ) := by rw [← heq]; linarith [hs.2]
  have hm0 : 0 ≤ m := by exact_mod_cast hm0R
  have hm2 : m ≤ 2 := by exact_mod_cast hm2R
  obtain ⟨k, hk⟩ := hm
  have hk0 : 0 ≤ k := by omega
  have hk1 : k ≤ 1 := by omega
  interval_cases k
  · left
    rw [hk] at heq
    norm_num at heq
    linarith
  · right
    rw [hk] at heq
    norm_num at heq
    linarith

lemma eq_endpoint_of_even_mem_diagonal_segment {p u z : ℤ × ℤ}
    (huz : DiagonalAdjacent u z) (hu : EvenFace u) (hp : EvenFace p)
    (hmem : Pick.toReal p ∈ segment ℝ (Pick.toReal u) (Pick.toReal z)) :
    p = u ∨ p = z := by
  rw [segment_eq_image] at hmem
  obtain ⟨s, hs, heq⟩ := hmem
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  simp only [Pick.toReal, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hx hy
  rw [diagonalAdjacent_iff_coords] at huz
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hp
  have hesum : Even (p.1 + p.2 - (u.1 + u.2)) := ⟨b - a, by omega⟩
  have hedif : Even (p.1 - p.2 - (u.1 - u.2)) :=
    ⟨b - a - (p.2 - u.2), by omega⟩
  have hesumNeg : Even (u.1 + u.2 - (p.1 + p.2)) := by
    simpa only [neg_sub] using hesum.neg
  have hedifNeg : Even (u.1 - u.2 - (p.1 - p.2)) := by
    rw [show u.1 - u.2 - (p.1 - p.2) = -(p.1 - p.2 - (u.1 - u.2)) by ring]
    exact hedif.neg
  rcases huz with ⟨huz1, huz2⟩ | ⟨huz1, huz2⟩ | ⟨huz1, huz2⟩ | ⟨huz1, huz2⟩
  all_goals
    rw [huz1] at hx
    rw [huz2] at hy
    have hs01 : s = 0 ∨ s = 1 := by
      first
      | (apply eq_zero_or_one_of_two_mul_eq_even
          (m := p.1 + p.2 - (u.1 + u.2)) hesum hs
         push_cast at hx hy ⊢
         nlinarith)
      | (apply eq_zero_or_one_of_two_mul_eq_even
          (m := u.1 + u.2 - (p.1 + p.2)) hesumNeg hs
         push_cast at hx hy ⊢
         nlinarith)
      | (apply eq_zero_or_one_of_two_mul_eq_even
          (m := p.1 - p.2 - (u.1 - u.2)) hedif hs
         push_cast at hx hy ⊢
         nlinarith)
      | (apply eq_zero_or_one_of_two_mul_eq_even
          (m := u.1 - u.2 - (p.1 - p.2)) hedifNeg hs
         push_cast at hx hy ⊢
         nlinarith)
  all_goals
    rcases hs01 with hs0 | hs1
    · left
      apply Prod.ext
      · have hx0 : (p.1 : ℝ) = u.1 := by rw [hs0] at hx; push_cast at hx ⊢; nlinarith
        exact_mod_cast hx0
      · have hy0 : (p.2 : ℝ) = u.2 := by rw [hs0] at hy; push_cast at hy ⊢; nlinarith
        exact_mod_cast hy0
    · right
      apply Prod.ext
      · have hx1 : (p.1 : ℝ) = z.1 := by
          rw [hs1] at hx
          rw [huz1]
          push_cast at hx ⊢
          nlinarith
        exact_mod_cast hx1
      · have hy1 : (p.2 : ℝ) = z.2 := by
          rw [hs1] at hy
          rw [huz2]
          push_cast at hy ⊢
          nlinarith
        exact_mod_cast hy1
lemma coord_eq_of_sub_parameter {a b : ℤ} {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (h : ((a - b : ℤ) : ℝ) = s - t ∨ ((a - b : ℤ) : ℝ) = t - s) :
    a = b := by
  have hlo : (-1 : ℝ) < ((a - b : ℤ) : ℝ) := by rcases h with h | h <;> rw [h] <;> linarith
  have hhi : ((a - b : ℤ) : ℝ) < 1 := by rcases h with h | h <;> rw [h] <;> linarith
  have hlo' : -1 < a - b := by exact_mod_cast hlo
  have hhi' : a - b < 1 := by exact_mod_cast hhi
  omega

lemma coord_diff_eq_one_of_add_parameter {a b : ℤ} {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (h : ((a - b : ℤ) : ℝ) = s + t ∨ ((a - b : ℤ) : ℝ) = -(s + t)) :
    a - b = 1 ∨ b - a = 1 := by
  have hpos : ((a - b : ℤ) : ℝ) ≠ 0 := by rcases h with h | h <;> rw [h] <;> nlinarith
  have hmod : ((a - b : ℤ) : ℝ) < 2 ∧ (-2 : ℝ) < ((a - b : ℤ) : ℝ) := by
    rcases h with h | h <;> rw [h] <;> constructor <;> nlinarith
  rcases h with h | h
  · left
    have hlt : ((a - b : ℤ) : ℝ) < 2 := by rw [h]; nlinarith
    have hg : (0 : ℝ) < ((a - b : ℤ) : ℝ) := by rw [h]; nlinarith
    have hlt' : a - b < 2 := by exact_mod_cast hlt
    have hg' : 0 < a - b := by exact_mod_cast hg
    omega
  · right
    have hlt : ((b - a : ℤ) : ℝ) < 2 := by
      have : ((b - a : ℤ) : ℝ) = s + t := by push_cast at h ⊢; nlinarith
      rw [this]; nlinarith
    have hg : (0 : ℝ) < ((b - a : ℤ) : ℝ) := by
      have : ((b - a : ℤ) : ℝ) = s + t := by push_cast at h ⊢; nlinarith
      rw [this]; nlinarith
    have hlt' : b - a < 2 := by exact_mod_cast hlt
    have hg' : 0 < b - a := by exact_mod_cast hg
    omega

lemma coord_sub_eq_one_of_add_parameter {a b : ℤ} {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (h : ((a - b : ℤ) : ℝ) = s + t) : a - b = 1 := by
  have hg : (0 : ℝ) < ((a - b : ℤ) : ℝ) := by rw [h]; nlinarith
  have hl : ((a - b : ℤ) : ℝ) < 2 := by rw [h]; nlinarith
  have hg' : 0 < a - b := by exact_mod_cast hg
  have hl' : a - b < 2 := by exact_mod_cast hl
  omega

lemma coord_sub_eq_one_of_neg_add_parameter {a b : ℤ} {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (h : ((a - b : ℤ) : ℝ) = -(s + t)) : b - a = 1 := by
  have hrw : ((b - a : ℤ) : ℝ) = s + t := by push_cast at h ⊢; nlinarith
  have hg : (0 : ℝ) < ((b - a : ℤ) : ℝ) := by rw [hrw]; nlinarith
  have hl : ((b - a : ℤ) : ℝ) < 2 := by rw [hrw]; nlinarith
  have hg' : 0 < b - a := by exact_mod_cast hg
  have hl' : b - a < 2 := by exact_mod_cast hl
  omega

lemma even_diagonal_segment_intersection_eq_endpoint_or_same
    {u z v w : ℤ × ℤ}
    (huz : DiagonalAdjacent u z) (hu : EvenFace u)
    (hvw : DiagonalAdjacent v w) (hv : EvenFace v)
    {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (Pick.toReal u) (Pick.toReal z) ∩
      segment ℝ (Pick.toReal v) (Pick.toReal w)) :
    p = Pick.toReal u ∨ p = Pick.toReal z ∨
      (u = v ∧ z = w) ∨ (u = w ∧ z = v) := by
  rw [segment_eq_image, segment_eq_image] at hp
  obtain ⟨⟨s, hs, hsp⟩, t, ht, htp⟩ := hp
  by_cases hs0 : s = 0
  · have hup : Pick.toReal u = p := by simpa [hs0, Pick.toReal] using hsp
    exact Or.inl hup.symm
  by_cases hs1 : s = 1
  · have hzp : Pick.toReal z = p := by simpa [hs1, Pick.toReal] using hsp
    exact Or.inr (Or.inl hzp.symm)
  by_cases ht0 : t = 0
  · have hvp : Pick.toReal v = p := by simpa [ht0, Pick.toReal] using htp
    have hvmem : Pick.toReal v ∈ segment ℝ (Pick.toReal u) (Pick.toReal z) := by
      rw [hvp, segment_eq_image]
      exact ⟨s, hs, hsp⟩
    rcases eq_endpoint_of_even_mem_diagonal_segment huz hu hv hvmem with h | h
    · exact Or.inl (by rw [← hvp, h])
    · exact Or.inr (Or.inl (by rw [← hvp, h]))
  by_cases ht1 : t = 1
  · have hwp : Pick.toReal w = p := by simpa [ht1, Pick.toReal] using htp
    have hwmem : Pick.toReal w ∈ segment ℝ (Pick.toReal u) (Pick.toReal z) := by
      rw [hwp, segment_eq_image]
      exact ⟨s, hs, hsp⟩
    rcases eq_endpoint_of_even_mem_diagonal_segment huz hu
      (evenFace_of_diagonal hvw hv) hwmem with h | h
    · exact Or.inl (by rw [← hwp, h])
    · exact Or.inr (Or.inl (by rw [← hwp, h]))
  have hslo : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  have hslt : s < 1 := lt_of_le_of_ne hs.2 hs1
  have htlo : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have htlt : t < 1 := lt_of_le_of_ne ht.2 ht1
  have heq := hsp.trans htp.symm
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  simp only [Pick.toReal, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hx hy
  rw [diagonalAdjacent_iff_coords] at huz hvw
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  rcases huz with ⟨huz1, huz2⟩ | ⟨huz1, huz2⟩ | ⟨huz1, huz2⟩ | ⟨huz1, huz2⟩ <;>
    rcases hvw with ⟨hvw1, hvw2⟩ | ⟨hvw1, hvw2⟩ | ⟨hvw1, hvw2⟩ | ⟨hvw1, hvw2⟩
  all_goals
    rw [huz1, hvw1] at hx
    rw [huz2, hvw2] at hy
    first
    | (have h1 : u.1 = v.1 := coord_eq_of_sub_parameter hslo hslt htlo htlt (by
          first | (left; push_cast at hx hy ⊢; nlinarith) | (right; push_cast at hx hy ⊢; nlinarith))
       have h2 : u.2 = v.2 := coord_eq_of_sub_parameter hslo hslt htlo htlt (by
          first | (left; push_cast at hx hy ⊢; nlinarith) | (right; push_cast at hx hy ⊢; nlinarith))
       have huv : u = v := Prod.ext h1 h2
       have hzw : z = w := Prod.ext (by omega) (by omega)
       exact Or.inr (Or.inr (Or.inl ⟨huv, hzw⟩)))
    | (have h1 : z.1 = v.1 := by
        first
        | (have h1' : v.1 - u.1 = 1 := coord_sub_eq_one_of_add_parameter
            hslo hslt htlo htlt (by push_cast at hx hy ⊢; nlinarith)
           omega)
        | (have h1' : u.1 - v.1 = 1 := coord_sub_eq_one_of_neg_add_parameter
            hslo hslt htlo htlt (by push_cast at hx hy ⊢; nlinarith)
           omega)
       have h2 : z.2 = v.2 := by
        first
        | (have h2' : v.2 - u.2 = 1 := coord_sub_eq_one_of_add_parameter
            hslo hslt htlo htlt (by push_cast at hx hy ⊢; nlinarith)
           omega)
        | (have h2' : u.2 - v.2 = 1 := coord_sub_eq_one_of_neg_add_parameter
            hslo hslt htlo htlt (by push_cast at hx hy ⊢; nlinarith)
           omega)
       have hzv : z = v := Prod.ext h1 h2
       have huw : u = w := Prod.ext (by omega) (by omega)
       exact Or.inr (Or.inr (Or.inr ⟨huw, hzv⟩)))
    | (exfalso
       first
       | (have h1 : u.1 = v.1 := coord_eq_of_sub_parameter hslo hslt htlo htlt (by
             first | (left; push_cast at hx hy ⊢; nlinarith) | (right; push_cast at hx hy ⊢; nlinarith))
          have h2 := coord_diff_eq_one_of_add_parameter
            (a := v.2) (b := u.2) hslo hslt htlo htlt (by
              first | (left; push_cast at hx hy ⊢; nlinarith) | (right; push_cast at hx hy ⊢; nlinarith))
          omega)
       | (have h1 : u.2 = v.2 := coord_eq_of_sub_parameter hslo hslt htlo htlt (by
             first | (left; push_cast at hx hy ⊢; nlinarith) | (right; push_cast at hx hy ⊢; nlinarith))
          have h2 := coord_diff_eq_one_of_add_parameter
            (a := v.1) (b := u.1) hslo hslt htlo htlt (by
              first | (left; push_cast at hx hy ⊢; nlinarith) | (right; push_cast at hx hy ⊢; nlinarith))
          omega))

/-- Two same-parity diagonal segments meeting at all have a common endpoint. -/
lemma common_endpoint_of_even_diagonal_segment_intersection
    {u z v w : ℤ × ℤ}
    (huz : DiagonalAdjacent u z) (hu : EvenFace u)
    (hvw : DiagonalAdjacent v w) (hv : EvenFace v)
    {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (Pick.toReal u) (Pick.toReal z) ∩
      segment ℝ (Pick.toReal v) (Pick.toReal w)) :
    u = v ∨ u = w ∨ z = v ∨ z = w := by
  rcases even_diagonal_segment_intersection_eq_endpoint_or_same huz hu hvw hv hp with
    hp' | hp' | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst p
    rcases eq_endpoint_of_even_mem_diagonal_segment hvw hv hu hp.2 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · subst p
    rcases eq_endpoint_of_even_mem_diagonal_segment hvw hv
      (evenFace_of_diagonal huz hu) hp.2 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)

end SquareIce


open SquareIce SquareIce.Components Pick
namespace SquareIce

structure InjectiveDiagonalCycle (P : Pick.LatticePolygon) : Prop where
  card : 3 ≤ P.n
  injective : Function.Injective P.vert
  diagonal : ∀ i, DiagonalAdjacent (P.vert i) (P.vert (i + 1))
  even : ∀ i, EvenFace (P.vert i)

lemma vert_ne_vert_add_one {P : Pick.LatticePolygon} (D : InjectiveDiagonalCycle P)
    (i : ZMod P.n) : P.vert i ≠ P.vert (i + 1) := by
  intro heq
  have hd := D.diagonal i
  rw [diagonalAdjacent_iff_coords] at hd
  rw [heq] at hd
  omega

lemma ne_add_two {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i : ZMod n) : i ≠ i + 1 + 1 := by
  intro h
  have h20 : (2 : ZMod n) = 0 := by
    calc
      (2 : ZMod n) = (i + 1 + 1) - i := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
  have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h20
  have := Nat.le_of_dvd (by omega : 0 < 2) hd
  omega

lemma isSimple_of_injectiveDiagonalCycle {P : Pick.LatticePolygon}
    (D : InjectiveDiagonalCycle P) : P.IsSimple := by
  refine ⟨vert_ne_vert_add_one D, ?_, ?_⟩
  · intro i j hij hi1j hj1i
    rw [Set.disjoint_left]
    intro p hpi hpj
    have hc := common_endpoint_of_even_diagonal_segment_intersection
      (D.diagonal i) (D.even i) (D.diagonal j) (D.even j) ⟨hpi, hpj⟩
    rcases hc with h | h | h | h
    · exact hij (D.injective h)
    · exact hj1i (D.injective h).symm
    · exact hi1j (D.injective h)
    · exact hij (add_right_cancel (D.injective h))
  · intro i
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨?_, ?_⟩
    · exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    · intro p hp
      have hs := even_diagonal_segment_intersection_eq_endpoint_or_same
        (D.diagonal i) (D.even i) (D.diagonal (i + 1)) (D.even (i + 1)) hp
      rcases hs with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h] at hp ⊢
        rcases eq_endpoint_of_even_mem_diagonal_segment
          (D.diagonal (i + 1)) (D.even (i + 1)) (D.even i) hp.2 with he | he
        · exact (vert_ne_vert_add_one D i he).elim
        · exact (ne_add_two D.card i (D.injective he)).elim
      · exact h
      · exact (vert_ne_vert_add_one D i h1).elim
      · exact (ne_add_two D.card i (D.injective h1)).elim

end SquareIce


open SquareIce SquareIce.Components Pick
namespace SquareIce

/-- Embed a nonempty integer-vertex list as a cyclic lattice polygon. -/
def closedListPolygon (γ : List (ℤ × ℤ)) (hγ : 0 < γ.length) : Pick.LatticePolygon := by
  letI : NeZero γ.length := ⟨Nat.ne_of_gt hγ⟩
  exact
    { n := γ.length
      pos := hγ
      vert := fun i => γ.get ⟨i.val, i.val_lt⟩ }

lemma closedListPolygon_vert (γ : List (ℤ × ℤ)) (hγ : 0 < γ.length)
    [NeZero γ.length] (i : ZMod γ.length) :
    (closedListPolygon γ hγ).vert i = γ.get ⟨i.val, i.val_lt⟩ := by
  rfl

/-- The embedded polygon of an actual circuit, without the repeated closing vertex. -/
def agreementCircuitPolygon {h : ℤ × ℤ → ℤ} {κ : ℤ} {γ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) : Pick.LatticePolygon :=
  closedListPolygon γ.dropLast (by
    rw [List.length_dropLast]
    have := C.2.2.2
    omega)

lemma agreementCircuitPolygon_n {h : ℤ × ℤ → ℤ} {κ : ℤ} {γ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) :
    (agreementCircuitPolygon C).n = γ.dropLast.length := by
  rfl

lemma agreementCircuitPolygon_vert {h : ℤ × ℤ → ℤ} {κ : ℤ} {γ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) [NeZero γ.dropLast.length]
    (i : ZMod γ.dropLast.length) :
    (agreementCircuitPolygon C).vert i = γ.dropLast.get ⟨i.val, i.val_lt⟩ := by
  rfl

lemma circuit_first_eq_last {h : ℤ × ℤ → ℤ} {κ : ℤ} {γ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) :
    γ[0]'(by have := C.2.2.2; omega) =
      γ[γ.length - 1]'(by have := C.2.2.2; omega) := by
  have hne : γ ≠ [] := by intro h; have := C.2.2.2; simp [h] at this
  have hh := C.2.1
  rw [List.head?_eq_head hne, List.getLast?_eq_getLast hne] at hh
  simpa only [List.head_eq_getElem_zero hne, List.getLast_eq_getElem hne] using
    Option.some.inj hh

lemma agreementCircuitPolygon_vert_succ_of_lt {h : ℤ × ℤ → ℤ} {κ : ℤ}
    {γ : List (ℤ × ℤ)} (C : SignedAgreementCircuit h κ γ)
    [NeZero γ.dropLast.length]
    (i : ZMod γ.dropLast.length) (hi : i.val + 1 < γ.dropLast.length) :
    (agreementCircuitPolygon C).vert (i + (1 : ZMod γ.dropLast.length)) =
      γ.dropLast.get ⟨i.val + 1, hi⟩ := by
  rw [agreementCircuitPolygon_vert]
  congr 1
  apply Fin.ext
  calc
    (i + (1 : ZMod γ.dropLast.length)).val = i.val + (1 : ZMod γ.dropLast.length).val :=
      ZMod.val_add_of_lt (by simpa only [ZMod.val_one'' (by
        have := C.2.2.2
        simp only [List.length_dropLast]
        omega : γ.dropLast.length ≠ 1)] using hi)
    _ = i.val + 1 := by rw [ZMod.val_one'' (by
      have := C.2.2.2
      simp only [List.length_dropLast]
      omega : γ.dropLast.length ≠ 1)]

lemma agreementCircuitPolygon_cyclic_agreement {h : ℤ × ℤ → ℤ} {κ : ℤ}
    {γ : List (ℤ × ℤ)} (C : SignedAgreementCircuit h κ γ)
    (i : ZMod γ.dropLast.length) :
    AgreementDiagonal h ((agreementCircuitPolygon C).vert i)
      ((agreementCircuitPolygon C).vert (i + (1 : ZMod γ.dropLast.length))) := by
  letI : NeZero γ.dropLast.length := ⟨by
    simp only [List.length_dropLast, ne_eq]
    have := C.2.2.2
    omega⟩
  by_cases hi : i.val + 1 < γ.dropLast.length
  · have hk : i.val + 1 < γ.length := by
      simp only [List.length_dropLast] at hi
      omega
    have hc := List.isChain_iff_getElem.mp C.path.2 i.val hk
    rw [agreementCircuitPolygon_vert C i, agreementCircuitPolygon_vert_succ_of_lt C i hi]
    simpa only [List.get_eq_getElem, List.getElem_dropLast] using hc
  · have hlast : i.val + 1 = γ.dropLast.length := by
      have := i.val_lt
      omega
    have hnext : (i + (1 : ZMod γ.dropLast.length)).val = 0 := by
      rw [ZMod.val_add, ZMod.val_one'' (by
        have := C.2.2.2
        simp only [List.length_dropLast]
        omega : γ.dropLast.length ≠ 1), hlast, Nat.mod_self]
    have hzero : i + (1 : ZMod γ.dropLast.length) = 0 := (ZMod.val_eq_zero _).mp hnext
    have hk : γ.length - 2 + 1 < γ.length := by have := C.2.2.2; omega
    have hc := List.isChain_iff_getElem.mp C.path.2 (γ.length - 2) hk
    rw [hzero]
    rw [agreementCircuitPolygon_vert C i, agreementCircuitPolygon_vert C 0]
    simp only [List.get_eq_getElem, ZMod.val_zero, List.getElem_dropLast]
    have hi0 : i.val = γ.length - 2 := by
      simp only [List.length_dropLast] at hlast
      omega
    simp only [hi0]
    convert hc using 1
    have hlen : γ.length - 2 + 1 = γ.length - 1 := by have := C.2.2.2; omega
    simpa only [hlen] using circuit_first_eq_last C

lemma agreementCircuitPolygon_injectiveDiagonalCycle {h : ℤ × ℤ → ℤ} {κ : ℤ}
    {γ : List (ℤ × ℤ)} (C : SignedAgreementCircuit h κ γ) :
    InjectiveDiagonalCycle (agreementCircuitPolygon C) := by
  letI : NeZero γ.dropLast.length := ⟨by
    simp only [List.length_dropLast, ne_eq]
    have := C.2.2.2
    omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [agreementCircuitPolygon_n]
    simp only [List.length_dropLast]
    have := C.2.2.2
    omega
  · intro i j hij
    change ZMod γ.dropLast.length at i j
    apply ZMod.val_injective γ.dropLast.length
    apply (C.2.2.1.getElem_inj_iff).mp
    exact hij
  · intro i
    change ZMod γ.dropLast.length at i
    exact (agreementCircuitPolygon_cyclic_agreement C i).1
  · intro i
    change ZMod γ.dropLast.length at i
    rw [agreementCircuitPolygon_vert]
    apply (List.forall_iff_forall_mem.mp C.path.1 _ _).1
    exact List.mem_of_mem_dropLast (List.get_mem γ.dropLast ⟨i.val, i.val_lt⟩)

/-- Every actual signed agreement circuit embeds as a simple lattice polygon. -/
theorem agreementCircuitPolygon_isSimple {h : ℤ × ℤ → ℤ} {κ : ℤ} {γ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) : (agreementCircuitPolygon C).IsSimple :=
  isSimple_of_injectiveDiagonalCycle (agreementCircuitPolygon_injectiveDiagonalCycle C)

end SquareIce


set_option maxHeartbeats 2000000

open SquareIce SquareIce.Components Pick
namespace SquareIce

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

lemma exists_original_edge_of_mem_agreementCircuitPolygon_boundary
    {h : ℤ × ℤ → ℤ} {κ : ℤ} {γ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) {p : ℝ × ℝ}
    (hp : p ∈ (agreementCircuitPolygon C).boundary) :
    ∃ k : ℕ, ∃ hk : k + 1 < γ.length,
      p ∈ segment ℝ (Pick.toReal γ[k]) (Pick.toReal γ[k + 1]) := by
  letI : NeZero γ.dropLast.length := ⟨by
    simp only [List.length_dropLast, ne_eq]
    have := C.2.2.2
    omega⟩
  rw [Pick.LatticePolygon.boundary] at hp
  obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
  change ZMod γ.dropLast.length at i
  change p ∈ segment ℝ (Pick.toReal ((agreementCircuitPolygon C).vert i))
    (Pick.toReal ((agreementCircuitPolygon C).vert
      (i + (1 : ZMod γ.dropLast.length)))) at hpi
  by_cases hi : i.val + 1 < γ.dropLast.length
  · have hk : i.val + 1 < γ.length := by
      simp only [List.length_dropLast] at hi
      omega
    refine ⟨i.val, hk, ?_⟩
    rw [agreementCircuitPolygon_vert C i,
      agreementCircuitPolygon_vert_succ_of_lt C i hi] at hpi
    simpa only [List.get_eq_getElem, List.getElem_dropLast] using hpi
  · have hlast : i.val + 1 = γ.dropLast.length := by
      have := i.val_lt
      omega
    have hnext : (i + (1 : ZMod γ.dropLast.length)).val = 0 := by
      rw [ZMod.val_add, ZMod.val_one'' (by
        have := C.2.2.2
        simp only [List.length_dropLast]
        omega : γ.dropLast.length ≠ 1), hlast, Nat.mod_self]
    have hzero : i + (1 : ZMod γ.dropLast.length) = 0 := (ZMod.val_eq_zero _).mp hnext
    have hk : γ.length - 2 + 1 < γ.length := by have := C.2.2.2; omega
    refine ⟨γ.length - 2, hk, ?_⟩
    rw [hzero, agreementCircuitPolygon_vert C i,
      agreementCircuitPolygon_vert C 0] at hpi
    simp only [List.get_eq_getElem, ZMod.val_zero, List.getElem_dropLast] at hpi
    have hi0 : i.val = γ.length - 2 := by
      simp only [List.length_dropLast] at hlast
      omega
    simp only [hi0] at hpi
    have hlen : γ.length - 2 + 1 = γ.length - 1 := by have := C.2.2.2; omega
    simpa only [hlen, ← circuit_first_eq_last C] using hpi

/-- An avoiding odd diagonal step misses the embedded circuit boundary. -/
theorem avoidingOddStep_subset_compl_agreementCircuitPolygon_boundary
    {h : ℤ × ℤ → ℤ} {κ : ℤ} {γ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) {v w : ℤ × ℤ}
    (hs : AvoidingOddStep h γ v w) :
    segment ℝ (Pick.toReal v) (Pick.toReal w) ⊆
      (agreementCircuitPolygon C).boundaryᶜ := by
  intro p hvp hpb
  obtain ⟨k, hk, hkp⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hpb
  apply hs.2
  refine ⟨γ[k], γ[k + 1], ?_,
    even_odd_segment_intersection_eq_midpoint
      (List.isChain_iff_getElem.mp C.path.2 k hk).1
      (List.isChain_iff_getElem.mp C.path.2 k hk).2.1 hs.1.1 hs.1.2
      ⟨hkp, hvp⟩⟩
  refine ⟨List.isChain_iff_getElem.mp C.path.2 k hk, Or.inl ?_⟩
  exact ⟨γ.take k, γ.drop (k + 2), by
    have hk0 : k < γ.length := by omega
    calc
      γ = γ.take k ++ γ.drop k := (List.take_append_drop k γ).symm
      _ = γ.take k ++ γ[k] :: γ[k + 1] :: γ.drop (k + 2) := by
        rw [List.drop_eq_getElem_cons hk0, List.drop_eq_getElem_cons hk]⟩

lemma winding_eq_of_avoidingOddStep_source
    {h : ℤ × ℤ → ℤ} {κ : ℤ} {γ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) {v w : ℤ × ℤ}
    (hs : AvoidingOddStep h γ v w) :
    (agreementCircuitPolygon C).winding (Pick.toReal v) =
      (agreementCircuitPolygon C).winding (Pick.toReal w) :=
  Pick.winding_const_of_isPreconnected (agreementCircuitPolygon C)
    (avoidingOddStep_subset_compl_agreementCircuitPolygon_boundary C hs)
    (convex_segment _ _).isPreconnected (left_mem_segment ℝ _ _)
    (right_mem_segment ℝ _ _)

lemma winding_eq_of_eqvGen_avoidingOddStep_source
    {h : ℤ × ℤ → ℤ} {κ : ℤ} {γ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) {v w : ℤ × ℤ}
    (hp : Relation.EqvGen (AvoidingOddStep h γ) v w) :
    (agreementCircuitPolygon C).winding (Pick.toReal v) =
      (agreementCircuitPolygon C).winding (Pick.toReal w) := by
  induction hp with
  | rel x y hxy => exact winding_eq_of_avoidingOddStep_source C hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ihxy ihyz => exact ihxy.trans ihyz

lemma winding_eq_zero_of_outside_source
    {h : ℤ × ℤ → ℤ} {κ : ℤ} {γ : List (ℤ × ℤ)} {seed : ℤ × ℤ} {r R : ℕ}
    (C : SignedAgreementCircuit h κ γ) (hann : CircuitInAnnulus seed r R γ)
    {z : ℤ × ℤ} (hz : z ∉ centeredFaceBox seed R) :
    (agreementCircuitPolygon C).winding (Pick.toReal z) = 0 := by
  letI : NeZero γ.dropLast.length := ⟨by
    simp only [List.length_dropLast, ne_eq]
    have := C.2.2.2
    omega⟩
  have hout := outsideCenteredBox_of_not_mem hz
  have hvert : ∀ i : ZMod (agreementCircuitPolygon C).n,
      |((agreementCircuitPolygon C).vert i).1 - seed.1| ≤ (R : ℤ) ∧
      |((agreementCircuitPolygon C).vert i).2 - seed.2| ≤ (R : ℤ) := by
    intro i
    change ZMod γ.dropLast.length at i
    rw [agreementCircuitPolygon_vert C i]
    have hm := (List.forall_iff_forall_mem.mp hann _
      (List.mem_of_mem_dropLast (List.get_mem γ.dropLast ⟨i.val, i.val_lt⟩))).1
    rw [mem_centeredFaceBox] at hm
    exact ⟨abs_le.mpr ⟨hm.1.1, hm.1.2⟩, abs_le.mpr ⟨hm.2.1, hm.2.2⟩⟩
  rw [OutsideCenteredBox] at hout
  rcases hout with hx | hy
  · by_cases hzpos : 0 ≤ z.1 - seed.1
    · rw [abs_of_nonneg hzpos] at hx
      apply Pick.winding_eq_zero_of_right
      intro i
      have hi := (abs_le.mp (hvert i).1).2
      change (((agreementCircuitPolygon C).vert i).1 : ℝ) < (z.1 : ℝ)
      exact_mod_cast (show ((agreementCircuitPolygon C).vert i).1 < z.1 by omega)
    · rw [abs_of_neg (lt_of_not_ge hzpos)] at hx
      apply Pick.winding_eq_zero_of_left
      intro i
      have hi := (abs_le.mp (hvert i).1).1
      change (z.1 : ℝ) < (((agreementCircuitPolygon C).vert i).1 : ℝ)
      exact_mod_cast (show z.1 < ((agreementCircuitPolygon C).vert i).1 by omega)
  · by_cases hzpos : 0 ≤ z.2 - seed.2
    · rw [abs_of_nonneg hzpos] at hy
      apply Pick.winding_eq_zero_of_above
      intro i
      have hi := (abs_le.mp (hvert i).2).2
      change (((agreementCircuitPolygon C).vert i).2 : ℝ) ≤ (z.2 : ℝ)
      exact_mod_cast (show ((agreementCircuitPolygon C).vert i).2 ≤ z.2 by omega)
    · rw [abs_of_neg (lt_of_not_ge hzpos)] at hy
      apply Pick.winding_eq_zero_of_below
      intro i
      have hi := (abs_le.mp (hvert i).2).1
      change (z.2 : ℝ) < (((agreementCircuitPolygon C).vert i).2 : ℝ)
      exact_mod_cast (show z.2 < ((agreementCircuitPolygon C).vert i).2 by omega)

end SquareIce


open SquareIce SquareIce.Components Pick
namespace SquareIce

/-- The bounded-side Jordan interior of a polygon: off its boundary, the whole
complementary connected component is bounded. -/
def boundedComplementInterior (P : Pick.LatticePolygon) : Set (ℝ × ℝ) :=
  {q | q ∉ P.boundary ∧ Bornology.IsBounded (connectedComponentIn P.boundaryᶜ q)}

/-- For a simple polygon, the topological bounded side is exactly the nonzero
winding class (with boundary points excluded). -/
theorem mem_boundedComplementInterior_iff_winding (P : Pick.LatticePolygon)
    (hS : P.IsSimple) (q : ℝ × ℝ) :
    q ∈ boundedComplementInterior P ↔ q ∉ P.boundary ∧ P.winding q ≠ 0 := by
  constructor
  · rintro ⟨hqb, hqbd⟩
    refine ⟨hqb, ?_⟩
    intro hqw
    obtain ⟨Rb, hRb⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hqbd
    obtain ⟨S, hSsub, hSpre, hqS, q₀, hq₀S, hq₀far⟩ :=
      Pick.exterior_reaches_far_beyond P hS hqb hqw Rb
    have hScomp : S ⊆ connectedComponentIn P.boundaryᶜ q :=
      hSpre.subset_connectedComponentIn hqS hSsub
    have hq₀comp : q₀ ∈ connectedComponentIn P.boundaryᶜ q := hScomp hq₀S
    have hq₀ball : q₀ ∈ Metric.closedBall (0 : ℝ × ℝ) Rb := hRb hq₀comp
    rw [Metric.mem_closedBall, dist_zero_right] at hq₀ball
    exact (not_le_of_gt hq₀far) hq₀ball
  · rintro ⟨hqb, hqw⟩
    refine ⟨hqb, (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr ?_⟩
    obtain ⟨R, hR⟩ := Pick.winding_zero_on_cobounded P
    refine ⟨R, ?_⟩
    intro q₀ hq₀comp
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hnorm
    have hq₀far : R < ‖q₀‖ := lt_of_not_ge hnorm
    have hconst : P.winding q = P.winding q₀ :=
      Pick.winding_const_of_isPreconnected P (connectedComponentIn_subset _ _)
        isPreconnected_connectedComponentIn (mem_connectedComponentIn hqb) hq₀comp
    exact hqw (hconst.trans (hR q₀ hq₀far))

/-- A root in the bounded complementary component of an actual signed agreement
circuit supplies the literal graph-separation certificate used by the wired arm. -/
theorem circuitSeparates_of_mem_boundedComplementInterior
    {h : ℤ × ℤ → ℤ} {κ : ℤ} {seed : ℤ × ℤ} {γ : List (ℤ × ℤ)} {r R : ℕ}
    (C : SignedAgreementCircuit h κ γ) (hann : CircuitInAnnulus seed r R γ)
    (hseed : Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon C)) :
    CircuitSeparates h seed γ R := by
  have hw : (agreementCircuitPolygon C).winding (Pick.toReal seed) ≠ 0 :=
    ((mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon C)
      (agreementCircuitPolygon_isSimple C) (Pick.toReal seed)).mp hseed).2
  intro z hz hp
  apply hw
  exact (winding_eq_of_eqvGen_avoidingOddStep_source C hp).trans
    (winding_eq_zero_of_outside_source C hann hz)

/-- The source-shaped `AltCircuit₂` circuit data: a positive outer agreement
circuit and a negative inner one in the same annulus, with the root in the
inner bounded side and the nested bounded sides ordered from outside to inside. -/
structure JordanNestedAlternatingCircuits (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (r R : ℕ) where
  outer : List (ℤ × ℤ)
  inner : List (ℤ × ℤ)
  outer_ann : CircuitInAnnulus seed r R outer
  inner_ann : CircuitInAnnulus seed r R inner
  outer_signed : SignedAgreementCircuit h 1 outer
  inner_signed : SignedAgreementCircuit h (-1) inner
  inner_inside : Pick.toReal seed ∈
    boundedComplementInterior (agreementCircuitPolygon inner_signed)
  nested : boundedComplementInterior (agreementCircuitPolygon inner_signed) ⊆
    boundedComplementInterior (agreementCircuitPolygon outer_signed)

/-- Jordan-nested source circuits yield exactly the cut-certified alternating
circuit event. In particular, the negative circuit is the inner/trapping one. -/
theorem alternatingCutCircuits_of_jordanNestedAlternatingCircuits
    {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ} {r R : ℕ}
    (A : JordanNestedAlternatingCircuits h seed r R) :
    AlternatingCutCircuits h seed r R := by
  refine ⟨A.outer, A.inner, A.outer_ann, A.inner_ann, A.outer_signed,
    A.inner_signed, disjoint_signedAgreementCircuit_one_neg_one A.outer_signed
      A.inner_signed, ?_, ?_⟩
  · exact circuitSeparates_of_mem_boundedComplementInterior A.outer_signed A.outer_ann
      (A.nested A.inner_inside)
  · exact circuitSeparates_of_mem_boundedComplementInterior A.inner_signed A.inner_ann
      A.inner_inside

end SquareIce
