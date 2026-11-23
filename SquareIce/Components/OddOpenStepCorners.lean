import SquareIce.Components.AgreementComponents

/-!
# Local coordinates for the four actual open diagonal steps

The two even witnesses in `OddOpenStep` are eliminated in favour of the two
explicit opposite corners of the unit square.  This is only a coordinate
identity; no finiteness or probability assertion is hidden here.
-/

open Classical
namespace SquareIce

lemma oddOpenStep_add_one_one_iff {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    (hv : OddFace v) :
    OddOpenStep h v (v + (1, 1)) ↔
      evenSpin h (v + (1, 0)) ≠ evenSpin h (v + (0, 1)) := by
  constructor
  · rintro ⟨_hd, _hv, u, q, hu, hq, huv, huw, hqv, hqw, hs⟩
    have hcommon (a : ℤ × ℤ) (hav : Adjacent a v)
        (haw : Adjacent a (v + (1, 1))) :
        a = v + (1, 0) ∨ a = v + (0, 1) := by
      rcases hav with h | h | h | h <;> rcases haw with k | k | k | k <;>
        simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add,
          Prod.snd_zero, Prod.snd_one] at h k ⊢ <;> omega
    rcases hcommon u huv huw with rfl | rfl <;>
      rcases hcommon q hqv hqw with rfl | rfl <;>
      first | exact hs | exact hs.symm | exact (hs rfl).elim
  · intro hs
    have he1 : EvenFace (v + (1, 0)) :=
      evenFace_of_odd_adjacent (Or.inr (Or.inl rfl)) hv
    have he2 : EvenFace (v + (0, 1)) :=
      evenFace_of_odd_adjacent (Or.inr (Or.inr (Or.inr rfl))) hv
    exact ⟨Or.inl rfl, hv, v + (1, 0), v + (0, 1), he1, he2,
      Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl (by abel))),
      Or.inr (Or.inr (Or.inr rfl)), Or.inl (by abel), hs⟩

lemma oddOpenStep_add_one_neg_one_iff {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    (hv : OddFace v) :
    OddOpenStep h v (v + (1, -1)) ↔
      evenSpin h (v + (1, 0)) ≠ evenSpin h (v + (0, -1)) := by
  constructor
  · rintro ⟨_hd, _hv, u, q, hu, hq, huv, huw, hqv, hqw, hs⟩
    have hcommon (a : ℤ × ℤ) (hav : Adjacent a v)
        (haw : Adjacent a (v + (1, -1))) :
        a = v + (1, 0) ∨ a = v + (0, -1) := by
      rcases hav with h | h | h | h <;> rcases haw with k | k | k | k <;>
        simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
          Prod.snd_neg, Prod.snd_zero, Prod.snd_one] at h k ⊢ <;> omega
    rcases hcommon u huv huw with rfl | rfl <;>
      rcases hcommon q hqv hqw with rfl | rfl <;>
      first | exact hs | exact hs.symm | exact (hs rfl).elim
  · intro hs
    have he1 : EvenFace (v + (1, 0)) :=
      evenFace_of_odd_adjacent (Or.inr (Or.inl rfl)) hv
    have he2 : EvenFace (v + (0, -1)) :=
      evenFace_of_odd_adjacent (Or.inr (Or.inr (Or.inl (by abel)))) hv
    exact ⟨Or.inr (Or.inr (Or.inl rfl)), hv, v + (1, 0), v + (0, -1), he1, he2,
      Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr (by abel))),
      Or.inr (Or.inr (Or.inl (by abel))), Or.inl (by abel), hs⟩

lemma oddOpenStep_sub_one_one_iff {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    (hv : OddFace v) :
    OddOpenStep h v (v - (1, 1)) ↔
      evenSpin h (v - (1, 0)) ≠ evenSpin h (v - (0, 1)) := by
  have hbase : OddFace (v - (1, 1)) := oddFace_of_diagonal (Or.inr (Or.inl rfl)) hv
  constructor
  · intro hs
    have hs' := (oddOpenStep_add_one_one_iff (h := h) (v := v - (1, 1)) hbase).mp
      (by simpa using oddOpenStep_symm hs)
    apply Ne.symm
    convert hs' using 1 <;> apply congrArg (evenSpin h) <;> apply Prod.ext <;> simp
  · intro hs
    have hs' : OddOpenStep h (v - (1, 1)) ((v - (1, 1)) + (1, 1)) :=
      (oddOpenStep_add_one_one_iff hbase).mpr (by
        apply Ne.symm
        convert hs using 1 <;> apply congrArg (evenSpin h) <;> apply Prod.ext <;> simp)
    simpa using oddOpenStep_symm hs'

lemma oddOpenStep_sub_one_neg_one_iff {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    (hv : OddFace v) :
    OddOpenStep h v (v - (1, -1)) ↔
      evenSpin h (v - (1, 0)) ≠ evenSpin h (v + (0, 1)) := by
  have hbase : OddFace (v - (1, -1)) :=
    oddFace_of_diagonal (Or.inr (Or.inr (Or.inr rfl))) hv
  constructor
  · intro hs
    have hs' := (oddOpenStep_add_one_neg_one_iff (h := h) (v := v - (1, -1)) hbase).mp
      (by simpa using oddOpenStep_symm hs)
    apply Ne.symm
    convert hs' using 1 <;> apply congrArg (evenSpin h) <;> apply Prod.ext <;> simp
  · intro hs
    have hs' : OddOpenStep h (v - (1, -1)) ((v - (1, -1)) + (1, -1)) :=
      (oddOpenStep_add_one_neg_one_iff hbase).mpr (by
        apply Ne.symm
        convert hs using 1 <;> apply congrArg (evenSpin h) <;> apply Prod.ext <;> simp)
    simpa using oddOpenStep_symm hs'

end SquareIce
