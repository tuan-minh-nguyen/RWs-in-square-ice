import SquareIce.BetheAnsatz.PeriodicWeights
import SquareIce.SixVertexTransferMatrix

set_option autoImplicit false
set_option warningAsError true

/-!
We identify the bit-state row matrix in the Bethe-vector construction with
our explicit interlacing matrix. At unit weights we prove the exact equality
of entries, including diagonal entries and the empty-width case.
-/

open Finset Matrix ASM.Paper.Ice ASM.Paper.RowTransfer
open SquareIce.Environment.Torus.SixVertexRowTrace
open scoped BigOperators Classical

namespace SquareIce.SixVertexBethe
noncomputable section

private theorem carryWeight_one (N : ℕ) (s t : Bits N) (h k : Bool) :
    carryWeight 1 N s t h k = if Carry N s t h k then 1 else 0 := by
  induction N generalizing h with
  | zero => cases h <;> cases k <;> norm_num [carryWeight,Carry,Matrix.one_apply]
  | succ N ih =>
    change (∑ p : Bool, vertex (1 : ℝ) 1 1 1 h s.1 p t.1 *
      carryWeight 1 N s.2 t.2 p k) = _
    rw [Fintype.sum_bool,ih,ih]
    cases h <;> cases hs : s.1 <;> cases ht : t.1 <;>
      simp [Carry,spin,vertex,hs,ht]

private theorem prefix_eq_cnt {N : ℕ} (s : Finset (Fin N)) (i : Fin N) :
    prefixCount s (i.val+1) = (cnt s i : ℤ) := by
  classical
  unfold prefixCount particle cnt
  simp only [Nat.cast_sum,Finset.card_eq_sum_ones,Nat.cast_one]
  rw [Finset.sum_filter]
  calc
    _ = ∑ j : Fin N, if j ∈ s then (if j ≤ i then (1 : ℤ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      have he : j.val < i.val+1 ↔ j ≤ i := by omega
      by_cases hj : j∈s <;> simp [hj,he]
    _ = _ := by rw [← Finset.sum_filter]; simp

private theorem prefix_interlaced_iff {N : ℕ} (s t : Finset (Fin N)) :
    InterlacedLE s t ↔ s.card=t.card ∧
      ∀ j ≤ N, prefixCount t j ≤ prefixCount s j ∧ prefixCount s j ≤ prefixCount t j+1 := by
  rw [interlacedLE_iff]
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨hc,fun j hj => ?_⟩
    cases j with
    | zero => simp [prefixCount]
    | succ j =>
      let i : Fin N := ⟨j,by omega⟩
      change prefixCount t (i.val+1) ≤ prefixCount s (i.val+1) ∧
        prefixCount s (i.val+1) ≤ prefixCount t (i.val+1)+1
      simpa only [prefix_eq_cnt] using
        (show (cnt t i : ℤ) ≤ cnt s i ∧ (cnt s i : ℤ) ≤ cnt t i+1 by
          exact_mod_cast h i)
  · rintro ⟨hc,h⟩
    refine ⟨hc,fun i => ?_⟩
    have hh := h (i.val+1) (by omega)
    rw [prefix_eq_cnt,prefix_eq_cnt] at hh
    exact_mod_cast hh

private theorem carry_false_iff {N : ℕ} (s t : Bits N) :
    Carry N s t false false ↔ InterlacedLE (bitState N s) (bitState N t) := by
  rw [carry_iff,prefix_interlaced_iff]
  simp only [changeAt,prefix_full,spin,Bool.false_eq_true,ite_false,sub_self,sub_eq_zero,Nat.cast_inj]
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨hc.symm,fun j hj => ?_⟩
    obtain ⟨p,hp⟩ := h j hj
    cases p <;> norm_num [spin] at hp <;> omega
  · rintro ⟨hc,h⟩
    refine ⟨hc.symm,fun j hj => ?_⟩
    obtain ⟨hl,hu⟩ := h j hj
    by_cases he : prefixCount (bitState N t) j = prefixCount (bitState N s) j
    · exact ⟨false,by simp [he]⟩
    · exact ⟨true,by norm_num [spin]; omega⟩

private theorem carry_true_iff {N : ℕ} (s t : Bits N) :
    Carry N s t true true ↔ InterlacedLE (bitState N t) (bitState N s) := by
  rw [carry_iff,prefix_interlaced_iff]
  simp only [changeAt,prefix_full,spin,ite_true,sub_self,sub_eq_zero,Nat.cast_inj]
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨hc,fun j hj => ?_⟩
    obtain ⟨p,hp⟩ := h j hj
    cases p <;> norm_num [spin] at hp <;> omega
  · rintro ⟨hc,h⟩
    refine ⟨hc,fun j hj => ?_⟩
    obtain ⟨hl,hu⟩ := h j hj
    by_cases he : prefixCount (bitState N t) j = prefixCount (bitState N s) j
    · exact ⟨true,by simp [he]⟩
    · exact ⟨false,by norm_num [spin]; omega⟩

private theorem interlacedLE_both {N : ℕ} (s t : Finset (Fin N))
    (h : InterlacedLE s t) (h' : InterlacedLE t s) : s=t := by
  apply particle_ext
  intro j
  have hp (k : ℕ) (hk : k ≤ N) : prefixCount s k=prefixCount t k := by
    obtain ⟨_,hh⟩ := (prefix_interlaced_iff s t).mp h
    obtain ⟨_,hh'⟩ := (prefix_interlaced_iff t s).mp h'
    exact le_antisymm (hh' k hk).1 (hh k hk).1
  have h₁ := hp (j.val+1) (by omega)
  have h₂ := hp j.val (by omega)
  have hsucc (u : Finset (Fin N)) : prefixCount u (j.val+1) = prefixCount u j.val+particle u j := by
    unfold prefixCount
    have he (i : Fin N) : (if i.val<j.val+1 then particle u i else 0) =
        (if i.val<j.val then particle u i else 0) + (if i=j then particle u j else 0) := by
      by_cases hij : i=j
      · subst i; simp
      · have hn : i.val≠j.val := fun he => hij (Fin.ext he)
        by_cases hl : i.val<j.val
        · simp [hij,hl,show i.val<j.val+1 from by omega]
        · simp [hij,hl,show ¬i.val<j.val+1 from by omega]
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    simp
  rw [hsucc,hsucc] at h₁
  omega

theorem cyclicWeight_one_eq_transferMatrix (N : ℕ) (s t : Bits N) :
    cyclicWeight 1 1 N s t = transferMatrix N 1 (bitState N s) (bitState N t) := by
  rw [cyclicWeight,carryWeight_one,carryWeight_one,carry_false_iff,carry_true_iff]
  unfold transferMatrix Interlaced
  by_cases he : bitState N s=bitState N t
  · rw [he]
    have hh : InterlacedLE (bitState N t) (bitState N t) :=
      (interlacedLE_iff ..).mpr ⟨rfl,fun _ => ⟨le_rfl,by omega⟩⟩
    norm_num [hh]
  · by_cases h₁ : InterlacedLE (bitState N s) (bitState N t) <;>
      by_cases h₂ : InterlacedLE (bitState N t) (bitState N s)
    · exact (he (interlacedLE_both _ _ h₁ h₂)).elim
    all_goals simp [he,h₁,h₂]

end
end SquareIce.SixVertexBethe
