import SquareIce.BetheAnsatz.PeriodicWeights
import SquareIce.SixVertex.TransferMatrix
import Mathlib.LinearAlgebra.Matrix.Reindex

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

private theorem cnt_compl_add {N : ℕ} (x : Finset (Fin N)) (t : Fin N) :
    cnt xᶜ t + cnt x t = t.val+1 := by
  have h₁ : xᶜ.filter (· ≤ t) = Finset.Iic t \ x := by ext i; simp [and_comm]
  have h₂ : x.filter (· ≤ t) = Finset.Iic t ∩ x := by ext i; simp [and_comm]
  rw [cnt,cnt,h₁,h₂,Finset.card_sdiff_add_card_inter,Fin.card_Iic]

private theorem interlacedLE_compl_iff {N : ℕ} (x y : Finset (Fin N)) :
    InterlacedLE xᶜ yᶜ ↔ InterlacedLE y x := by
  rw [interlacedLE_iff,interlacedLE_iff]
  have hx : x.card ≤ N := by simpa using Finset.card_le_card (Finset.subset_univ x)
  have hy : y.card ≤ N := by simpa using Finset.card_le_card (Finset.subset_univ y)
  simp only [Finset.card_compl,Fintype.card_fin]
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨by omega,fun t => ?_⟩
    have hh := h t
    have hxt := cnt_compl_add x t
    have hyt := cnt_compl_add y t
    omega
  · rintro ⟨hc,h⟩
    refine ⟨by omega,fun t => ?_⟩
    have hh := h t
    have hxt := cnt_compl_add x t
    have hyt := cnt_compl_add y t
    omega

theorem interlaced_compl_iff {N : ℕ} (x y : Finset (Fin N)) :
    Interlaced xᶜ yᶜ ↔ Interlaced x y := by
  simp only [Interlaced,interlacedLE_compl_iff,or_comm]

theorem transferMatrix_one_compl {N : ℕ} (x y : Finset (Fin N)) :
    transferMatrix N 1 xᶜ yᶜ = transferMatrix N 1 x y := by
  have hc : xᶜ=yᶜ ↔ x=y := by
    constructor
    · intro h
      simpa only [compl_compl] using congrArg (fun s : Finset (Fin N) => sᶜ) h
    · exact congrArg (fun s : Finset (Fin N) => sᶜ)
  simp only [transferMatrix,hc,interlaced_compl_iff,one_pow]

def rowSectorComplementEquiv {N n : ℕ} (hn : n ≤ N) : RowSector N n ≃ RowSector N (N-n) where
  toFun x := ⟨x.valᶜ,by simp only [Finset.card_compl,Fintype.card_fin,x.property]⟩
  invFun x := ⟨x.valᶜ,by simp only [Finset.card_compl,Fintype.card_fin,x.property,Nat.sub_sub_self hn]⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

theorem sectorTransferMatrix_one_compl {N n : ℕ} (hn : n ≤ N) (x y : RowSector N n) :
    sectorTransferMatrix N (N-n) 1 (rowSectorComplementEquiv hn x) (rowSectorComplementEquiv hn y) =
      sectorTransferMatrix N n 1 x y := transferMatrix_one_compl x.val y.val

private theorem radius_greatest_abs_spectrum {N n : ℕ} [Nonempty (RowSector N n)] :
    IsGreatest ((fun t : ℝ => |t|) '' spectrum ℝ (sectorTransferMatrix N n 1))
      (sectorSpectralRadius N n 1) := by
  let hA := sectorTransferMatrix_isHermitian N n 1
  have he : spectrum ℝ (sectorTransferMatrix N n 1) = Set.range hA.eigenvalues := by
    simpa only [RCLike.ofReal_real_eq_id,Set.image_id] using hA.spectrum_eq_image_range
  rw [he]
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => |hA.eigenvalues j|)
  refine ⟨⟨hA.eigenvalues i,⟨i,rfl⟩,hi.symm⟩,?_⟩
  rintro t ⟨u,⟨j,rfl⟩,rfl⟩
  exact Finset.le_sup' (fun j => |hA.eigenvalues j|) (mem_univ j)

theorem sectorSpectralRadius_one_compl {N n : ℕ} (hn : n ≤ N)
    [Nonempty (RowSector N n)] [Nonempty (RowSector N (N-n))] :
    sectorSpectralRadius N (N-n) 1 = sectorSpectralRadius N n 1 := by
  let e := rowSectorComplementEquiv hn
  have he : Matrix.reindexAlgEquiv ℝ ℝ e (sectorTransferMatrix N n 1) =
      sectorTransferMatrix N (N-n) 1 := by
    ext x y
    change sectorTransferMatrix N n 1 (e.symm x) (e.symm y) = _
    have hh := (sectorTransferMatrix_one_compl hn (e.symm x) (e.symm y)).symm
    change _ = sectorTransferMatrix N (N-n) 1 (e (e.symm x)) (e (e.symm y)) at hh
    simpa only [Equiv.apply_symm_apply] using hh
  have hs : spectrum ℝ (sectorTransferMatrix N (N-n) 1) =
      spectrum ℝ (sectorTransferMatrix N n 1) := by
    rw [←he]
    exact AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℝ ℝ e) _
  have h₁ := radius_greatest_abs_spectrum (N := N) (n := n)
  have h₂ := radius_greatest_abs_spectrum (N := N) (n := N-n)
  rw [hs] at h₂
  exact h₂.unique h₁

end
end SquareIce.SixVertexBethe
