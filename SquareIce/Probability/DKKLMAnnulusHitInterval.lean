import SquareIce.Probability.DKKLMSquareAnnulusOrder
import SquareIce.Probability.DKKLMAnnulusAlternatingSubpaths
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true

/-!
# The arms visiting a convex set

We join a path arriving at the set to a path leaving it by a segment
inside the set. Two paths avoiding the set are disjoint from this join.
The cyclic order of the three paths cannot change between the two
boundaries. We use this to show that the visits form a cyclic interval
in the proof of DKKLM, arXiv:2603.06268v1, (343).
-/

open Set
open scoped Classical unitInterval

namespace SquareIce

private theorem strictMono_three {ι : Type*} [Preorder ι] {a b c : ι}
    (hab : a < b) (hbc : b < c) :
    StrictMono (fun i : Fin 3 => ![a, b, c] i) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact hab
    | exact hbc
    | exact hab.trans hbc
    | exact False.elim ((by decide : ¬ _ < _) hij)

private theorem false_of_cyclicallyOrdered_swap {c : ℝ} (hc : 0 < c)
    {a b d : AddCircle c}
    (h : CyclicallyOrdered ![a, b, d]) (h' : CyclicallyOrdered ![a, d, b]) : False := by
  let _ : Fact (0 < c) := ⟨hc⟩
  obtain ⟨u, hu, hmono, hw⟩ := h
  obtain ⟨v, hv, hmono', hw'⟩ := h'
  have hm (i : Fin 3) : v i - v 0 + u 0 ∈ Ico (u 0) (u 0 + c) := by
    have hle := hmono'.monotone (show (0 : Fin 3) ≤ i from Nat.zero_le _)
    exact ⟨by linarith, by linarith [hw' i 0]⟩
  have hn (i : Fin 3) : u i ∈ Ico (u 0) (u 0 + c) :=
    ⟨hmono.monotone (show (0 : Fin 3) ≤ i from Nat.zero_le _), hw i 0⟩
  have h₁ : v 1 - v 0 + u 0 = u 2 := by
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (hm 1) (hn 2)).mp
    rw [AddCircle.coe_add, AddCircle.coe_sub, hv 1, hv 0, hu 0, hu 2]
    exact sub_add_cancel d a
  have h₂ : v 2 - v 0 + u 0 = u 1 := by
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (hm 2) (hn 1)).mp
    rw [AddCircle.coe_add, AddCircle.coe_sub, hv 2, hv 0, hu 0, hu 1]
    exact sub_add_cancel b a
  linarith [hmono (by decide : (1 : Fin 3) < 2), hmono' (by decide : (1 : Fin 3) < 2)]

private def threePaths
    {s₀ s₁ s₂ e₀ e₁ e₂ : ℝ × ℝ}
    (p₀ : Path s₀ e₀) (p₁ : Path s₁ e₁) (p₂ : Path s₂ e₂) (i : Fin 3) :
    Path (![s₀, s₁, s₂] i) (![e₀, e₁, e₂] i) :=
  Fin.cases p₀ (Fin.cases p₁ (Fin.cases p₂ (fun j => Fin.elim0 j))) i

private theorem exists_path_of_visits_convex {s e t f : ℝ × ℝ}
    (p : Path s e) (q : Path t f) {A : Set (ℝ × ℝ)}
    (hA : Convex ℝ A) (hp : (range p ∩ A).Nonempty) (hq : (range q ∩ A).Nonempty) :
    ∃ δ : Path s f, range δ ⊆ (range p ∪ A) ∪ range q := by
  obtain ⟨_, ⟨⟨u, rfl⟩, hu⟩⟩ := hp
  obtain ⟨_, ⟨⟨v, rfl⟩, hv⟩⟩ := hq
  let α : Path s (p u) :=
    (p.truncateOfLE u.2.1).cast (by simp) (by simp only [Path.extend_extends'])
  let β : Path (q v) f :=
    (q.truncateOfLE v.2.2).cast (by simp only [Path.extend_extends']) (by simp)
  refine ⟨(α.trans (Path.segment (p u) (q v))).trans β, ?_⟩
  rw [Path.trans_range, Path.trans_range, Path.range_segment]
  apply union_subset_union _ (by
    simpa only [β, Path.truncateOfLE, Path.cast_coe] using
      (q.truncate_range (t₀ := (v : ℝ)) (t₁ := (1 : ℝ))))
  apply union_subset_union _ (hA.segment_subset hu hv)
  simpa only [α, Path.truncateOfLE, Path.cast_coe] using
    (p.truncate_range (t₀ := (0 : ℝ)) (t₁ := (u : ℝ)))

/-- Once the cyclic listing is cut at an arm avoiding a convex set, every
arm between two visits in that listing also visits the set. -/
theorem nonempty_inter_of_between_visits_of_disjoint_nestedSquare_paths
    {ι : Type*} [LinearOrder ι] {x y : ℝ × ℝ} {r R : ℝ}
    (hr : 0 < r) (h : dist y x < R - r)
    {s e : ι → ℝ × ℝ} (γ : ∀ i, Path (s i) (e i))
    (hs : ∀ i, squareDistance x (s i) = r)
    (he : ∀ i, squareDistance y (e i) = R)
    (hγ : ∀ i z, z ∈ range (γ i) → r ≤ dist z x ∧ dist z y ≤ R)
    (hd : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))))
    (horder : CyclicallyOrdered
      (fun i => (↑(squareBoundaryArclength x r (s i) / r) : AddCircle (8 : ℝ))))
    {A : Set (ℝ × ℝ)} (hA : Convex ℝ A)
    (hAann : ∀ z ∈ A, r ≤ dist z x ∧ dist z y ≤ R)
    {a i j k : ι} (hai : a < i) (hik : i < k) (hkj : k < j)
    (ha : Disjoint (range (γ a)) A)
    (hi : (range (γ i) ∩ A).Nonempty) (hj : (range (γ j) ∩ A).Nonempty) :
    (range (γ k) ∩ A).Nonempty := by
  by_contra hk
  have hkA : Disjoint (range (γ k)) A := by
    by_contra hn
    exact hk (not_disjoint_iff_nonempty_inter.mp hn)
  obtain ⟨δ, hδ⟩ := exists_path_of_visits_convex (γ i) (γ j) hA hi hj
  have hδA : ∀ z ∈ range δ, r ≤ dist z x ∧ dist z y ≤ R := by
    intro z hz
    rcases hδ hz with (hz | hz) | hz
    · exact hγ i z hz
    · exact hAann z hz
    · exact hγ j z hz
  have hdis (v : ι) (hv : Disjoint (range (γ v)) A) (hvi : v ≠ i) (hvj : v ≠ j) :
      Disjoint (range (γ v)) (range δ) :=
    (Set.disjoint_union_right.mpr
      ⟨Set.disjoint_union_right.mpr ⟨hd hvi, hv⟩, hd hvj⟩).mono_right hδ
  have hda := hdis a ha hai.ne (hai.trans (hik.trans hkj)).ne
  have hdk := hdis k hkA hik.ne.symm hkj.ne
  have hak := hd (hai.trans hik).ne
  let Γ := threePaths (γ a) δ (γ k)
  have hΓ : ∀ n z, z ∈ range (Γ n) → r ≤ dist z x ∧ dist z y ≤ R := by
    intro n
    fin_cases n
    · exact hγ a
    · exact hδA
    · exact hγ k
  have hΓdis : Pairwise (fun n m => Disjoint (range (Γ n)) (range (Γ m))) := by
    intro n m hnm
    fin_cases n <;> fin_cases m <;> first
      | exact hda
      | exact hda.symm
      | exact hdk
      | exact hdk.symm
      | exact hak
      | exact hak.symm
      | exact (hnm rfl).elim
  let ar (z : ℝ × ℝ) : AddCircle (8 : ℝ) := ↑(squareBoundaryArclength x r z / r)
  let br (z : ℝ × ℝ) : AddCircle (8 : ℝ) := ↑(squareBoundaryArclength y R z / R)
  have hout : CyclicallyOrdered (fun n => br (e n)) :=
    (cyclicallyOrdered_iff_of_disjoint_nestedSquare_paths hr h γ hs he hγ hd).mp horder
  have hsΓ : ∀ n, squareDistance x (![s a, s i, s k] n) = r := by
    intro n
    fin_cases n
    · exact hs a
    · exact hs i
    · exact hs k
  have heΓ : ∀ n, squareDistance y (![e a, e j, e k] n) = R := by
    intro n
    fin_cases n
    · exact he a
    · exact he j
    · exact he k
  have hstart : CyclicallyOrdered (fun n : Fin 3 => ar (![s a, s i, s k] n)) := by
    have hh := horder.comp_strictMono (strictMono_three hai hik)
    convert hh using 1
    funext n
    fin_cases n <;> rfl
  have hfinish := (cyclicallyOrdered_iff_of_disjoint_nestedSquare_paths hr h Γ hsΓ heΓ
    hΓ hΓdis).mp hstart
  have htrue := hout.comp_strictMono (strictMono_three (hai.trans hik) hkj)
  have htrue' : CyclicallyOrdered ![br (e a), br (e k), br (e j)] := by
    convert htrue using 1
    funext n
    fin_cases n <;> rfl
  have hfinish' : CyclicallyOrdered ![br (e a), br (e j), br (e k)] := by
    convert hfinish using 1
    funext n
    fin_cases n <;> rfl
  exact false_of_cyclicallyOrdered_swap (by norm_num) htrue' hfinish'

/-- Among the arms visiting a convex set, there is a consecutive even
block containing all but at most one of the visits. -/
theorem exists_even_block_of_convex_visits
    {n : ℕ} {x y : ℝ × ℝ} {r R : ℝ}
    (hr : 0 < r) (h : dist y x < R - r)
    {s e : Fin (2 * n) → ℝ × ℝ} (γ : ∀ i, Path (s i) (e i))
    (hs : ∀ i, squareDistance x (s i) = r)
    (he : ∀ i, squareDistance y (e i) = R)
    (hγ : ∀ i z, z ∈ range (γ i) → r ≤ dist z x ∧ dist z y ≤ R)
    (hd : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))))
    (horder : CyclicallyOrdered
      (fun i => (↑(squareBoundaryArclength x r (s i) / r) : AddCircle (8 : ℝ))))
    {A : Set (ℝ × ℝ)} (hA : Convex ℝ A)
    (hAann : ∀ z ∈ A, r ≤ dist z x ∧ dist z y ≤ R) :
    ∃ (k : ℕ) (hkn : k ≤ n) (a : ℕ),
      (Finset.univ.filter fun i => (range (γ i) ∩ A).Nonempty).card ≤ 2 * k + 1 ∧
      ∀ j, (range (γ (SeparatedAnnulusGrid.cyclicArmBlock hkn a j)) ∩ A).Nonempty := by
  classical
  let visit (i : Fin (2 * n)) : Prop := (range (γ i) ∩ A).Nonempty
  let H := Finset.univ.filter visit
  change ∃ (k : ℕ) (hkn : k ≤ n) (a : ℕ),
    H.card ≤ 2 * k + 1 ∧ ∀ j, visit (SeparatedAnnulusGrid.cyclicArmBlock hkn a j)
  by_cases hH : H.Nonempty
  · by_cases hall : ∀ i, visit i
    · refine ⟨n, le_rfl, 0, ?_, fun j => hall _⟩
      have hsize := Finset.card_le_univ H
      rw [Fintype.card_fin] at hsize
      omega
    · obtain ⟨a, ha⟩ := not_forall.mp hall
      let _ : NeZero (2 * n) := ⟨(Nat.zero_lt_of_lt a.isLt).ne'⟩
      let S := Finset.univ.filter (fun j => visit (j + a))
      have hcard : S.card = H.card :=
        Finset.card_bijective (fun i => i + a) (Equiv.addRight a).bijective
          (by intro j; simp only [S, H, Finset.mem_filter, Finset.mem_univ, true_and])
      have hS : S.Nonempty := Finset.card_pos.mp (hcard.symm ▸ Finset.card_pos.mpr hH)
      have hmem (j : Fin (2 * n)) : j ∈ S ↔ visit (j + a) := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hzero : (0 : Fin (2 * n)) + a = a := by
        apply Fin.ext
        change (0 + a.val) % (2 * n) = a.val
        simp only [zero_add, Nat.mod_eq_of_lt a.isLt]
      have ha' : Disjoint (range (γ ((0 : Fin (2 * n)) + a))) A := by
        rw [hzero]
        by_contra hna
        exact ha (not_disjoint_iff_nonempty_inter.mp hna)
      have hb (j : Fin (2 * n)) (hj : j ∈ S) : 0 < j := by
        refine lt_of_le_of_ne (show (0 : Fin (2 * n)) ≤ j from Nat.zero_le _) ?_
        rintro rfl
        exact ha (by simpa only [hzero] using (hmem 0).mp hj)
      let lo := S.min' hS
      let hi := S.max' hS
      have hlo : lo ∈ S := S.min'_mem hS
      have hhi : hi ∈ S := S.max'_mem hS
      have hS_eq : S = Finset.Icc lo hi := by
        ext j
        constructor
        · intro hj
          exact Finset.mem_Icc.mpr ⟨S.min'_le j hj, S.le_max' j hj⟩
        · intro hj
          obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
          rcases h₁.eq_or_lt with rfl | hlt
          · exact hlo
          rcases h₂.eq_or_lt with rfl | hlt'
          · exact hhi
          apply (hmem j).mpr
          exact nonempty_inter_of_between_visits_of_disjoint_nestedSquare_paths hr h
            (fun t => γ (t + a)) (fun t => hs (t + a)) (fun t => he (t + a))
            (fun t => hγ (t + a)) (fun _ _ hne => hd (fun heq => hne (add_right_cancel heq)))
            (horder.rotate (by norm_num) a) hA hAann (hb lo hlo) hlt hlt'
            ha' ((hmem lo).mp hlo) ((hmem hi).mp hhi)
      let k := S.card / 2
      have hsize := Finset.card_le_univ S
      rw [Fintype.card_fin] at hsize
      have hkn : k ≤ n := by omega
      refine ⟨k, hkn, (lo + a).val, by omega, fun i => ?_⟩
      have hc : S.card = hi.val + 1 - lo.val := by rw [hS_eq, Fin.card_Icc]
      have hval : lo.val + i.val ≤ hi.val := by
        have hle : lo.val ≤ hi.val := S.min'_le hi hhi
        have hil := i.isLt
        omega
      let j : Fin (2 * n) := ⟨lo.val + i.val, hval.trans_lt hi.isLt⟩
      have hj : j ∈ S := by
        rw [hS_eq]
        exact Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, hval⟩
      let i' : Fin (2 * n) := ⟨i.val, i.isLt.trans_le (Nat.mul_le_mul_left 2 hkn)⟩
      have hsum : i' + lo = j := by
        apply Fin.ext
        change (i.val + lo.val) % (2 * n) = lo.val + i.val
        rw [Nat.add_comm i.val, Nat.mod_eq_of_lt j.isLt]
      have hj' : SeparatedAnnulusGrid.cyclicArmBlock hkn (lo + a).val i = j + a := by
        change i' + (lo + a) = j + a
        rw [← add_assoc, hsum]
      rw [hj']
      exact (hmem j).mp hj
  · have hzero : H.card = 0 := Finset.not_nonempty_iff_eq_empty.mp hH ▸ rfl
    exact ⟨0, Nat.zero_le n, 0, by simp only [hzero, mul_zero, zero_add, Nat.zero_le],
      fun j => Fin.elim0 j⟩

end SquareIce
