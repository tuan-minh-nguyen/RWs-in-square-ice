import SquareIce.Components.FourTorusFrozenBranchCore

/-!
# Exact final-vertical-unequal branch of the four-torus frozen classes

The horizontal neighbours and `o21` all equal `a`; only `o23` differs.
The remaining independent fields are exactly those of the legal-target tree.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume
open scoped BigOperators

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
namespace FourData

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def mkLastVerticalUnequalOddRow (a b : ℤ) (r : List ℤ) : List ℤ :=
  match r with
  | [o2, o4, o6, o7] => [a, a, o2, a, o4, b, o6, o7]
  | _ => []

/-- This tree has `2 * 5 * (2 * 2 * 6^2) = 1440` odd rows. -/
def lastVerticalUnequalOddRows : List (List ℤ) :=
  originOddValues.flatMap (fun a =>
    (oddValues.filter (fun b => decide (b ≠ a))).flatMap (fun b =>
      legalRemainingRows.map (mkLastVerticalUnequalOddRow a b)))

def lastVerticalUnequalDataList : List FourData :=
  lastVerticalUnequalOddRows.flatMap (fun o => (evenRows o).map (mkData o))

/-- Membership equivalence with the original complete pruned search tree. -/
lemma mem_lastVerticalUnequalDataList_iff (d : FourData) :
    d ∈ lastVerticalUnequalDataList ↔
      d ∈ prunedData ∧ LastVerticalUnequalBranch d := by
  constructor
  · intro hd
    rcases List.mem_flatMap.mp hd with ⟨o, ho, hd⟩
    rcases List.mem_flatMap.mp ho with ⟨a, ha, ho⟩
    rcases List.mem_flatMap.mp ho with ⟨b, hb, ho⟩
    rcases List.mem_map.mp ho with ⟨r, hr, rfl⟩
    have hrs := (mem_cartesian legalRemainingDomains r).mp hr
    have hrlen : r.length = 4 := by simpa [legalRemainingDomains] using hrs.length_eq
    match r, hrlen with
    | [o2, o4, o6, o7], _ =>
      rcases List.mem_map.mp hd with ⟨e, he, rfl⟩
      simp only [legalRemainingDomains, List.forall₂_cons] at hrs
      rcases hrs with ⟨h2, h4, h6, h7, _⟩
      have hb' := List.mem_filter.mp hb
      have hbne : b ≠ a := by simpa using hb'.2
      have hpruned : mkLastVerticalUnequalOddRow a b [o2, o4, o6, o7] ∈
          prunedOddRows := by
        apply (mem_cartesian _ _).mpr
        simp only [prunedOddDomains, List.forall₂_cons, mkLastVerticalUnequalOddRow]
        exact ⟨ha, ha, h2, originOdd_mem_oddValues ha, h4, hb'.1, h6, h7, by simp⟩
      have hdp : mkData (mkLastVerticalUnequalOddRow a b [o2, o4, o6, o7]) e ∈
          prunedData := by
        apply List.mem_flatMap.mpr
        exact ⟨_, hpruned, List.mem_map.mpr ⟨e, he, rfl⟩⟩
      have hee := evenRow_spec (by rfl : (mkLastVerticalUnequalOddRow a b
          [o2, o4, o6, o7]).length = 8) he
      have helen : e.length = 8 := hee.length_eq.trans (evenDomains_length (by rfl))
      match e, helen with
      | [e0, e1, e2, e3, e4, e5, e6, e7], _ =>
        exact ⟨hdp, rfl, rfl, hbne⟩
  · rintro ⟨hd, hl⟩
    rcases List.mem_flatMap.mp hd with ⟨o, ho, hd⟩
    rcases List.mem_map.mp hd with ⟨e, he, rfl⟩
    have hos := (mem_cartesian prunedOddDomains o).mp ho
    have holen : o.length = 8 := by simpa [prunedOddDomains] using hos.length_eq
    have hes := evenRow_spec holen he
    have helen : e.length = 8 := hes.length_eq.trans (evenDomains_length holen)
    apply List.mem_flatMap.mpr
    match o, holen with
    | [o0, o1, o2, o3, o4, o5, o6, o7], _ =>
      match e, helen with
      | [e0, e1, e2, e3, e4, e5, e6, e7], _ =>
        simp only [prunedOddDomains, List.forall₂_cons] at hos
        rcases hos with ⟨h0, h1, h2, h3, h4, h5, h6, h7, _⟩
        change o0 = o1 ∧ o3 = o1 ∧ o5 ≠ o1 at hl
        refine ⟨_, ?_, List.mem_map.mpr ⟨[e0, e1, e2, e3, e4, e5, e6, e7], he, rfl⟩⟩
        apply List.mem_flatMap.mpr
        refine ⟨o1, h1, ?_⟩
        apply List.mem_flatMap.mpr
        refine ⟨o5, List.mem_filter.mpr ⟨h5, by simpa using hl.2.2⟩,
          List.mem_map.mpr ?_⟩
        refine ⟨[o2, o4, o6, o7], ?_, ?_⟩
        · apply (mem_cartesian _ _).mpr
          simp only [legalRemainingDomains, List.forall₂_cons]
          exact ⟨h2, h4, h6, h7, by simp⟩
        · simp [mkLastVerticalUnequalOddRow, hl.1, hl.2.1]

lemma mem_lastVerticalUnequalPlusDataList_iff (d : FourData) :
    d ∈ (plusPart lastVerticalUnequalDataList).toFinset ↔
      d ∈ prunedData ∧ LastVerticalUnequalBranch d ∧ PlusTargetData d := by
  simp only [List.mem_toFinset, plusPart, List.mem_filter,
    mem_lastVerticalUnequalDataList_iff, decide_eq_true_eq, and_assoc]

lemma mem_lastVerticalUnequalMinusDataList_iff (d : FourData) :
    d ∈ (minusPart lastVerticalUnequalDataList).toFinset ↔
      d ∈ prunedData ∧ LastVerticalUnequalBranch d ∧ MinusTargetData d := by
  simp only [List.mem_toFinset, minusPart, List.mem_filter,
    mem_lastVerticalUnequalDataList_iff, decide_eq_true_eq, and_assoc]

lemma lastVerticalUnequalPlus_certificate :
    (plusPart lastVerticalUnequalDataList).Nodup ∧
      (plusPart lastVerticalUnequalDataList).length = 62 := by
  decide +kernel

lemma lastVerticalUnequalMinus_certificate :
    (minusPart lastVerticalUnequalDataList).Nodup ∧
      (minusPart lastVerticalUnequalDataList).length = 28 := by
  decide +kernel

lemma lastVerticalUnequalPlus_nodup : (plusPart lastVerticalUnequalDataList).Nodup :=
  lastVerticalUnequalPlus_certificate.1

lemma lastVerticalUnequalPlus_length : (plusPart lastVerticalUnequalDataList).length = 62 :=
  lastVerticalUnequalPlus_certificate.2

lemma lastVerticalUnequalMinus_nodup : (minusPart lastVerticalUnequalDataList).Nodup :=
  lastVerticalUnequalMinus_certificate.1

lemma lastVerticalUnequalMinus_length : (minusPart lastVerticalUnequalDataList).length = 28 :=
  lastVerticalUnequalMinus_certificate.2

lemma valid_of_mem_lastVerticalUnequalPlus {d : FourData}
    (hd : d ∈ (plusPart lastVerticalUnequalDataList).toFinset) : Valid d :=
  (mem_prunedData_iff_valid d).mp ((mem_lastVerticalUnequalPlusDataList_iff d).mp hd).1

lemma valid_of_mem_lastVerticalUnequalMinus {d : FourData}
    (hd : d ∈ (minusPart lastVerticalUnequalDataList).toFinset) : Valid d :=
  (mem_prunedData_iff_valid d).mp ((mem_lastVerticalUnequalMinusDataList_iff d).mp hd).1

noncomputable def lastVerticalFrozenPlusFourEquiv :
    {h : TorusHeight 4 // h ∈ frozenPlusBranch LastVerticalUnequalBranch} ≃
      {d : FourData // d ∈ (plusPart lastVerticalUnequalDataList).toFinset} where
  toFun h := ⟨dataOf h.1, (mem_frozenPlusBranch_iff_dataOf
    (fun _ hd => not_legalTargetData_of_lastVertical hd)
    mem_lastVerticalUnequalPlusDataList_iff h.1).mp h.2⟩
  invFun d := ⟨height d.1 (valid_of_mem_lastVerticalUnequalPlus d.2), by
    simp only [frozenPlusBranch, Finset.mem_filter]
    have hc := (mem_lastVerticalUnequalPlusDataList_iff d.1).mp d.2
    exact ⟨(mem_frozenPlus_height_iff d.1 _).mpr
      ⟨not_legalTargetData_of_lastVertical hc.2.1, hc.2.2⟩, hc.2.1⟩⟩
  left_inv h := by
    apply Subtype.ext
    exact height_dataOf h.1
  right_inv d := by
    apply Subtype.ext
    exact dataOf_height d.1 (valid_of_mem_lastVerticalUnequalPlus d.2)

noncomputable def lastVerticalFrozenMinusFourEquiv :
    {h : TorusHeight 4 // h ∈ frozenMinusBranch LastVerticalUnequalBranch} ≃
      {d : FourData // d ∈ (minusPart lastVerticalUnequalDataList).toFinset} where
  toFun h := ⟨dataOf h.1, (mem_frozenMinusBranch_iff_dataOf
    (fun _ hd => not_legalTargetData_of_lastVertical hd)
    mem_lastVerticalUnequalMinusDataList_iff h.1).mp h.2⟩
  invFun d := ⟨height d.1 (valid_of_mem_lastVerticalUnequalMinus d.2), by
    simp only [frozenMinusBranch, Finset.mem_filter]
    have hc := (mem_lastVerticalUnequalMinusDataList_iff d.1).mp d.2
    exact ⟨(mem_frozenMinus_height_iff d.1 _).mpr
      ⟨not_legalTargetData_of_lastVertical hc.2.1, hc.2.2⟩, hc.2.1⟩⟩
  left_inv h := by
    apply Subtype.ext
    exact height_dataOf h.1
  right_inv d := by
    apply Subtype.ext
    exact dataOf_height d.1 (valid_of_mem_lastVerticalUnequalMinus d.2)

/-- Exact cardinality of the final-vertical-unequal frozen-plus branch. -/
theorem card_lastVerticalFrozenPlus_four :
    (frozenPlusBranch LastVerticalUnequalBranch).card = 62 := by
  rw [← Fintype.card_coe, Fintype.card_congr lastVerticalFrozenPlusFourEquiv]
  rw [Fintype.card_coe, List.toFinset_card_of_nodup lastVerticalUnequalPlus_nodup]
  exact lastVerticalUnequalPlus_length

/-- Exact cardinality of the final-vertical-unequal frozen-minus branch. -/
theorem card_lastVerticalFrozenMinus_four :
    (frozenMinusBranch LastVerticalUnequalBranch).card = 28 := by
  rw [← Fintype.card_coe, Fintype.card_congr lastVerticalFrozenMinusFourEquiv]
  rw [Fintype.card_coe, List.toFinset_card_of_nodup lastVerticalUnequalMinus_nodup]
  exact lastVerticalUnequalMinus_length

end FourData
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
