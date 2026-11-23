import SquareIce.Components.FourTorusFrozenBranchCore

/-!
# Exact first-vertical-unequal branch of the four-torus frozen classes

Here the horizontal target neighbours agree with `a`, while `o21 ≠ a`.
This branch is disjoint from the horizontal-unequal and final-vertical branches.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume
open scoped BigOperators

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
namespace FourData

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Independent fields after `a` and `o21`: `(o01,o03,o23,o12,o32)`. -/
def fiveRemainingDomains : List (List ℤ) :=
  [originOddValues, originOddValues, oddValues, oddValues, oddValues]

def fiveRemainingRows : List (List ℤ) := cartesian fiveRemainingDomains

def mkVerticalUnequalOddRow (a b : ℤ) (r : List ℤ) : List ℤ :=
  match r with
  | [o2, o4, o5, o6, o7] => [a, a, o2, b, o4, o5, o6, o7]
  | _ => []

/-- This tree has `2 * 5 * (2 * 2 * 6^3) = 8640` odd rows. -/
def verticalUnequalOddRows : List (List ℤ) :=
  originOddValues.flatMap (fun a =>
    (oddValues.filter (fun b => decide (b ≠ a))).flatMap (fun b =>
      fiveRemainingRows.map (mkVerticalUnequalOddRow a b)))

def verticalUnequalDataList : List FourData :=
  verticalUnequalOddRows.flatMap (fun o => (evenRows o).map (mkData o))

/-- Membership equivalence with the original complete pruned search tree. -/
lemma mem_verticalUnequalDataList_iff (d : FourData) :
    d ∈ verticalUnequalDataList ↔ d ∈ prunedData ∧ VerticalUnequalBranch d := by
  constructor
  · intro hd
    rcases List.mem_flatMap.mp hd with ⟨o, ho, hd⟩
    rcases List.mem_flatMap.mp ho with ⟨a, ha, ho⟩
    rcases List.mem_flatMap.mp ho with ⟨b, hb, ho⟩
    rcases List.mem_map.mp ho with ⟨r, hr, rfl⟩
    have hrs := (mem_cartesian fiveRemainingDomains r).mp hr
    have hrlen : r.length = 5 := by simpa [fiveRemainingDomains] using hrs.length_eq
    match r, hrlen with
    | [o2, o4, o5, o6, o7], _ =>
      rcases List.mem_map.mp hd with ⟨e, he, rfl⟩
      simp only [fiveRemainingDomains, List.forall₂_cons] at hrs
      rcases hrs with ⟨h2, h4, h5, h6, h7, _⟩
      have hb' := List.mem_filter.mp hb
      have hbne : b ≠ a := by simpa using hb'.2
      have hpruned : mkVerticalUnequalOddRow a b [o2, o4, o5, o6, o7] ∈
          prunedOddRows := by
        apply (mem_cartesian _ _).mpr
        simp only [prunedOddDomains, List.forall₂_cons, mkVerticalUnequalOddRow]
        exact ⟨ha, ha, h2, hb'.1, h4, h5, h6, h7, by simp⟩
      have hdp : mkData (mkVerticalUnequalOddRow a b [o2, o4, o5, o6, o7]) e ∈
          prunedData := by
        apply List.mem_flatMap.mpr
        exact ⟨_, hpruned, List.mem_map.mpr ⟨e, he, rfl⟩⟩
      have hee := evenRow_spec (by rfl : (mkVerticalUnequalOddRow a b
          [o2, o4, o5, o6, o7]).length = 8) he
      have helen : e.length = 8 := hee.length_eq.trans (evenDomains_length (by rfl))
      match e, helen with
      | [e0, e1, e2, e3, e4, e5, e6, e7], _ =>
        exact ⟨hdp, rfl, hbne⟩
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
        change o0 = o1 ∧ o3 ≠ o1 at hl
        refine ⟨_, ?_, List.mem_map.mpr ⟨[e0, e1, e2, e3, e4, e5, e6, e7], he, rfl⟩⟩
        apply List.mem_flatMap.mpr
        refine ⟨o1, h1, ?_⟩
        apply List.mem_flatMap.mpr
        refine ⟨o3, List.mem_filter.mpr ⟨h3, by simpa using hl.2⟩,
          List.mem_map.mpr ?_⟩
        refine ⟨[o2, o4, o5, o6, o7], ?_, ?_⟩
        · apply (mem_cartesian _ _).mpr
          simp only [fiveRemainingDomains, List.forall₂_cons]
          exact ⟨h2, h4, h5, h6, h7, by simp⟩
        · simp [mkVerticalUnequalOddRow, hl.1]

lemma mem_verticalUnequalPlusDataList_iff (d : FourData) :
    d ∈ (plusPart verticalUnequalDataList).toFinset ↔
      d ∈ prunedData ∧ VerticalUnequalBranch d ∧ PlusTargetData d := by
  simp only [List.mem_toFinset, plusPart, List.mem_filter,
    mem_verticalUnequalDataList_iff, decide_eq_true_eq, and_assoc]

lemma mem_verticalUnequalMinusDataList_iff (d : FourData) :
    d ∈ (minusPart verticalUnequalDataList).toFinset ↔
      d ∈ prunedData ∧ VerticalUnequalBranch d ∧ MinusTargetData d := by
  simp only [List.mem_toFinset, minusPart, List.mem_filter,
    mem_verticalUnequalDataList_iff, decide_eq_true_eq, and_assoc]

lemma verticalUnequalPlus_certificate :
    (plusPart verticalUnequalDataList).Nodup ∧
      (plusPart verticalUnequalDataList).length = 108 := by
  decide +kernel

lemma verticalUnequalMinus_certificate :
    (minusPart verticalUnequalDataList).Nodup ∧
      (minusPart verticalUnequalDataList).length = 40 := by
  decide +kernel

lemma verticalUnequalPlus_nodup : (plusPart verticalUnequalDataList).Nodup :=
  verticalUnequalPlus_certificate.1

lemma verticalUnequalPlus_length : (plusPart verticalUnequalDataList).length = 108 :=
  verticalUnequalPlus_certificate.2

lemma verticalUnequalMinus_nodup : (minusPart verticalUnequalDataList).Nodup :=
  verticalUnequalMinus_certificate.1

lemma verticalUnequalMinus_length : (minusPart verticalUnequalDataList).length = 40 :=
  verticalUnequalMinus_certificate.2

lemma valid_of_mem_verticalUnequalPlus {d : FourData}
    (hd : d ∈ (plusPart verticalUnequalDataList).toFinset) : Valid d :=
  (mem_prunedData_iff_valid d).mp ((mem_verticalUnequalPlusDataList_iff d).mp hd).1

lemma valid_of_mem_verticalUnequalMinus {d : FourData}
    (hd : d ∈ (minusPart verticalUnequalDataList).toFinset) : Valid d :=
  (mem_prunedData_iff_valid d).mp ((mem_verticalUnequalMinusDataList_iff d).mp hd).1

noncomputable def verticalFrozenPlusFourEquiv :
    {h : TorusHeight 4 // h ∈ frozenPlusBranch VerticalUnequalBranch} ≃
      {d : FourData // d ∈ (plusPart verticalUnequalDataList).toFinset} where
  toFun h := ⟨dataOf h.1, (mem_frozenPlusBranch_iff_dataOf
    (fun _ hd => not_legalTargetData_of_vertical hd)
    mem_verticalUnequalPlusDataList_iff h.1).mp h.2⟩
  invFun d := ⟨height d.1 (valid_of_mem_verticalUnequalPlus d.2), by
    simp only [frozenPlusBranch, Finset.mem_filter]
    have hc := (mem_verticalUnequalPlusDataList_iff d.1).mp d.2
    exact ⟨(mem_frozenPlus_height_iff d.1 _).mpr
      ⟨not_legalTargetData_of_vertical hc.2.1, hc.2.2⟩, hc.2.1⟩⟩
  left_inv h := by
    apply Subtype.ext
    exact height_dataOf h.1
  right_inv d := by
    apply Subtype.ext
    exact dataOf_height d.1 (valid_of_mem_verticalUnequalPlus d.2)

noncomputable def verticalFrozenMinusFourEquiv :
    {h : TorusHeight 4 // h ∈ frozenMinusBranch VerticalUnequalBranch} ≃
      {d : FourData // d ∈ (minusPart verticalUnequalDataList).toFinset} where
  toFun h := ⟨dataOf h.1, (mem_frozenMinusBranch_iff_dataOf
    (fun _ hd => not_legalTargetData_of_vertical hd)
    mem_verticalUnequalMinusDataList_iff h.1).mp h.2⟩
  invFun d := ⟨height d.1 (valid_of_mem_verticalUnequalMinus d.2), by
    simp only [frozenMinusBranch, Finset.mem_filter]
    have hc := (mem_verticalUnequalMinusDataList_iff d.1).mp d.2
    exact ⟨(mem_frozenMinus_height_iff d.1 _).mpr
      ⟨not_legalTargetData_of_vertical hc.2.1, hc.2.2⟩, hc.2.1⟩⟩
  left_inv h := by
    apply Subtype.ext
    exact height_dataOf h.1
  right_inv d := by
    apply Subtype.ext
    exact dataOf_height d.1 (valid_of_mem_verticalUnequalMinus d.2)

/-- Exact cardinality of the first-vertical-unequal frozen-plus branch. -/
theorem card_verticalFrozenPlus_four :
    (frozenPlusBranch VerticalUnequalBranch).card = 108 := by
  rw [← Fintype.card_coe, Fintype.card_congr verticalFrozenPlusFourEquiv]
  rw [Fintype.card_coe, List.toFinset_card_of_nodup verticalUnequalPlus_nodup]
  exact verticalUnequalPlus_length

/-- Exact cardinality of the first-vertical-unequal frozen-minus branch. -/
theorem card_verticalFrozenMinus_four :
    (frozenMinusBranch VerticalUnequalBranch).card = 40 := by
  rw [← Fintype.card_coe, Fintype.card_congr verticalFrozenMinusFourEquiv]
  rw [Fintype.card_coe, List.toFinset_card_of_nodup verticalUnequalMinus_nodup]
  exact verticalUnequalMinus_length

end FourData
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
