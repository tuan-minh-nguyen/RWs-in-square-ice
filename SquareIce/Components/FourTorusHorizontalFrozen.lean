import SquareIce.Components.FourTorusFrozenBranchCore

/-!
# Exact horizontal-unequal branch of the four-torus frozen classes

The origin-pruned horizontal neighbours are in `{-1,1}`.  Enumerating their
two unequal ordered pairs avoids filtering the entire 990-height tree.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume
open scoped BigOperators

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
namespace FourData

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The only unequal ordered pairs of normalized origin neighbours. -/
def originUnequalPairs : List (ℤ × ℤ) := [(-1, 1), (1, -1)]

/-- Independent fields after the two horizontal values: `(o01,o03,o21,o23,o12,o32)`. -/
def sixRemainingDomains : List (List ℤ) :=
  [originOddValues, originOddValues, oddValues, oddValues, oddValues, oddValues]

def sixRemainingRows : List (List ℤ) := cartesian sixRemainingDomains

def mkHorizontalUnequalOddRow (a b : ℤ) (r : List ℤ) : List ℤ :=
  match r with
  | [o2, o4, o3, o5, o6, o7] => [a, b, o2, o3, o4, o5, o6, o7]
  | _ => []

/-- This tree has `2 * (2 * 2 * 6^4) = 10368` odd rows. -/
def horizontalUnequalOddRows : List (List ℤ) :=
  originUnequalPairs.flatMap (fun p =>
    sixRemainingRows.map (mkHorizontalUnequalOddRow p.1 p.2))

def horizontalUnequalDataList : List FourData :=
  horizontalUnequalOddRows.flatMap (fun o => (evenRows o).map (mkData o))

lemma originUnequalPair_mem {p : ℤ × ℤ} (hp : p ∈ originUnequalPairs) :
    p.1 ∈ originOddValues ∧ p.2 ∈ originOddValues ∧ p.1 ≠ p.2 := by
  simp only [originUnequalPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> simp +decide

/-- Membership equivalence with the original complete pruned search tree. -/
lemma mem_horizontalUnequalDataList_iff (d : FourData) :
    d ∈ horizontalUnequalDataList ↔ d ∈ prunedData ∧ HorizontalUnequalBranch d := by
  constructor
  · intro hd
    rcases List.mem_flatMap.mp hd with ⟨o, ho, hd⟩
    rcases List.mem_flatMap.mp ho with ⟨p, hp, ho⟩
    rcases List.mem_map.mp ho with ⟨r, hr, rfl⟩
    have hrs := (mem_cartesian sixRemainingDomains r).mp hr
    have hrlen : r.length = 6 := by simpa [sixRemainingDomains] using hrs.length_eq
    match r, hrlen with
    | [o2, o4, o3, o5, o6, o7], _ =>
      rcases List.mem_map.mp hd with ⟨e, he, rfl⟩
      simp only [sixRemainingDomains, List.forall₂_cons] at hrs
      rcases hrs with ⟨h2, h4, h3, h5, h6, h7, _⟩
      obtain ⟨hp0, hp1, hpne⟩ := originUnequalPair_mem hp
      have hpruned : mkHorizontalUnequalOddRow p.1 p.2 [o2, o4, o3, o5, o6, o7] ∈
          prunedOddRows := by
        apply (mem_cartesian _ _).mpr
        simp only [prunedOddDomains, List.forall₂_cons, mkHorizontalUnequalOddRow]
        exact ⟨hp0, hp1, h2, h3, h4, h5, h6, h7, by simp⟩
      have hdp : mkData (mkHorizontalUnequalOddRow p.1 p.2
          [o2, o4, o3, o5, o6, o7]) e ∈ prunedData := by
        apply List.mem_flatMap.mpr
        exact ⟨_, hpruned, List.mem_map.mpr ⟨e, he, rfl⟩⟩
      have hee := evenRow_spec (by rfl : (mkHorizontalUnequalOddRow p.1 p.2
          [o2, o4, o3, o5, o6, o7]).length = 8) he
      have helen : e.length = 8 := hee.length_eq.trans (evenDomains_length (by rfl))
      match e, helen with
      | [e0, e1, e2, e3, e4, e5, e6, e7], _ =>
        exact ⟨hdp, hpne⟩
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
        change o0 ≠ o1 at hl
        refine ⟨_, ?_, List.mem_map.mpr ⟨[e0, e1, e2, e3, e4, e5, e6, e7], he, rfl⟩⟩
        apply List.mem_flatMap.mpr
        refine ⟨(o0, o1), ?_, List.mem_map.mpr ?_⟩
        · simp only [originUnequalPairs, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq]
          simp only [originOddValues, List.mem_cons, List.not_mem_nil, or_false] at h0 h1
          omega
        · refine ⟨[o2, o4, o3, o5, o6, o7], ?_, rfl⟩
          apply (mem_cartesian _ _).mpr
          simp only [sixRemainingDomains, List.forall₂_cons]
          exact ⟨h2, h4, h3, h5, h6, h7, by simp⟩

lemma mem_horizontalUnequalPlusDataList_iff (d : FourData) :
    d ∈ (plusPart horizontalUnequalDataList).toFinset ↔
      d ∈ prunedData ∧ HorizontalUnequalBranch d ∧ PlusTargetData d := by
  simp only [List.mem_toFinset, plusPart, List.mem_filter,
    mem_horizontalUnequalDataList_iff, decide_eq_true_eq, and_assoc]

lemma mem_horizontalUnequalMinusDataList_iff (d : FourData) :
    d ∈ (minusPart horizontalUnequalDataList).toFinset ↔
      d ∈ prunedData ∧ HorizontalUnequalBranch d ∧ MinusTargetData d := by
  simp only [List.mem_toFinset, minusPart, List.mem_filter,
    mem_horizontalUnequalDataList_iff, decide_eq_true_eq, and_assoc]

/-- One shared kernel certificate for each sign in this branch. -/
lemma horizontalUnequalPlus_certificate :
    (plusPart horizontalUnequalDataList).Nodup ∧
      (plusPart horizontalUnequalDataList).length = 296 := by
  decide +kernel

lemma horizontalUnequalMinus_certificate :
    (minusPart horizontalUnequalDataList).Nodup ∧
      (minusPart horizontalUnequalDataList).length = 0 := by
  decide +kernel

lemma horizontalUnequalPlus_nodup : (plusPart horizontalUnequalDataList).Nodup :=
  horizontalUnequalPlus_certificate.1

lemma horizontalUnequalPlus_length : (plusPart horizontalUnequalDataList).length = 296 :=
  horizontalUnequalPlus_certificate.2

lemma horizontalUnequalMinus_nodup : (minusPart horizontalUnequalDataList).Nodup :=
  horizontalUnequalMinus_certificate.1

lemma horizontalUnequalMinus_length : (minusPart horizontalUnequalDataList).length = 0 :=
  horizontalUnequalMinus_certificate.2

lemma valid_of_mem_horizontalUnequalPlus {d : FourData}
    (hd : d ∈ (plusPart horizontalUnequalDataList).toFinset) : Valid d :=
  (mem_prunedData_iff_valid d).mp ((mem_horizontalUnequalPlusDataList_iff d).mp hd).1

lemma valid_of_mem_horizontalUnequalMinus {d : FourData}
    (hd : d ∈ (minusPart horizontalUnequalDataList).toFinset) : Valid d :=
  (mem_prunedData_iff_valid d).mp ((mem_horizontalUnequalMinusDataList_iff d).mp hd).1

noncomputable def horizontalFrozenPlusFourEquiv :
    {h : TorusHeight 4 // h ∈ frozenPlusBranch HorizontalUnequalBranch} ≃
      {d : FourData // d ∈ (plusPart horizontalUnequalDataList).toFinset} where
  toFun h := ⟨dataOf h.1, (mem_frozenPlusBranch_iff_dataOf
    (fun _ hd => not_legalTargetData_of_horizontal hd)
    mem_horizontalUnequalPlusDataList_iff h.1).mp h.2⟩
  invFun d := ⟨height d.1 (valid_of_mem_horizontalUnequalPlus d.2), by
    simp only [frozenPlusBranch, Finset.mem_filter]
    have hc := (mem_horizontalUnequalPlusDataList_iff d.1).mp d.2
    exact ⟨(mem_frozenPlus_height_iff d.1 _).mpr
      ⟨not_legalTargetData_of_horizontal hc.2.1, hc.2.2⟩, hc.2.1⟩⟩
  left_inv h := by
    apply Subtype.ext
    exact height_dataOf h.1
  right_inv d := by
    apply Subtype.ext
    exact dataOf_height d.1 (valid_of_mem_horizontalUnequalPlus d.2)

noncomputable def horizontalFrozenMinusFourEquiv :
    {h : TorusHeight 4 // h ∈ frozenMinusBranch HorizontalUnequalBranch} ≃
      {d : FourData // d ∈ (minusPart horizontalUnequalDataList).toFinset} where
  toFun h := ⟨dataOf h.1, (mem_frozenMinusBranch_iff_dataOf
    (fun _ hd => not_legalTargetData_of_horizontal hd)
    mem_horizontalUnequalMinusDataList_iff h.1).mp h.2⟩
  invFun d := ⟨height d.1 (valid_of_mem_horizontalUnequalMinus d.2), by
    simp only [frozenMinusBranch, Finset.mem_filter]
    have hc := (mem_horizontalUnequalMinusDataList_iff d.1).mp d.2
    exact ⟨(mem_frozenMinus_height_iff d.1 _).mpr
      ⟨not_legalTargetData_of_horizontal hc.2.1, hc.2.2⟩, hc.2.1⟩⟩
  left_inv h := by
    apply Subtype.ext
    exact height_dataOf h.1
  right_inv d := by
    apply Subtype.ext
    exact dataOf_height d.1 (valid_of_mem_horizontalUnequalMinus d.2)

/-- Exact cardinality of the horizontal-unequal frozen-plus branch. -/
theorem card_horizontalFrozenPlus_four :
    (frozenPlusBranch HorizontalUnequalBranch).card = 296 := by
  rw [← Fintype.card_coe, Fintype.card_congr horizontalFrozenPlusFourEquiv]
  rw [Fintype.card_coe, List.toFinset_card_of_nodup horizontalUnequalPlus_nodup]
  exact horizontalUnequalPlus_length

/-- No horizontal-unequal configuration has target parity minus. -/
theorem card_horizontalFrozenMinus_four :
    (frozenMinusBranch HorizontalUnequalBranch).card = 0 := by
  rw [← Fintype.card_coe, Fintype.card_congr horizontalFrozenMinusFourEquiv]
  rw [Fintype.card_coe, List.toFinset_card_of_nodup horizontalUnequalMinus_nodup]
  exact horizontalUnequalMinus_length

end FourData
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
