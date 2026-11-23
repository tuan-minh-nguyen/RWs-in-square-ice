import SquareIce.Components.FourTorusEnumeration

/-!
# A pruned, kernel-checkable certificate on the four-torus

The origin constraint is used before, rather than after, generating the odd
rows.  This file proves that the resulting search tree has exactly the same
members as `FourData.allData`.  No evaluator bypass is used.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume
open scoped BigOperators

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
namespace FourData

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The only possible odd neighbours of the normalized origin. -/
def originOddValues : List ℤ := [-1, 1]

/-- Odd-value domains in the exact order of `oddList`, with the four origin
neighbours pruned to `originOddValues`. -/
def prunedOddDomains : List (List ℤ) :=
  [originOddValues, originOddValues, originOddValues, oddValues,
    originOddValues, oddValues, oddValues, oddValues]

/-- The pruned odd-row tree has only `2^4 * 6^4` branches. -/
def prunedOddRows : List (List ℤ) := cartesian prunedOddDomains

/-- The same even-domain completion as `allData`, after the proved origin
pruning. -/
def prunedData : List FourData :=
  prunedOddRows.flatMap (fun o => (evenRows o).map (mkData o))

lemma originOdd_mem_oddValues {a : ℤ} (ha : a ∈ originOddValues) :
    a ∈ oddValues := by
  simp only [originOddValues, List.mem_cons, List.not_mem_nil, or_false] at ha
  simp only [oddValues, List.mem_cons, List.not_mem_nil, or_false]
  omega

lemma oddRow_of_mem_prunedOddRows {o : List ℤ} (ho : o ∈ prunedOddRows) :
    o ∈ oddRows := by
  have hs := (mem_cartesian prunedOddDomains o).mp ho
  have holen : o.length = 8 := by simpa [prunedOddDomains] using hs.length_eq
  match o, holen with
  | [o0, o1, o2, o3, o4, o5, o6, o7], _ =>
    simp only [prunedOddDomains, List.forall₂_cons] at hs
    rcases hs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, _⟩
    apply (mem_cartesian _ _).mpr
    simp only [List.replicate_succ, List.replicate_zero, List.forall₂_cons]
    exact ⟨originOdd_mem_oddValues h0, originOdd_mem_oddValues h1,
      originOdd_mem_oddValues h2, h3, originOdd_mem_oddValues h4,
      h5, h6, h7, by simp⟩

lemma mem_allData_of_mem_prunedData {d : FourData} (hd : d ∈ prunedData) :
    d ∈ allData := by
  rcases List.mem_flatMap.mp hd with ⟨o, ho, hd⟩
  rcases List.mem_map.mp hd with ⟨e, he, rfl⟩
  apply List.mem_flatMap.mpr
  exact ⟨o, oddRow_of_mem_prunedOddRows ho, List.mem_map.mpr ⟨e, he, rfl⟩⟩

/-- The pruned tree still contains every member of the original complete tree.
The proof uses the literal origin-centre equations, not a numerical scan. -/
lemma mem_prunedData_of_mem_allData {d : FourData} (hd : d ∈ allData) :
    d ∈ prunedData := by
  have hac := allCenters_of_mem_allData hd
  rcases List.mem_flatMap.mp hd with ⟨o, ho, hd⟩
  rcases List.mem_map.mp hd with ⟨e, he, rfl⟩
  have hos := oddRow_spec ho
  have holen : o.length = 8 := by simpa using hos.length_eq
  have hes := evenRow_spec holen he
  have helen : e.length = 8 := hes.length_eq.trans (evenDomains_length holen)
  apply List.mem_flatMap.mpr
  refine ⟨o, ?_, List.mem_map.mpr ⟨e, he, rfl⟩⟩
  apply (mem_cartesian _ _).mpr
  match o, holen with
  | [o0, o1, o2, o3, o4, o5, o6, o7], _ =>
    match e, helen with
    | [e0, e1, e2, e3, e4, e5, e6, e7], _ =>
      simp only [List.replicate_succ, List.replicate_zero, List.forall₂_cons] at hos
      rcases hos with ⟨ho0, ho1, ho2, ho3, ho4, ho5, ho6, ho7, _⟩
      have hc := hac.2.1
      have hz := hac.1
      change centerValid e0 o0 o1 o2 o4 at hc
      change e0 = 0 at hz
      rcases hc with ⟨hc0, hc1, hc2, hc4⟩
      have hp0 : o0 ∈ originOddValues := by
        simp only [originOddValues, List.mem_cons, List.not_mem_nil, or_false]
        rw [hz, zero_sub, abs_neg] at hc0
        have hc0' : |o0| = 1 := by simpa using hc0
        have hc0'' := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hc0'
        omega
      have hp1 : o1 ∈ originOddValues := by
        simp only [originOddValues, List.mem_cons, List.not_mem_nil, or_false]
        rw [hz, zero_sub, abs_neg] at hc1
        have hc1' : |o1| = 1 := by simpa using hc1
        have hc1'' := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hc1'
        omega
      have hp2 : o2 ∈ originOddValues := by
        simp only [originOddValues, List.mem_cons, List.not_mem_nil, or_false]
        rw [hz, zero_sub, abs_neg] at hc2
        have hc2' : |o2| = 1 := by simpa using hc2
        have hc2'' := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hc2'
        omega
      have hp4 : o4 ∈ originOddValues := by
        simp only [originOddValues, List.mem_cons, List.not_mem_nil, or_false]
        rw [hz, zero_sub, abs_neg] at hc4
        have hc4' : |o4| = 1 := by simpa using hc4
        have hc4'' := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hc4'
        omega
      simp only [prunedOddDomains, List.forall₂_cons]
      exact ⟨hp0, hp1, hp2, ho3, hp4, ho5, ho6, ho7, by simp⟩

/-- Membership equality between the pruned and original complete trees. -/
lemma mem_prunedData_iff_mem_allData (d : FourData) :
    d ∈ prunedData ↔ d ∈ allData :=
  ⟨mem_allData_of_mem_prunedData, mem_prunedData_of_mem_allData⟩

lemma mem_prunedData_iff_valid (d : FourData) :
    d ∈ prunedData ↔ Valid d := by
  rw [mem_prunedData_iff_mem_allData]
  constructor
  · exact valid_of_mem_allData
  · intro hd
    have h := allData_complete (height d hd)
    rwa [dataOf_height d hd] at h

end FourData

/-- Literal target and singleton index map used by the residual classes. -/
def fourTarget : Lattice := (2, 0)
def fourIndices : Unit → Lattice := fun _ => fourTarget

namespace FourData

/-- The actual zero-winding four-torus heights are equivalent to the pruned
finite data carrier. -/
noncomputable def torusHeightFourEquiv : TorusHeight 4 ≃
    {d : FourData // d ∈ prunedData.toFinset} where
  toFun h := ⟨dataOf h, by
    rw [List.mem_toFinset, mem_prunedData_iff_mem_allData]
    exact allData_complete h⟩
  invFun d := height d.1 ((mem_prunedData_iff_valid d.1).mp (List.mem_toFinset.mp d.2))
  left_inv h := height_dataOf h
  right_inv d := by
    apply Subtype.ext
    exact dataOf_height d.1 ((mem_prunedData_iff_valid d.1).mp (List.mem_toFinset.mp d.2))



lemma fourTarget_ne_origin : vertexMod 4 fourTarget ≠ vertexMod 4 0 := by
  decide

/-- All neighbours of the target orbit, including the periodic lower face. -/
lemma four_neighbour_value (h : TorusHeight 4) {x y : Lattice}
    (hxy : Adjacent x y) (hx : vertexMod 4 x = vertexMod 4 fourTarget) :
    h.1.1 y = h.1.1 (3, 0) ∨ h.1.1 y = h.1.1 (1, 0) ∨
      h.1.1 y = h.1.1 (2, 1) ∨ h.1.1 y = h.1.1 (2, 3) := by
  rcases hxy with hxy | hxy | hxy | hxy
  · left
    subst y
    apply torusHeight_apply_of_vertexMod_eq 4
    rw [vertexMod_add, hx]
    decide
  · right; left
    have hy : y = x - (1, 0) := by rw [hxy]; abel
    rw [hy]
    apply torusHeight_apply_of_vertexMod_eq 4
    rw [vertexMod_sub, hx]
    decide
  · right; right; left
    subst y
    apply torusHeight_apply_of_vertexMod_eq 4
    rw [vertexMod_add, hx]
    decide
  · right; right; right
    have hy : y = x - (0, 1) := by rw [hxy]; abel
    rw [hy]
    apply torusHeight_apply_of_vertexMod_eq 4
    rw [vertexMod_sub, hx]
    decide

/-- Literal legality at `(2,0)` is equality of its four odd neighbour heights. -/
lemma legalCenter_four (h : TorusHeight 4) :
    LegalCenter 4 h fourTarget ↔
      h.1.1 (1, 0) = h.1.1 (3, 0) ∧
      h.1.1 (2, 1) = h.1.1 (3, 0) ∧
      h.1.1 (2, 3) = h.1.1 (3, 0) := by
  constructor
  · intro hf
    have h10 := hf.2 fourTarget (1, 0)
      (Or.inr (Or.inl (by norm_num [fourTarget]))) rfl
    have h21 := hf.2 fourTarget (2, 1)
      (Or.inr (Or.inr (Or.inl (by norm_num [fourTarget])))) rfl
    have h23 := hf.2 (2, 4) (2, 3)
      (Or.inr (Or.inr (Or.inr rfl))) (by decide)
    refine ⟨?_, ?_, ?_⟩ <;>
      simpa [centreAnchor, fourTarget] using ‹_›
  · rintro ⟨h10, h21, h23⟩
    refine ⟨fourTarget_ne_origin, ?_⟩
    intro x y hxy hx
    change h.1.1 y = h.1.1 (3, 0)
    rcases four_neighbour_value h hxy hx with hy | hy | hy | hy
    · exact hy
    · rw [hy, h10]
    · rw [hy, h21]
    · rw [hy, h23]

/-- Boolean-free data form of the literal target-legality predicate. -/
def LegalTargetData (d : FourData) : Prop :=
  d.o10 = d.o30 ∧ d.o21 = d.o30 ∧ d.o23 = d.o30

def PlusTargetData (d : FourData) : Prop := signPow (d.e20 / 2) = 1

instance plusTargetDataDecidable (d : FourData) : Decidable (PlusTargetData d) := by
  unfold PlusTargetData
  infer_instance

lemma legalCenter_height_four_iff (d : FourData) (hd : Valid d) :
    LegalCenter 4 (height d hd) fourTarget ↔ LegalTargetData d := by
  rw [legalCenter_four]
  simp +decide [LegalTargetData, height_apply, value]

lemma evenSpin_height_fourTarget (d : FourData) (hd : Valid d) :
    evenSpin (height d hd).1.1 fourTarget = signPow (d.e20 / 2) := by
  simp +decide [evenSpin, height_apply, value]

lemma mem_legalPlus_height_iff (d : FourData) (hd : Valid d) :
    height d hd ∈ legalPlus (n := 4) fourIndices ∅ () ↔
      LegalTargetData d ∧ PlusTargetData d := by
  simp only [mem_legalPlus, mem_legalCylinder]
  simp [fourIndices]
  rw [legalCenter_height_four_iff, evenSpin_height_fourTarget]
  rfl



/-- Independent odd fields after imposing that the four target neighbours are
all equal to `a`.  Their order is `(o01,o03,o12,o32)`. -/
def legalRemainingDomains : List (List ℤ) :=
  [originOddValues, originOddValues, oddValues, oddValues]

def legalRemainingRows : List (List ℤ) := cartesian legalRemainingDomains

def mkLegalOddRow (a : ℤ) (r : List ℤ) : List ℤ :=
  match r with
  | [o2, o4, o6, o7] => [a, a, o2, a, o4, a, o6, o7]
  | _ => []

/-- Only `2 * (2 * 2 * 6 * 6) = 288` odd rows enter this legal-target tree. -/
def legalTargetOddRows : List (List ℤ) :=
  originOddValues.flatMap (fun a => legalRemainingRows.map (mkLegalOddRow a))

def legalTargetDataList : List FourData :=
  legalTargetOddRows.flatMap (fun o => (evenRows o).map (mkData o))

/-- The target-spin filter is performed only after the 288-row legal tree. -/
def legalPlusDataList : List FourData := legalTargetDataList.filter (fun d => decide (PlusTargetData d))

lemma mem_legalTargetDataList_iff (d : FourData) :
    d ∈ legalTargetDataList ↔ d ∈ prunedData ∧ LegalTargetData d := by
  constructor
  · intro hd
    rcases List.mem_flatMap.mp hd with ⟨o, ho, hd⟩
    rcases List.mem_flatMap.mp ho with ⟨a, ha, ho⟩
    rcases List.mem_map.mp ho with ⟨r, hr, rfl⟩
    have hrs := (mem_cartesian legalRemainingDomains r).mp hr
    have hrlen : r.length = 4 := by simpa [legalRemainingDomains] using hrs.length_eq
    match r, hrlen with
    | [o2, o4, o6, o7], _ =>
      rcases List.mem_map.mp hd with ⟨e, he, rfl⟩
      simp only [legalRemainingDomains, List.forall₂_cons] at hrs
      rcases hrs with ⟨h2, h4, h6, h7, _⟩
      have hpruned : mkLegalOddRow a [o2, o4, o6, o7] ∈ prunedOddRows := by
        apply (mem_cartesian _ _).mpr
        simp only [prunedOddDomains, List.forall₂_cons, mkLegalOddRow]
        exact ⟨ha, ha, h2, originOdd_mem_oddValues ha, h4,
          originOdd_mem_oddValues ha, h6, h7, by simp⟩
      have hdp : mkData (mkLegalOddRow a [o2, o4, o6, o7]) e ∈ prunedData := by
        apply List.mem_flatMap.mpr
        exact ⟨_, hpruned, List.mem_map.mpr ⟨e, he, rfl⟩⟩
      have hee := evenRow_spec (by rfl : (mkLegalOddRow a [o2, o4, o6, o7]).length = 8) he
      have helen : e.length = 8 := hee.length_eq.trans (evenDomains_length (by rfl))
      match e, helen with
      | [e0, e1, e2, e3, e4, e5, e6, e7], _ =>
        exact ⟨hdp, by exact ⟨rfl, rfl, rfl⟩⟩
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
        change o0 = o1 ∧ o3 = o1 ∧ o5 = o1 at hl
        refine ⟨[o0, o1, o2, o3, o4, o5, o6, o7], ?_,
          List.mem_map.mpr ⟨[e0, e1, e2, e3, e4, e5, e6, e7], he, rfl⟩⟩
        apply List.mem_flatMap.mpr
        refine ⟨o1, h1, List.mem_map.mpr ?_⟩
        refine ⟨[o2, o4, o6, o7], ?_, ?_⟩
        · apply (mem_cartesian _ _).mpr
          simp only [legalRemainingDomains, List.forall₂_cons]
          exact ⟨h2, h4, h6, h7, by simp⟩
        · simp [mkLegalOddRow, hl.1, hl.2.1, hl.2.2]

lemma mem_legalPlusDataList_iff (d : FourData) :
    d ∈ legalPlusDataList.toFinset ↔
      d ∈ prunedData ∧ LegalTargetData d ∧ PlusTargetData d := by
  simp only [List.mem_toFinset, legalPlusDataList, List.mem_filter,
    mem_legalTargetDataList_iff, decide_eq_true_eq, and_assoc]

lemma mem_legalPlus_four_iff_dataOf (h : TorusHeight 4) :
    h ∈ legalPlus (n := 4) fourIndices ∅ () ↔
      dataOf h ∈ legalPlusDataList.toFinset := by
  have hd : dataOf h ∈ prunedData := by
    rw [mem_prunedData_iff_mem_allData]
    exact allData_complete h
  have hm := mem_legalPlus_height_iff (dataOf h) (valid_dataOf h)
  rw [height_dataOf h] at hm
  rw [mem_legalPlusDataList_iff]
  constructor
  · intro hh
    exact ⟨hd, hm.mp hh⟩
  · rintro ⟨_, hh⟩
    exact hm.mpr hh

/-- A list member automatically supplies validity and its two class data. -/
lemma valid_of_mem_legalPlusDataList {d : FourData}
    (hd : d ∈ legalPlusDataList.toFinset) : Valid d :=
  (mem_prunedData_iff_valid d).mp ((mem_legalPlusDataList_iff d).mp hd).1

/-- Literal legal-plus configurations are equivalent to the small data list. -/
noncomputable def legalPlusFourEquiv :
    {h : TorusHeight 4 // h ∈ legalPlus (n := 4) fourIndices ∅ ()} ≃
      {d : FourData // d ∈ legalPlusDataList.toFinset} where
  toFun h := ⟨dataOf h.1, (mem_legalPlus_four_iff_dataOf h.1).mp h.2⟩
  invFun d := ⟨height d.1 (valid_of_mem_legalPlusDataList d.2),
    (mem_legalPlus_height_iff d.1 (valid_of_mem_legalPlusDataList d.2)).mpr
      ((mem_legalPlusDataList_iff d.1).mp d.2).2⟩
  left_inv h := by
    apply Subtype.ext
    exact height_dataOf h.1
  right_inv d := by
    apply Subtype.ext
    exact dataOf_height d.1 (valid_of_mem_legalPlusDataList d.2)



/-- One shared kernel certificate supplies both uniqueness and the exact
filtered-list length.  No separate evaluator or imported numerical assertion
is trusted. -/
lemma legalPlusDataList_certificate :
    legalPlusDataList.Nodup ∧ legalPlusDataList.length = 228 := by
  decide +kernel

lemma legalPlusDataList_nodup : legalPlusDataList.Nodup :=
  legalPlusDataList_certificate.1

lemma legalPlusDataList_length : legalPlusDataList.length = 228 :=
  legalPlusDataList_certificate.2

/-- Exact checked cardinality of the literal legal-plus class at target
`(2,0)` with empty conditioning cylinder. -/
theorem card_legalPlus_four : (legalPlus (n := 4) fourIndices ∅ ()).card = 228 := by
  rw [← Fintype.card_coe, Fintype.card_congr legalPlusFourEquiv]
  rw [Fintype.card_coe, List.toFinset_card_of_nodup legalPlusDataList_nodup]
  exact legalPlusDataList_length

lemma fourIndices_orbitSeparated : OrbitSeparated 4 fourIndices ∅ () := by
  simp [OrbitSeparated]

lemma fourTarget_even : EvenFace fourTarget := by
  exact ⟨1, by norm_num [fourTarget, EvenFace]⟩

/-- The literal legal-flip involution gives the second legal-class count, with
no new numerical premise. -/
theorem card_legalMinus_four : (legalMinus (n := 4) fourIndices ∅ ()).card = 228 := by
  rw [card_legalMinus_eq_legalPlus (n := 4) (u := fourIndices) (s := ∅) (i := ())
    fourIndices_orbitSeparated]
  exact card_legalPlus_four

/-- The complete legal cylinder splits into the two checked legal-spin classes. -/
theorem card_legalCylinder_four :
    (legalCylinder (n := 4) fourIndices ∅ ()).card = 456 := by
  have h := card_legalPlus_add_legalMinus (n := 4) (u := fourIndices) (s := ∅) (i := ())
  rw [card_legalPlus_four, card_legalMinus_four] at h
  omega

/-- In particular, the literal legal cylinder is nonvacuous. -/
lemma legalCylinder_four_nonempty :
    (legalCylinder (n := 4) fourIndices ∅ ()).Nonempty := by
  rw [← Finset.card_pos, card_legalCylinder_four]
  norm_num


end FourData
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
