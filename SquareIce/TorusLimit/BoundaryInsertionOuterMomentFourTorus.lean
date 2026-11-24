import SquareIce.TorusLimit.BoundaryInsertionOuterMoment
import SquareIce.Components.FourTorusPrunedCertificate

/-!
# A strict original old-law moment comparison on the actual four-torus

This module does not repeat the insertion-tilted comparison from
`BoundaryInsertionOuterMoment`.  It proves the original old-law comparison in
one nondegenerate finite case, with the two different normalizations computed
separately.  At the ordered pair `(3,2)`, `(1,0)` on `Vertex 4`, the doubly wired
sector has `347` signed heights and squared-difference sum `76`, while the empty
old sector has `990` signed heights and sum `1360`.  Thus
`76 / 347 < 1360 / 990` is a comparison between the literal differently
normalized uniform laws.

The complete four-torus enumeration is transported by explicit equivalences.
`prunedData.nodup` is proved structurally from the construction tree, not by a
quadratic kernel certificate and not by `native_decide`.  Kernel decision is used
only for the four linear arithmetic totals.  Neither an all-modulus comparison,
an outer-profile monotonicity theorem, nor the Wave 60 quotient gate in general
is asserted.

The normalization proof-pattern review is the complete
`LatticeProb.Prob.mass_eq_sum_div_card` body in
`nitromannitol/Lattice-Probability`, commit
`0b6994229ccf31047ae7b654ecbec59496594700` (Apache-2.0, Lean 4.32.0).
Its independent Lean 4.33.1 re-elaboration accompanies this module.  No foreign
package or generated artifact is imported here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy

namespace FourOuterCertificate

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Recover the two rows stored in a `FourData` record. -/
def decode (d : FourData) : List ℤ :=
  [d.o10, d.o30, d.o01, d.o21, d.o03, d.o23, d.o12, d.o32,
    d.e00, d.e20, d.e02, d.e22, d.e11, d.e31, d.e13, d.e33]

lemma decode_mkData {o e : List ℤ} (ho : o.length = 8) (he : e.length = 8) :
    decode (FourData.mkData o e) = o ++ e := by
  match o, ho with
  | [o0, o1, o2, o3, o4, o5, o6, o7], _ =>
    match e, he with
    | [e0, e1, e2, e3, e4, e5, e6, e7], _ => rfl

lemma cartesian_nodup {α : Type} : ∀ (ls : List (List α)),
    (∀ l ∈ ls, l.Nodup) → (FourData.cartesian ls).Nodup
  | [], _ => by simp [FourData.cartesian]
  | l :: ls, h => by
      rw [FourData.cartesian, List.nodup_flatMap]
      constructor
      · intro a ha
        exact (cartesian_nodup ls (fun k hk => h k (by simp [hk]))).map
          (fun _ _ hxy => (List.cons.inj hxy).2)
      · apply (h l (by simp)).imp
        intro a b hab
        rw [Function.onFun, List.disjoint_left]
        intro x hx hy
        rcases List.mem_map.mp hx with ⟨x', hx', rfl⟩
        rcases List.mem_map.mp hy with ⟨y', hy', heq⟩
        exact hab (List.cons.inj heq).1.symm

lemma candidateValues_nodup : FourData.candidateValues.Nodup := by
  decide

lemma choices_nodup (a b c d : ℤ) : (FourData.choices a b c d).Nodup := by
  exact candidateValues_nodup.filter _

lemma oddValues_nodup : FourData.oddValues.Nodup := by
  decide

lemma originOddValues_nodup : FourData.originOddValues.Nodup := by
  decide

lemma evenDomains_nodup (o : List ℤ) : ∀ l ∈ FourData.evenDomains o, l.Nodup := by
  intro l hl
  unfold FourData.evenDomains at hl
  split at hl
  · rename_i o0 o1 o2 o3 o4 o5 o6 o7
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (choices_nodup o0 o1 o2 o4).filter _
    · exact choices_nodup o0 o1 o3 o5
    · exact choices_nodup o6 o7 o2 o4
    · exact choices_nodup o6 o7 o3 o5
    · exact choices_nodup o2 o3 o0 o6
    · exact choices_nodup o2 o3 o1 o7
    · exact choices_nodup o4 o5 o0 o6
    · exact choices_nodup o4 o5 o1 o7
  · simp at hl

lemma evenRows_nodup (o : List ℤ) : (FourData.evenRows o).Nodup := by
  exact cartesian_nodup (FourData.evenDomains o) (evenDomains_nodup o)

lemma prunedOddRows_nodup : FourData.prunedOddRows.Nodup := by
  apply cartesian_nodup
  intro l hl
  simp only [FourData.prunedOddDomains, List.mem_cons, List.not_mem_nil,
    or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact originOddValues_nodup
  · exact originOddValues_nodup
  · exact originOddValues_nodup
  · exact oddValues_nodup
  · exact originOddValues_nodup
  · exact oddValues_nodup
  · exact oddValues_nodup
  · exact oddValues_nodup

lemma oddRow_length_of_mem_pruned {o : List ℤ} (ho : o ∈ FourData.prunedOddRows) :
    o.length = 8 := by
  have hs := (FourData.mem_cartesian FourData.prunedOddDomains o).mp ho
  simpa [FourData.prunedOddDomains] using hs.length_eq

lemma evenRow_length_of_mem {o e : List ℤ} (ho : o.length = 8)
    (he : e ∈ FourData.evenRows o) : e.length = 8 := by
  have hes := FourData.evenRow_spec ho he
  exact hes.length_eq.trans (FourData.evenDomains_length ho)

lemma mkData_inj_of_lengths {o p e₁ e₂ : List ℤ}
    (ho : o.length = 8) (hp : p.length = 8)
    (he₁ : e₁.length = 8) (he₂ : e₂.length = 8)
    (heq : FourData.mkData o e₁ = FourData.mkData p e₂) :
    o = p ∧ e₁ = e₂ := by
  have hdec := congrArg decode heq
  rw [decode_mkData ho he₁, decode_mkData hp he₂] at hdec
  exact List.append_inj hdec (ho.trans hp.symm)

lemma prunedData_nodup : FourData.prunedData.Nodup := by
  rw [FourData.prunedData, List.nodup_flatMap]
  constructor
  · intro o ho
    apply (evenRows_nodup o).map_on
    intro e₁ he₁ e₂ he₂ heq
    exact (mkData_inj_of_lengths (oddRow_length_of_mem_pruned ho)
      (oddRow_length_of_mem_pruned ho)
      (evenRow_length_of_mem (oddRow_length_of_mem_pruned ho) he₁)
      (evenRow_length_of_mem (oddRow_length_of_mem_pruned ho) he₂) heq).2
  · apply prunedOddRows_nodup.imp_of_mem
    intro o p ho hp hop
    rw [Function.onFun, List.disjoint_left]
    intro d hd he
    rcases List.mem_map.mp hd with ⟨e₁, he₁, rfl⟩
    rcases List.mem_map.mp he with ⟨e₂, he₂, heq⟩
    apply hop
    exact (mkData_inj_of_lengths (oddRow_length_of_mem_pruned ho)
      (oddRow_length_of_mem_pruned hp)
      (evenRow_length_of_mem (oddRow_length_of_mem_pruned ho) he₁)
      (evenRow_length_of_mem (oddRow_length_of_mem_pruned hp) he₂) heq.symm).1

/-- The two nonadjacent odd faces used in the strict old-law certificate. -/
def outerU : Vertex 4 := (3, 2)
def outerV : Vertex 4 := (1, 0)

def outerWiredData (d : FourData) : Prop :=
  0 < d.value outerU ∧ 0 < d.value outerV

instance outerWiredDataDecidable (d : FourData) : Decidable (outerWiredData d) := by
  unfold outerWiredData
  infer_instance

def outerWiredDataList : List FourData :=
  FourData.prunedData.filter (fun d => decide (outerWiredData d))

def outerMomentData (d : FourData) : ℤ :=
  (d.value outerU - d.value outerV) ^ 2

/-- Linear-time integer arithmetic on the complete and filtered finite lists. -/
lemma outerData_certificate :
    FourData.prunedData.length = 990 ∧
      (FourData.prunedData.map outerMomentData).sum = 1360 ∧
      outerWiredDataList.length = 347 ∧
      (outerWiredDataList.map outerMomentData).sum = 76 := by
  decide +kernel

lemma prunedData_length : FourData.prunedData.length = 990 :=
  outerData_certificate.1

lemma prunedData_outerMoment_sum :
    (FourData.prunedData.map outerMomentData).sum = 1360 :=
  outerData_certificate.2.1

lemma outerWiredDataList_length : outerWiredDataList.length = 347 :=
  outerData_certificate.2.2.1

lemma outerWiredDataList_outerMoment_sum :
    (outerWiredDataList.map outerMomentData).sum = 76 :=
  outerData_certificate.2.2.2

lemma outerWiredDataList_nodup : outerWiredDataList.Nodup := by
  exact prunedData_nodup.filter _

/-- Forget the vacuous boundary condition on all four-torus heights. -/
def fourEmptyHeightEquiv : PositiveBoundaryHeight 4 (∅ : Set (Vertex 4)) ≃
    TorusHeight 4 where
  toFun h := h.1
  invFun h := ⟨h, by simp [PositiveBoundaryCondition]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The original old signed sector, indexed by the complete duplicate-free data list. -/
def fourEmptyDataEquiv : PositiveBoundaryHeight 4 (∅ : Set (Vertex 4)) ≃
    {d : FourData // d ∈ FourData.prunedData.toFinset} :=
  fourEmptyHeightEquiv.trans FourData.torusHeightFourEquiv

/-- The actual larger boundary obtained by inserting the two selected faces. -/
abbrev outerNewBoundary : Set (Vertex 4) :=
  doubleWiredBoundary (∅ : Set (Vertex 4)) outerU outerV

lemma positive_doubleWired_empty_iff {n : ℕ} [NeZero n] (u v : Vertex n)
    (h : TorusHeight n) :
    PositiveBoundaryCondition (doubleWiredBoundary (∅ : Set (Vertex n)) u v) h ↔
      0 < torusHeightAt h u ∧ 0 < torusHeightAt h v := by
  constructor
  · intro hh
    exact ⟨hh u (Set.mem_insert_of_mem v (Set.mem_insert u ∅)),
      hh v (Set.mem_insert v _)⟩
  · rintro ⟨hu, hv⟩ w hw
    change w ∈ Set.insert v (Set.insert u ∅) at hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact hv
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact hu
    · simp at hw

lemma height_data_value (d : FourData) (hd : FourData.Valid d) (u : Vertex 4) :
    torusHeightAt (FourData.height d hd) u = d.value u := by
  rw [torusHeightAt, FourData.height_apply, vertexMod_planeRepresentative]

/-- The doubly wired signed sector, indexed by the literal filtered data list. -/
def fourWiredDataEquiv : PositiveBoundaryHeight 4 outerNewBoundary ≃
    {d : FourData // d ∈ outerWiredDataList.toFinset} where
  toFun h := by
    have hmem : FourData.dataOf h.1 ∈ FourData.prunedData :=
      FourData.mem_prunedData_of_mem_allData (FourData.allData_complete h.1)
    have hh := (positive_doubleWired_empty_iff outerU outerV h.1).mp h.2
    refine ⟨FourData.dataOf h.1, List.mem_toFinset.mpr ?_⟩
    apply List.mem_filter.mpr
    refine ⟨hmem, ?_⟩
    simpa only [decide_eq_true_eq, outerWiredData, FourData.value_dataOf,
      torusHeightAt] using hh
  invFun d := by
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp d.2)
    have hdvalid : FourData.Valid d.1 :=
      FourData.valid_of_mem_allData (FourData.mem_allData_of_mem_prunedData hmem.1)
    have hh : outerWiredData d.1 := by
      simpa only [decide_eq_true_eq] using hmem.2
    refine ⟨FourData.height d.1 hdvalid, ?_⟩
    apply (positive_doubleWired_empty_iff outerU outerV _).mpr
    simpa only [height_data_value, outerWiredData] using hh
  left_inv h := by
    apply Subtype.ext
    exact FourData.height_dataOf h.1
  right_inv d := by
    apply Subtype.ext
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp d.2)
    have hdvalid : FourData.Valid d.1 :=
      FourData.valid_of_mem_allData (FourData.mem_allData_of_mem_prunedData hmem.1)
    exact FourData.dataOf_height d.1 hdvalid

lemma sum_listToFinset_subtype {l : List FourData} (hl : l.Nodup)
    (f : FourData → ℤ) :
    (∑ d : {d : FourData // d ∈ l.toFinset}, f d.1) = (l.map f).sum := by
  rw [← List.sum_toFinset f hl]
  simpa using (Finset.sum_attach l.toFinset f)

lemma card_listToFinset_subtype {l : List FourData} (hl : l.Nodup) :
    Fintype.card {d : FourData // d ∈ l.toFinset} = l.length := by
  rw [Fintype.card_coe, List.toFinset_card_of_nodup hl]

/-- Exactly `990` heights occur in the original empty-boundary old sector. -/
lemma card_outerOldSector :
    Fintype.card (PositiveBoundaryHeight 4 (∅ : Set (Vertex 4))) = 990 := by
  rw [Fintype.card_congr fourEmptyDataEquiv,
    card_listToFinset_subtype prunedData_nodup, prunedData_length]

/-- Exactly `347` heights occur after the two actual positive insertions. -/
lemma card_outerNewSector :
    Fintype.card (PositiveBoundaryHeight 4 outerNewBoundary) = 347 := by
  rw [Fintype.card_congr fourWiredDataEquiv,
    card_listToFinset_subtype outerWiredDataList_nodup, outerWiredDataList_length]

/-- The original old numerator transported to integer data arithmetic. -/
lemma sum_outerOldMoment :
    (∑ h : PositiveBoundaryHeight 4 (∅ : Set (Vertex 4)),
      boundaryHeightDifferenceSq outerU outerV h.1) = 1360 := by
  calc
    _ = ∑ d : {d : FourData // d ∈ FourData.prunedData.toFinset},
        (((d.1.value outerU : ℝ) - (d.1.value outerV : ℝ)) ^ 2) := by
      apply Fintype.sum_equiv fourEmptyDataEquiv
      intro h
      change ((torusHeightAt h.1 outerU : ℝ) - (torusHeightAt h.1 outerV : ℝ)) ^ 2 =
        (((FourData.dataOf h.1).value outerU : ℝ) -
          ((FourData.dataOf h.1).value outerV : ℝ)) ^ 2
      simp only [FourData.value_dataOf, torusHeightAt]
    _ = (((∑ d : {d : FourData // d ∈ FourData.prunedData.toFinset},
        outerMomentData d.1) : ℤ) : ℝ) := by
      simp [outerMomentData]
    _ = 1360 := by
      rw [sum_listToFinset_subtype prunedData_nodup,
        prunedData_outerMoment_sum]
      norm_num

/-- The new numerator after both positive insertions, using its own normalization. -/
lemma sum_outerNewMoment :
    (∑ h : PositiveBoundaryHeight 4 outerNewBoundary,
      boundaryHeightDifferenceSq outerU outerV h.1) = 76 := by
  calc
    _ = ∑ d : {d : FourData // d ∈ outerWiredDataList.toFinset},
        (((d.1.value outerU : ℝ) - (d.1.value outerV : ℝ)) ^ 2) := by
      apply Fintype.sum_equiv fourWiredDataEquiv
      intro h
      change ((torusHeightAt h.1 outerU : ℝ) - (torusHeightAt h.1 outerV : ℝ)) ^ 2 =
        (((FourData.dataOf h.1).value outerU : ℝ) -
          ((FourData.dataOf h.1).value outerV : ℝ)) ^ 2
      simp only [FourData.value_dataOf, torusHeightAt]
    _ = (((∑ d : {d : FourData // d ∈ outerWiredDataList.toFinset},
        outerMomentData d.1) : ℤ) : ℝ) := by
      simp [outerMomentData]
    _ = 76 := by
      rw [sum_listToFinset_subtype outerWiredDataList_nodup,
        outerWiredDataList_outerMoment_sum]
      norm_num

/-- Original old-law average, with its literal `990` normalization. -/
theorem positiveBoundaryHeightAverage_outerOld :
    positiveBoundaryHeightAverage (∅ : Set (Vertex 4))
      (fun h => boundaryHeightDifferenceSq outerU outerV h.1) = 1360 / 990 := by
  rw [positiveBoundaryHeightAverage, Fintype.expect_eq_sum_div_card,
    sum_outerOldMoment, card_outerOldSector]
  norm_num

/-- Doubly wired average, with the genuinely different `347` normalization. -/
theorem positiveBoundaryHeightAverage_outerNew :
    positiveBoundaryHeightAverage outerNewBoundary
      (fun h => boundaryHeightDifferenceSq outerU outerV h.1) = 76 / 347 := by
  rw [positiveBoundaryHeightAverage, Fintype.expect_eq_sum_div_card,
    sum_outerNewMoment, card_outerNewSector]
  norm_num

/-- **Strict original old-law comparison on an actual four-torus witness.**
The left denominator is `347`; the original old denominator is `990`. -/
theorem positiveBoundaryHeightAverage_doubleWiring_lt_old_fourTorus_outerPair :
    positiveBoundaryHeightAverage (doubleWiredBoundary (∅ : Set (Vertex 4)) outerU outerV)
        (fun h => boundaryHeightDifferenceSq outerU outerV h.1) <
      positiveBoundaryHeightAverage (∅ : Set (Vertex 4))
        (fun h => boundaryHeightDifferenceSq outerU outerV h.1) := by
  change positiveBoundaryHeightAverage outerNewBoundary _ < _
  rw [positiveBoundaryHeightAverage_outerNew, positiveBoundaryHeightAverage_outerOld]
  norm_num

/-- The new sector is genuinely strictly smaller than the old sector. -/
theorem card_outerNewSector_lt_card_outerOldSector :
    Fintype.card (PositiveBoundaryHeight 4 outerNewBoundary) <
      Fintype.card (PositiveBoundaryHeight 4 (∅ : Set (Vertex 4))) := by
  rw [card_outerNewSector, card_outerOldSector]
  norm_num

end
end FourOuterCertificate
end SquareIce.TorusLimit
