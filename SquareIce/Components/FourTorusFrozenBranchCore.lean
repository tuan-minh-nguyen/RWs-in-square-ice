import SquareIce.Components.FourTorusPrunedCertificate

/-!
# Common semantic branches for the exact four-torus frozen classes

The three branches are a first-success partition of inequality of the four
neighbours of the target.  They are disjoint without any probabilistic input.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume
open scoped BigOperators

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
namespace FourData

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The horizontal target neighbours fail to agree. -/
def HorizontalUnequalBranch (d : FourData) : Prop := d.o10 ≠ d.o30

/-- The horizontal neighbours agree, but the lower vertical target neighbour
first disagrees with them. -/
def VerticalUnequalBranch (d : FourData) : Prop :=
  d.o10 = d.o30 ∧ d.o21 ≠ d.o30

/-- Both first comparisons agree and the upper vertical neighbour disagrees. -/
def LastVerticalUnequalBranch (d : FourData) : Prop :=
  d.o10 = d.o30 ∧ d.o21 = d.o30 ∧ d.o23 ≠ d.o30

/-- The parity-minus analogue of `PlusTargetData`. -/
def MinusTargetData (d : FourData) : Prop := signPow (d.e20 / 2) = -1

instance horizontalUnequalBranchDecidable (d : FourData) :
    Decidable (HorizontalUnequalBranch d) := by
  unfold HorizontalUnequalBranch
  infer_instance

instance verticalUnequalBranchDecidable (d : FourData) :
    Decidable (VerticalUnequalBranch d) := by
  unfold VerticalUnequalBranch
  infer_instance

instance lastVerticalUnequalBranchDecidable (d : FourData) :
    Decidable (LastVerticalUnequalBranch d) := by
  unfold LastVerticalUnequalBranch
  infer_instance

instance minusTargetDataDecidable (d : FourData) : Decidable (MinusTargetData d) := by
  unfold MinusTargetData
  infer_instance

/-- Sign filter on a finite data enumeration. -/
def plusPart (l : List FourData) : List FourData :=
  l.filter (fun d => decide (PlusTargetData d))

/-- Opposite-sign filter on a finite data enumeration. -/
def minusPart (l : List FourData) : List FourData :=
  l.filter (fun d => decide (MinusTargetData d))

lemma not_legalTargetData_iff (d : FourData) :
    ¬ LegalTargetData d ↔
      HorizontalUnequalBranch d ∨ VerticalUnequalBranch d ∨
        LastVerticalUnequalBranch d := by
  simp only [LegalTargetData, HorizontalUnequalBranch, VerticalUnequalBranch,
    LastVerticalUnequalBranch]
  by_cases h0 : d.o10 = d.o30 <;> by_cases h1 : d.o21 = d.o30 <;>
    by_cases h2 : d.o23 = d.o30 <;> simp_all

lemma not_legalTargetData_of_horizontal {d : FourData}
    (h : HorizontalUnequalBranch d) : ¬ LegalTargetData d := by
  exact (not_legalTargetData_iff d).mpr (Or.inl h)

lemma not_legalTargetData_of_vertical {d : FourData}
    (h : VerticalUnequalBranch d) : ¬ LegalTargetData d := by
  exact (not_legalTargetData_iff d).mpr (Or.inr (Or.inl h))

lemma not_legalTargetData_of_lastVertical {d : FourData}
    (h : LastVerticalUnequalBranch d) : ¬ LegalTargetData d := by
  exact (not_legalTargetData_iff d).mpr (Or.inr (Or.inr h))

/-- The literal frozen-plus condition in data coordinates. -/
lemma mem_frozenPlus_height_iff (d : FourData) (hd : Valid d) :
    height d hd ∈ frozenPlus (n := 4) fourIndices ∅ () ↔
      ¬ LegalTargetData d ∧ PlusTargetData d := by
  simp only [mem_frozenPlus, mem_frozenCylinder]
  simp [fourIndices]
  rw [legalCenter_height_four_iff, evenSpin_height_fourTarget]
  rfl

/-- The literal frozen-minus condition in data coordinates. -/
lemma mem_frozenMinus_height_iff (d : FourData) (hd : Valid d) :
    height d hd ∈ frozenMinus (n := 4) fourIndices ∅ () ↔
      ¬ LegalTargetData d ∧ MinusTargetData d := by
  simp only [mem_frozenMinus, mem_frozenCylinder]
  simp [fourIndices]
  rw [legalCenter_height_four_iff, evenSpin_height_fourTarget]
  rfl

lemma mem_frozenPlus_four_iff_dataOf (h : TorusHeight 4) :
    h ∈ frozenPlus (n := 4) fourIndices ∅ () ↔
      ¬ LegalTargetData (dataOf h) ∧ PlusTargetData (dataOf h) := by
  have hm := mem_frozenPlus_height_iff (dataOf h) (valid_dataOf h)
  rwa [height_dataOf h] at hm

lemma mem_frozenMinus_four_iff_dataOf (h : TorusHeight 4) :
    h ∈ frozenMinus (n := 4) fourIndices ∅ () ↔
      ¬ LegalTargetData (dataOf h) ∧ MinusTargetData (dataOf h) := by
  have hm := mem_frozenMinus_height_iff (dataOf h) (valid_dataOf h)
  rwa [height_dataOf h] at hm

/-- Restrict the literal frozen-plus class to an arbitrary decidable data
branch.  This is only a partition device, not a replacement frozen class. -/
noncomputable def frozenPlusBranch (P : FourData → Prop) [DecidablePred P] :
    Finset (TorusHeight 4) :=
  (frozenPlus (n := 4) fourIndices ∅ ()).filter (fun h => P (dataOf h))

/-- The corresponding branch of the literal frozen-minus class. -/
noncomputable def frozenMinusBranch (P : FourData → Prop) [DecidablePred P] :
    Finset (TorusHeight 4) :=
  (frozenMinus (n := 4) fourIndices ∅ ()).filter (fun h => P (dataOf h))

lemma valid_dataOf_mem_prunedData (h : TorusHeight 4) : dataOf h ∈ prunedData := by
  rw [mem_prunedData_iff_mem_allData]
  exact allData_complete h

/-- Convert a data-list characterization into the actual height characterization
on a frozen-plus branch. -/
lemma mem_frozenPlusBranch_iff_dataOf {P : FourData → Prop} [DecidablePred P]
    {l : List FourData} (hf : ∀ d, P d → ¬ LegalTargetData d)
    (hl : ∀ d, d ∈ l.toFinset ↔
      d ∈ prunedData ∧ P d ∧ PlusTargetData d) (h : TorusHeight 4) :
    h ∈ frozenPlusBranch P ↔ dataOf h ∈ l.toFinset := by
  simp only [frozenPlusBranch, Finset.mem_filter]
  rw [mem_frozenPlus_four_iff_dataOf]
  constructor
  · rintro ⟨⟨_, hp⟩, hP⟩
    exact (hl _).mpr ⟨valid_dataOf_mem_prunedData h, hP, hp⟩
  · intro hd
    obtain ⟨_, hP, hp⟩ := (hl _).mp hd
    exact ⟨⟨hf _ hP, hp⟩, hP⟩

/-- The matching conversion on a frozen-minus branch. -/
lemma mem_frozenMinusBranch_iff_dataOf {P : FourData → Prop} [DecidablePred P]
    {l : List FourData} (hf : ∀ d, P d → ¬ LegalTargetData d)
    (hl : ∀ d, d ∈ l.toFinset ↔
      d ∈ prunedData ∧ P d ∧ MinusTargetData d) (h : TorusHeight 4) :
    h ∈ frozenMinusBranch P ↔ dataOf h ∈ l.toFinset := by
  simp only [frozenMinusBranch, Finset.mem_filter]
  rw [mem_frozenMinus_four_iff_dataOf]
  constructor
  · rintro ⟨⟨_, hm⟩, hP⟩
    exact (hl _).mpr ⟨valid_dataOf_mem_prunedData h, hP, hm⟩
  · intro hd
    obtain ⟨_, hP, hm⟩ := (hl _).mp hd
    exact ⟨⟨hf _ hP, hm⟩, hP⟩

end FourData
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
