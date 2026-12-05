import SquareIce.Probability.PositiveMaximalHistory

set_option warningAsError true

open scoped BigOperators ENNReal
open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.PositiveMaximalHistory
open SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.ExactAbsoluteObservation
open SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.CommonDomainObservation
open SquareIce.RaySpinka.OrderedMaximalSearch
open SquareIce.RaySpinka.ActualOrderedInitialState
open SquareIce.RaySpinka.AdaptiveChargedHistoryClient
open SquareIce.RaySpinka.MaximalDomainSelectionFibre
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess

noncomputable section
local instance positiveMaximalHistoryClientPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

private def sourceAlternatingHeight (D : Finset Lattice) : Height01 D where
  val := fun v => FiniteHeight.height01 v.1
  property := by
    constructor
    · intro v w hvw
      exact (isHeight_iff_adjacent FiniteHeight.height01).mp
        FiniteHeight.height01_isHeight v.1 w.1 hvw
    · intro v hv
      rfl

private def sourceAnchor (t j : ℕ) : Lattice :=
  (((2 * (t + j + 2) + 1 : ℕ) : ℤ), (0 : ℤ))

private lemma sourceAnchor_not_mem_large (t j : ℕ) :
    sourceAnchor t j ∉ (sourceLargeDiamond t j).enclosed := by
  change sourceAnchor t j ∉ diamond (2 * (t + j + 2))
  rw [mem_diamond_iff_latticeRadius]
  simp only [Nat.not_le]
  change 2 * (t + j + 2) <
    (((2 * (t + j + 2) + 1 : ℕ) : ℤ)).natAbs + ((0 : ℤ)).natAbs
  have hnonneg : 0 ≤ 2 * ((t : ℤ) + (j : ℤ) + 2) + 1 := by positivity
  have habs := Int.natAbs_of_nonneg hnonneg
  norm_num at habs
  omega

private lemma sourceAnchor_not_mem_small (t j : ℕ) :
    sourceAnchor t j ∉ (sourceSmallDiamond t).enclosed := by
  intro h
  exact sourceAnchor_not_mem_large t j
    ((sourceLargeDiamond_admissible t j).2.2.2.2.1 h)

private lemma sourceDiamond_evenBoundary (n : ℕ) (he : Even n) :
    EvenBoundary (diamond n) := by
  intro v hv
  have hbc := sourceDiamond_initialBoundary he
  exact hbc.2 v.1 ((hbc.1 v).2 hv)

private lemma sourceLarge_evenBoundary (t j : ℕ) :
    EvenBoundary (sourceLargeDiamond t j).enclosed :=
  sourceDiamond_evenBoundary _ ⟨t + j + 2, by omega⟩

private lemma sourceSmall_evenBoundary (t : ℕ) :
    EvenBoundary (sourceSmallDiamond t).enclosed :=
  sourceDiamond_evenBoundary _ ⟨t / 8, by omega⟩

private noncomputable instance sourceLargeHeightFintype (t j : ℕ) :
    Fintype (Height01 (sourceLargeDiamond t j).enclosed) :=
  height01Fintype _ (sourceAnchor t j) (sourceAnchor_not_mem_large t j)

private noncomputable instance sourceLargeHeightNonempty (t j : ℕ) :
    Nonempty (Height01 (sourceLargeDiamond t j).enclosed) :=
  ⟨sourceAlternatingHeight _⟩

private noncomputable def sourceHeightBound (t j : ℕ) : ℕ :=
  Classical.choose (exists_height_bound (D := (sourceLargeDiamond t j).enclosed))

private lemma sourceHeightBound_spec (t j : ℕ) :
    ∀ h : Height01 (sourceLargeDiamond t j).enclosed,
      ∀ v : (sourceLargeDiamond t j).enclosed,
        |h.1 v| ≤ (sourceHeightBound t j : ℤ) :=
  Classical.choose_spec (exists_height_bound (D := (sourceLargeDiamond t j).enclosed))

private noncomputable instance sourceSignedAdmissible (t j : ℕ) :
    RaySpinkaPlanarFKG.Admissible (boundedSignedData
      (D := ((sourceLargeDiamond t j).enclosed : Set Lattice)) (sourceHeightBound t j)) :=
  boundedSigned_admissible (sourceHeightBound t j)
    (planarOfHeight01 (sourceAlternatingHeight (sourceLargeDiamond t j).enclosed))
    (fun v => sourceHeightBound_spec t j
      (sourceAlternatingHeight (sourceLargeDiamond t j).enclosed) ⟨v.1, v.2⟩)

/-- The actual nested finite source laws have a positive-mass charged search
history on which both signed posteriors select the same small source diamond.
There is no positivity premise: the mass comes from the genuine alternating
source configuration and the two literal posterior fibres. -/
theorem exists_positive_actualSource_firstSearchChargedHistory_commonCap
    (t j : ℕ) (ht : 16 ≤ t) :
    ∃ (s : OrderedObservationState
        ((sourceLargeDiamond t j).enclosed : Set Lattice) (sourceHeightBound t j))
      (x y : AmbientSigned
        (D := ((sourceLargeDiamond t j).enclosed : Set Lattice))
        (M := sourceHeightBound t j)),
      firstSearchChargedHistory (sourceHeightBound_spec t j)
        (sourceLargeDiamond_admissible t j).2.2.2.2.1
        (sourceLarge_evenBoundary t j) (sourceSmall_evenBoundary t)
        (sourceAlternatingHeight (sourceSmallDiamond t).enclosed)
        (sourceSmallDiamond t).enclosed
        (sourceLargeDiamond_admissible t j).2.2.2.2.1
        (sourceSmallDiamond_admissible t ht).2.2.1
        (sourceAnchor t j) 0 (sourceAnchor_not_mem_small t j)
        (fun _ => True) (fun z => z = 0) (s, x, y) ≠ 0 ∧
      possible (sourceSmallDiamond t).enclosed
        (sourceSmallDiamond_admissible t ht).2.2.1
        (sourceAnchor t j) 0 (sourceAnchor_not_mem_small t j)
        (fun _ => True) (fun z => z = 0) s = some (sourceSmallDiamond t).enclosed ∧
      nextSite (sourceSmallDiamond t).enclosed
        (fun _ hv => (sourceLargeDiamond_admissible t j).2.2.2.2.1 hv)
        (sourceSmallDiamond_admissible t ht).2.2.1
        (sourceAnchor t j) 0 (sourceAnchor_not_mem_small t j)
        (fun _ => True) (fun z => z = 0) s = none ∧
      bd (sourceSmallDiamond t).enclosed ⊆ observedIn (sourceSmallDiamond t).enclosed s ∧
      Admissible (sourceSmallDiamond t).enclosed 0
        (fun v => True ∧ completionGood (fun z => z = 0) y v)
        (sourceSmallDiamond t).enclosed ∧
      (∀ H, Admissible (sourceSmallDiamond t).enclosed 0
        (fun v => True ∧ completionGood (fun z => z = 0) y v) H →
        H ⊆ (sourceSmallDiamond t).enclosed) ∧
      Admissible (sourceSmallDiamond t).enclosed 0
        (fun v => True ∧ completionGood (fun z => z = 0) x v)
        (sourceSmallDiamond t).enclosed ∧
      (∀ H, Admissible (sourceSmallDiamond t).enclosed 0
        (fun v => True ∧ completionGood (fun z => z = 0) x v) H →
        H ⊆ (sourceSmallDiamond t).enclosed) := by
  exact exists_positive_firstSearchChargedHistory_commonCap
    (sourceHeightBound_spec t j)
    (sourceLargeDiamond_admissible t j).2.2.2.2.1
    (sourceLarge_evenBoundary t j) (sourceSmall_evenBoundary t)
    (sourceSmallDiamond_admissible t ht).2.2.1
    (sourceAlternatingHeight (sourceSmallDiamond t).enclosed)
    (sourceAnchor t j) 0 (sourceAnchor_not_mem_small t j)
    (sourceSmallDiamond t).target_mem

end
end SquareIce.RaySpinka.PositiveMaximalHistory
