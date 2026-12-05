import SquareIce.Probability.PositiveRetainedTwoSearch
import SquareIce.Probability.RaySpinkaActualInitialDomains

set_option warningAsError true

open scoped BigOperators ENNReal
open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.PositiveRetainedTwoSearch
open SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.ExactAbsoluteObservation
open SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.CommonDomainObservation
open SquareIce.RaySpinka.OrderedMaximalSearch
open SquareIce.RaySpinka.ActualOrderedInitialState
open SquareIce.RaySpinka.SearchExteriorPosterior
open SquareIce.RaySpinka.MaximalDomainSelectionFibre
open SquareIce.RaySpinka.RetainedHistorySecondOutsideIn
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess

noncomputable section
local instance positiveRetainedTwoSearchClientPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

private def retainedTwoSourceAnchor (t j : ℕ) : Lattice :=
  (((2 * (t + j + 2) + 1 : ℕ) : ℤ), (0 : ℤ))

private lemma retainedTwoSourceAnchor_not_mem_large (t j : ℕ) :
    retainedTwoSourceAnchor t j ∉ (sourceLargeDiamond t j).enclosed := by
  change retainedTwoSourceAnchor t j ∉ diamond (2 * (t + j + 2))
  rw [mem_diamond_iff_latticeRadius]
  simp only [Nat.not_le]
  change 2 * (t + j + 2) <
    (((2 * (t + j + 2) + 1 : ℕ) : ℤ)).natAbs + ((0 : ℤ)).natAbs
  have hnonneg : 0 ≤ 2 * ((t : ℤ) + (j : ℤ) + 2) + 1 := by positivity
  have habs := Int.natAbs_of_nonneg hnonneg
  norm_num at habs
  omega

private lemma retainedTwoSourceAnchor_not_mem_small (t j : ℕ) :
    retainedTwoSourceAnchor t j ∉ (sourceSmallDiamond t).enclosed := by
  intro h
  exact retainedTwoSourceAnchor_not_mem_large t j
    ((sourceLargeDiamond_admissible t j).2.2.2.2.1 h)

private lemma retainedTwoSourceDiamond_evenBoundary (n : ℕ) (he : Even n) :
    EvenBoundary (diamond n) := by
  intro v hv
  have hbc := sourceDiamond_initialBoundary he
  exact hbc.2 v.1 ((hbc.1 v).2 hv)

private lemma retainedTwoSourceLarge_evenBoundary (t j : ℕ) :
    EvenBoundary (sourceLargeDiamond t j).enclosed :=
  retainedTwoSourceDiamond_evenBoundary _ ⟨t + j + 2, by omega⟩

private lemma retainedTwoSourceSmall_evenBoundary (t : ℕ) :
    EvenBoundary (sourceSmallDiamond t).enclosed :=
  retainedTwoSourceDiamond_evenBoundary _ ⟨t / 8, by omega⟩

private noncomputable instance retainedTwoSourceLargeHeightFintype (t j : ℕ) :
    Fintype (Height01 (sourceLargeDiamond t j).enclosed) :=
  height01Fintype _ (retainedTwoSourceAnchor t j)
    (retainedTwoSourceAnchor_not_mem_large t j)

private noncomputable instance retainedTwoSourceLargeHeightNonempty (t j : ℕ) :
    Nonempty (Height01 (sourceLargeDiamond t j).enclosed) :=
  ⟨positiveAlternatingHeight _⟩

private noncomputable def retainedTwoSourceHeightBound (t j : ℕ) : ℕ :=
  Classical.choose (exists_height_bound (D := (sourceLargeDiamond t j).enclosed))

private lemma retainedTwoSourceHeightBound_spec (t j : ℕ) :
    ∀ h : Height01 (sourceLargeDiamond t j).enclosed,
      ∀ v : (sourceLargeDiamond t j).enclosed,
        |h.1 v| ≤ (retainedTwoSourceHeightBound t j : ℤ) :=
  Classical.choose_spec (exists_height_bound (D := (sourceLargeDiamond t j).enclosed))

private noncomputable instance retainedTwoSourceSignedAdmissible (t j : ℕ) :
    RaySpinkaPlanarFKG.Admissible (boundedSignedData
      (D := ((sourceLargeDiamond t j).enclosed : Set Lattice))
      (retainedTwoSourceHeightBound t j)) :=
  boundedSigned_admissible (retainedTwoSourceHeightBound t j)
    (planarOfHeight01 (positiveAlternatingHeight (sourceLargeDiamond t j).enclosed))
    (fun v => retainedTwoSourceHeightBound_spec t j
      (positiveAlternatingHeight (sourceLargeDiamond t j).enclosed) ⟨v.1, v.2⟩)

/-- A concrete entire retained two-search branch on the actual nested finite
source diamonds.  This is a joint first-and-second-search atom, not the old
first-search atom or the second-search marginal theorem. -/
theorem exists_positive_actualSource_entireRetainedTwoSearchBranch
    (t j n : ℕ) (ht : 16 ≤ t) :
    ∃ (s : OrderedObservationState
        ((sourceLargeDiamond t j).enclosed : Set Lattice)
        (retainedTwoSourceHeightBound t j))
      (x y : AmbientSigned
        (D := ((sourceLargeDiamond t j).enclosed : Set Lattice))
        (M := retainedTwoSourceHeightBound t j)),
      retainedTwoSearchChargedHistory (retainedTwoSourceHeightBound_spec t j)
        (sourceLargeDiamond_admissible t j).2.2.2.2.1
        (retainedTwoSourceLarge_evenBoundary t j)
        (retainedTwoSourceSmall_evenBoundary t)
        (positiveAlternatingHeight (sourceSmallDiamond t).enclosed)
        (sourceLargeDiamond_admissible t j).2.2.2.2.1
        (sourceSmallDiamond_admissible t ht).2.2.1
        (retainedTwoSourceAnchor t j) 0 (retainedTwoSourceAnchor_not_mem_small t j)
        (fun _ => True) (fun z => z = 0) n (s, x, y) ≠ 0 ∧
      possible (sourceSmallDiamond t).enclosed
        (sourceSmallDiamond_admissible t ht).2.2.1
        (retainedTwoSourceAnchor t j) 0 (retainedTwoSourceAnchor_not_mem_small t j)
        (fun _ => True) (fun z => z = 0) s = some (sourceSmallDiamond t).enclosed ∧
      secondPossible (fun _ hv => (sourceLargeDiamond_admissible t j).2.2.2.2.1 hv)
        (sourceSmallDiamond_admissible t ht).2.2.1
        (retainedTwoSourceAnchor t j) 0 (retainedTwoSourceAnchor_not_mem_small t j)
        (fun _ => True) (fun z => z = 0) s = some (sourceSmallDiamond t).enclosed ∧
      nextSite (sourceSmallDiamond t).enclosed
        (fun _ hv => (sourceLargeDiamond_admissible t j).2.2.2.2.1 hv)
        (sourceSmallDiamond_admissible t ht).2.2.1
        (retainedTwoSourceAnchor t j) 0 (retainedTwoSourceAnchor_not_mem_small t j)
        (fun _ => True) (fun z => z = 0) s = none ∧
      secondNextSite (fun _ hv => (sourceLargeDiamond_admissible t j).2.2.2.2.1 hv)
        (sourceSmallDiamond_admissible t ht).2.2.1
        (retainedTwoSourceAnchor t j) 0 (retainedTwoSourceAnchor_not_mem_small t j)
        (fun _ => True) (fun z => z = 0) s = none ∧
      bd (sourceSmallDiamond t).enclosed ⊆ observedIn (sourceSmallDiamond t).enclosed s ∧
      (∀ v : ((sourceLargeDiamond t j).enclosed : Set Lattice), v ∈ s.observed →
        |x.1.1 v| = s.low v ∧ |y.1.1 v| = s.high v) := by
  let hM := retainedTwoSourceHeightBound_spec t j
  let hED := (sourceLargeDiamond_admissible t j).2.2.2.2.1
  let hD := retainedTwoSourceLarge_evenBoundary t j
  let hE := retainedTwoSourceSmall_evenBoundary t
  let k := positiveAlternatingHeight (sourceSmallDiamond t).enclosed
  let hF := (sourceSmallDiamond_admissible t ht).2.2.1
  let a := retainedTwoSourceAnchor t j
  let ha := retainedTwoSourceAnchor_not_mem_small t j
  let s := positiveFlatState hM hED hD hE k
  let x := toAmbient hM (positiveLowObservation hED hD hE k).1
  let y := toAmbient hM (positiveHighObservation hED).1
  have hm := positiveFlatState_retainedTwoSearch_atom hM hED hD hE hF k a 0 ha
    (sourceSmallDiamond t).target_mem n
  have hc := positiveFlatState_twoSearch_commonCap hM hED hD hE hF k a 0 ha
    (sourceSmallDiamond t).target_mem
  have ho := positiveFlatState_atom_preserves_observations hM hED hD hE k
  exact ⟨s, x, y, hm, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, ho⟩

end
end SquareIce.RaySpinka.PositiveRetainedTwoSearch
