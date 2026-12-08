import SquareIce.Probability.RaySpinkaCoherentProtectedObstruction
import SquareIce.Probability.RaySpinkaProtectedHistoryLimit

set_option warningAsError true
set_option autoImplicit false

/-!
# Actual-source client of the protected-coherence obstruction

On every actual nested source-diamond pair with `16 ≤ t`, the negative flat
atom has nonzero mass and raw-colour disagreement at `(1,0)` inside the small
selected cap.  Consequently the literal `ProtectedHistoryInput` cannot be
built from literal two-search common-cap success, constant common cap and the
raw charged fields, for any filtration or numerical parameters.
-/

open scoped BigOperators ENNReal
open SquareIce InfiniteVolume ProbabilityTheory MeasureTheory

namespace SquareIce.RaySpinka.CoherentProtectedProcess.Client

open SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.ExactAbsoluteObservation
open SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.CommonDomainObservation
open SquareIce.RaySpinka.OrderedMaximalSearch
open SquareIce.RaySpinka.ActualOrderedInitialState
open SquareIce.RaySpinka.RetainedHistorySecondOutsideIn
open SquareIce.RaySpinka.PositiveRetainedTwoSearch
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.RaySpinka.CoherentProtectedProcess
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess.HistoryLimit

noncomputable section

local instance coherentClientPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

local instance coherentClientMeasurableSpace (α : Type*) [Countable α] :
    MeasurableSpace α := ⊤

local instance coherentClientDiscreteMeasurableSpace (α : Type*) [Countable α] :
    DiscreteMeasurableSpace α := ⟨fun _ => MeasurableSet.of_discrete⟩

/-- Retained histories are countable even though their traces make them
infinite types.  The encoding retains every data field; the remaining fields
are proofs. -/
local instance coherentOrderedObservationStateCountable
    {D : Set Lattice} [Fintype D] {M : ℕ}
    [Admissible (boundedSignedData (D := D) M)] :
    Countable (OrderedObservationState D M) := by
  apply (show Function.Injective (fun s : OrderedObservationState D M =>
    (s.observed, s.trace, s.low, s.high)) from ?_).countable
  intro s t h
  cases s
  cases t
  simp only [Prod.mk.injEq] at h
  obtain ⟨ho, ht, hl, hh⟩ := h
  cases ho
  cases ht
  cases hl
  cases hh
  rfl

/-- A source exterior anchor used only to give the finite height carrier its
noncomputational `Fintype`; it is also the search's exterior anchor. -/
private def coherentSourceAnchor (t j : ℕ) : Lattice :=
  (((2 * (t + j + 2) + 1 : ℕ) : ℤ), (0 : ℤ))

private lemma coherentSourceAnchor_not_mem_large (t j : ℕ) :
    coherentSourceAnchor t j ∉ (sourceLargeDiamond t j).enclosed := by
  change coherentSourceAnchor t j ∉ diamond (2 * (t + j + 2))
  rw [mem_diamond_iff_latticeRadius]
  simp only [Nat.not_le]
  change 2 * (t + j + 2) <
    (((2 * (t + j + 2) + 1 : ℕ) : ℤ)).natAbs + ((0 : ℤ)).natAbs
  have hnonneg : 0 ≤ 2 * ((t : ℤ) + (j : ℤ) + 2) + 1 := by positivity
  have habs := Int.natAbs_of_nonneg hnonneg
  norm_num at habs
  omega

private lemma coherentSourceAnchor_not_mem_small (t j : ℕ) :
    coherentSourceAnchor t j ∉ (sourceSmallDiamond t).enclosed := by
  intro h
  exact coherentSourceAnchor_not_mem_large t j
    ((sourceLargeDiamond_admissible t j).2.2.2.2.1 h)

private lemma coherentSourceDiamond_evenBoundary (n : ℕ) (he : Even n) :
    EvenBoundary (diamond n) := by
  intro v hv
  have hbc := sourceDiamond_initialBoundary he
  exact hbc.2 v.1 ((hbc.1 v).2 hv)

private lemma coherentSourceLarge_evenBoundary (t j : ℕ) :
    EvenBoundary (sourceLargeDiamond t j).enclosed :=
  coherentSourceDiamond_evenBoundary _ ⟨t + j + 2, by omega⟩

private lemma coherentSourceSmall_evenBoundary (t : ℕ) :
    EvenBoundary (sourceSmallDiamond t).enclosed :=
  coherentSourceDiamond_evenBoundary _ ⟨t / 8, by omega⟩

private noncomputable instance coherentSourceLargeHeightFintype (t j : ℕ) :
    Fintype (Height01 (sourceLargeDiamond t j).enclosed) :=
  height01Fintype _ (coherentSourceAnchor t j)
    (coherentSourceAnchor_not_mem_large t j)

private noncomputable instance coherentSourceLargeHeightNonempty (t j : ℕ) :
    Nonempty (Height01 (sourceLargeDiamond t j).enclosed) :=
  ⟨positiveAlternatingHeight _⟩

private noncomputable def coherentSourceHeightBound (t j : ℕ) : ℕ :=
  Classical.choose (exists_height_bound (D := (sourceLargeDiamond t j).enclosed))

private lemma coherentSourceHeightBound_spec (t j : ℕ) :
    ∀ h : Height01 (sourceLargeDiamond t j).enclosed,
      ∀ v : (sourceLargeDiamond t j).enclosed,
        |h.1 v| ≤ (coherentSourceHeightBound t j : ℤ) :=
  Classical.choose_spec (exists_height_bound (D := (sourceLargeDiamond t j).enclosed))

private noncomputable instance coherentSourceSignedAdmissible (t j : ℕ) :
    RaySpinkaPlanarFKG.Admissible (boundedSignedData
      (D := ((sourceLargeDiamond t j).enclosed : Set Lattice))
      (coherentSourceHeightBound t j)) :=
  boundedSigned_admissible (coherentSourceHeightBound t j)
    (planarOfHeight01 (positiveAlternatingHeight (sourceLargeDiamond t j).enclosed))
    (fun v => coherentSourceHeightBound_spec t j
      (positiveAlternatingHeight (sourceLargeDiamond t j).enclosed) ⟨v.1, v.2⟩)

/-- `(1,0)` is an odd interior vertex of every source small diamond with
`16 ≤ t`; no bounding-square substitution is used. -/
private lemma coherentOddPoint_mem_small (t : ℕ) (ht : 16 ≤ t) :
    ((1, 0) : Lattice) ∈ (sourceSmallDiamond t).enclosed := by
  change ((1, 0) : Lattice) ∈ diamond (2 * (t / 8))
  rw [mem_diamond_iff_latticeRadius]
  norm_num [latticeRadius]
  omega

private lemma coherentOddPoint_not_even : ¬ EvenVertex ((1, 0) : Lattice) := by
  norm_num [EvenVertex]

/-- The charged law really contains the raw-disagreement atom on the actual
nested source domains. -/
theorem negativeFlatSample_actualSource_mass_and_disagreement
    (t j n : ℕ) (ht : 16 ≤ t) :
    let hM := coherentSourceHeightBound_spec t j
    let hED := (sourceLargeDiamond_admissible t j).2.2.2.2.1
    let hD := coherentSourceLarge_evenBoundary t j
    let hE := coherentSourceSmall_evenBoundary t
    let k := positiveAlternatingHeight (sourceSmallDiamond t).enclosed
    let hF := (sourceSmallDiamond_admissible t ht).2.2.1
    let a := coherentSourceAnchor t j
    let ha := coherentSourceAnchor_not_mem_small t j
    retainedTwoSearchChargedHistory hM hED hD hE k hED hF a 0 ha
        (fun _ => True) (fun z => z = 0) n
        (negativeFlatSample hM hED hD hE) ≠ 0 ∧
      (historySourceColors hM (negativeFlatSample hM hED hD hE)).1 (1, 0) ≠
        (historySourceColors hM (negativeFlatSample hM hED hD hE)).2 (1, 0) := by
  dsimp only
  exact ⟨negativeFlatSample_charged_mass_ne_zero
      (coherentSourceHeightBound_spec t j)
      (sourceLargeDiamond_admissible t j).2.2.2.2.1
      (coherentSourceLarge_evenBoundary t j) (coherentSourceSmall_evenBoundary t)
      (sourceSmallDiamond_admissible t ht).2.2.1
      (coherentSourceAnchor t j) 0 (coherentSourceAnchor_not_mem_small t j)
      (sourceSmallDiamond t).target_mem n,
    negativeFlatSample_sourceColors_ne (coherentSourceHeightBound_spec t j)
      (sourceLargeDiamond_admissible t j).2.2.2.2.1
      (coherentSourceLarge_evenBoundary t j) (coherentSourceSmall_evenBoundary t)
      (coherentOddPoint_mem_small t ht) coherentOddPoint_not_even⟩

private theorem property_at_positive_mass {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {p : PMF Ω} {P : Ω → Prop}
    (hP : ∀ᵐ ω ∂p.toMeasure, P ω) {ω : Ω} (hω : p ω ≠ 0) : P ω := by
  by_contra hn
  have hnull : p.toMeasure {u | ¬ P u} = 0 := ae_iff.mp hP
  have hle : p.toMeasure {ω} ≤ p.toMeasure {u | ¬ P u} :=
    measure_mono (Set.singleton_subset_iff.mpr hn)
  rw [PMF.toMeasure_apply_singleton p ω (MeasurableSet.singleton ω), hnull] at hle
  exact hω (nonpos_iff_eq_zero.mp hle)

/-- The raw charged pair violates the almost-sure common-agreement condition
on a positive-mass successful observation. -/
theorem no_twoSearchCommonCap_protectedHistoryInput_actualSource
    (t j n : ℕ) (ht : 16 ≤ t)
    {C₀ r q L : ℕ} {C c b : ℝ}
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace
      (OrderedObservationState
        ((sourceLargeDiamond t j).enclosed : Set Lattice)
        (coherentSourceHeightBound t j) ×
        AmbientSigned
          (D := ((sourceLargeDiamond t j).enclosed : Set Lattice))
          (M := coherentSourceHeightBound t j) ×
        AmbientSigned
          (D := ((sourceLargeDiamond t j).enclosed : Set Lattice))
          (M := coherentSourceHeightBound t j))))
    (H : ProtectedHistoryInput (v := (0 : Lattice))
      (retainedTwoSearchChargedHistory (coherentSourceHeightBound_spec t j)
        (sourceLargeDiamond_admissible t j).2.2.2.2.1
        (coherentSourceLarge_evenBoundary t j) (coherentSourceSmall_evenBoundary t)
        (positiveAlternatingHeight (sourceSmallDiamond t).enclosed)
        (sourceLargeDiamond_admissible t j).2.2.2.2.1
        (sourceSmallDiamond_admissible t ht).2.2.1
        (coherentSourceAnchor t j) 0 (coherentSourceAnchor_not_mem_small t j)
        (fun _ => True) (fun z => z = 0) n).toMeasure
      ℱ
      (fun _ _ => some (sourceSmallDiamond t).enclosed)
      (twoSearchCommonCapSuccess
        (sourceLargeDiamond_admissible t j).2.2.2.2.1
        (sourceSmallDiamond_admissible t ht).2.2.1
        (coherentSourceAnchor t j) 0 (coherentSourceAnchor_not_mem_small t j))
      (historySourceColors (coherentSourceHeightBound_spec t j))
      C₀ r q L C c b) : False := by
  let hM := coherentSourceHeightBound_spec t j
  let hED := (sourceLargeDiamond_admissible t j).2.2.2.2.1
  let hD := coherentSourceLarge_evenBoundary t j
  let hE := coherentSourceSmall_evenBoundary t
  let hF := (sourceSmallDiamond_admissible t ht).2.2.1
  let a := coherentSourceAnchor t j
  let ha := coherentSourceAnchor_not_mem_small t j
  obtain ⟨hmass, hdisagree⟩ := negativeFlatSample_actualSource_mass_and_disagreement t j n ht
  have hagree := property_at_positive_mass H.commonAgreement hmass
  exact hdisagree (hagree 0 (sourceSmallDiamond t).enclosed
    (negativeFlatSample_twoSearchCommonCapSuccess hM hED hD hE hF
      a 0 ha (sourceSmallDiamond t).target_mem 0) rfl (1, 0) (coherentOddPoint_mem_small t ht))

end

end SquareIce.RaySpinka.CoherentProtectedProcess.Client
