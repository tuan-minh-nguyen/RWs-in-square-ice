import SquareIce.TorusLimit.DKKLMAdaptiveSmallWidth
import SquareIce.TorusLimit.ProtectiveFiniteFibre

set_option warningAsError true

/-!
# A supported bounded adaptive-prefix small-width client

The existing period-32 square-ice state has a positive outer circuit and a
negative inner circuit.  We take genuine two-edge-endpoint prefixes of those
circuits as two compatible adaptive reveals.  The target contains *every*
even-face vertex strictly below the positive prefix in its two-column span;
there is no vertical truncation.  It has 16 sites.  The negative-prefix reveal
lies outside that region and makes the conditioning inhomogeneous.

An exact all-plus lower bound and a negative-next-path decrement follow on the
actual filtered and projected E8 law.  This is one supported bounded prefix
application, not a uniform estimate over rectangles or over all canonical
highest-path cells.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory Set

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.AdaptiveSmallWidth.Client

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open GeometricPartialCircuit ProtectiveFiniteFibre
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise

noncomputable section

/-- A genuine prefix of the positive outer circuit. -/
def positivePrefix : List Lattice := [(28, 16), (27, 17)]

/-- A genuine prefix of the negative inner circuit, used as an additional
nonhomogeneous history/exterior reveal. -/
def negativeHistoryPrefix : List Lattice := [(24, 16), (23, 17)]

/-- A geometrically parallel possible negative prefix strictly below the
positive one.  No support for this candidate is assumed. -/
def candidateNextPrefix : List Lattice := [(28, 14), (27, 15)]

/-- A second possible negative prefix lower in the same two columns. -/
def alternateNextPrefix : List Lattice := [(28, 12), (27, 13)]

/-- A nontrivial finite next-path catalogue used below. -/
def candidateNextFamily : List (List Lattice) :=
  [candidateNextPrefix, alternateNextPrefix]


lemma positivePrefix_even : positivePrefix.Forall EvenFace := by
  norm_num [positivePrefix, EvenFace, Int.even_iff]

lemma negativeHistoryPrefix_even : negativeHistoryPrefix.Forall EvenFace := by
  norm_num [negativeHistoryPrefix, EvenFace, Int.even_iff]

/-- Exact positive spins and raw open auxiliary edges on the positive prefix. -/
noncomputable def positivePrefixReveal : EvenSpinReveal 32 :=
  signedPathReveal (by decide) true positivePrefix_even

/-- Exact negative spins and raw open auxiliary edges on the history prefix. -/
noncomputable def negativeHistoryPrefixReveal : EvenSpinReveal 32 :=
  signedPathReveal (by decide) false negativeHistoryPrefix_even

/-- The actual raw spin/auxiliary state used to support both path cells. -/
noncomputable def prefixState : SpinState 32 :=
  toSpinState (includeZeroWinding finiteState)

lemma finiteState_open_outer : actualOpenObservationCircuit finiteState true outerCircuit := by
  apply actualOpenObservationCircuit_of_signedAgreementCircuit_of_canonicalEdges
    (a := finiteState) (s := true) (γ := outerCircuit) (by decide)
  · simpa only [observationSign] using finiteState_outerCircuit
  · rfl

lemma finiteState_open_inner : actualOpenObservationCircuit finiteState false innerCircuit := by
  apply actualOpenObservationCircuit_of_signedAgreementCircuit_of_canonicalEdges
    (a := finiteState) (s := false) (γ := innerCircuit) (by decide)
  · simpa only [observationSign] using finiteState_innerCircuit
  · rfl

lemma outer_head_pair : ConsecutivePair outerCircuit (28, 16) (27, 17) := by
  refine ⟨[], outerCircuit.drop 2, ?_⟩
  norm_num [outerCircuit]

lemma inner_head_pair : ConsecutivePair innerCircuit (24, 16) (23, 17) := by
  refine ⟨[], innerCircuit.drop 2, ?_⟩
  norm_num [innerCircuit]

lemma prefixState_mem_positivePrefixReveal : prefixState ∈ positivePrefixReveal.event := by
  apply mem_signedPathReveal_of_actualOpenObservationCircuit
    (by decide) finiteState_open_outer positivePrefix_even
  · intro u hu
    norm_num [positivePrefix] at hu
    rcases hu with rfl | rfl <;> simp [outerCircuit]
  · intro u v hp
    simp only [positivePrefix, consecutivePair_two] at hp
    rcases hp with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl outer_head_pair
    · exact Or.inr outer_head_pair

lemma prefixState_mem_negativeHistoryPrefixReveal :
    prefixState ∈ negativeHistoryPrefixReveal.event := by
  apply mem_signedPathReveal_of_actualOpenObservationCircuit
    (by decide) finiteState_open_inner negativeHistoryPrefix_even
  · intro u hu
    norm_num [negativeHistoryPrefix] at hu
    rcases hu with rfl | rfl <;> simp [innerCircuit]
  · intro u v hp
    simp only [negativeHistoryPrefix, consecutivePair_two] at hp
    rcases hp with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl inner_head_pair
    · exact Or.inr inner_head_pair

lemma prefixState_mem_inter :
    prefixState ∈ positivePrefixReveal.event ∩ negativeHistoryPrefixReveal.event :=
  ⟨prefixState_mem_positivePrefixReveal, prefixState_mem_negativeHistoryPrefixReveal⟩

/-- Compatibility is proved from a common state, not postulated coordinatewise. -/
theorem prefixCompatible :
    EvenSpinReveal.Compatible positivePrefixReveal negativeHistoryPrefixReveal :=
  EvenSpinReveal.compatible_of_mem_inter prefixState_mem_inter

lemma prefixState_mem_spinPMF_support : prefixState ∈ (spinPMF 32 1 le_rfl).support := by
  rw [PMF.mem_support_iff]
  change (spinPMF 32 1 le_rfl) (toSpinState (includeZeroWinding finiteState)) ≠ 0
  rw [spinPMF_apply_toSpinState 32 (by decide)]
  have hw : stateWeight 1 (includeZeroWinding finiteState) = 1 := by
    simp [stateWeight, includeZeroWinding, finiteState, squareIceAuxiliaryState,
      ofZeroWinding, auxiliaryWeight_one (evenAgreements_union_oddAgreements _) _]
  rw [hw]
  exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.coe_ne_top⟩

/-- The two-reveal conditioning intersection has an actual supported point. -/
theorem prefixSupported :
    ∃ s ∈ positivePrefixReveal.event ∩ negativeHistoryPrefixReveal.event,
      s ∈ (spinPMF 32 1 le_rfl).support :=
  ⟨prefixState, prefixState_mem_inter, prefixState_mem_spinPMF_support⟩

/-- All even faces below `x+y=44` in the two columns of the positive prefix.
The explicit enumeration is proved below to be the *whole* fundamental-domain
region, with no vertical truncation. -/
noncomputable def belowPositivePrefix : Finset (Vertex 32) :=
  {vertexMod 32 (28, 0), vertexMod 32 (28, 2), vertexMod 32 (28, 4),
    vertexMod 32 (28, 6), vertexMod 32 (28, 8), vertexMod 32 (28, 10),
    vertexMod 32 (28, 12), vertexMod 32 (28, 14), vertexMod 32 (27, 1),
    vertexMod 32 (27, 3), vertexMod 32 (27, 5), vertexMod 32 (27, 7),
    vertexMod 32 (27, 9), vertexMod 32 (27, 11), vertexMod 32 (27, 13),
    vertexMod 32 (27, 15)}

lemma belowPositivePrefix_card : belowPositivePrefix.card = 16 := by
  decide +kernel

/-- Exact geometric characterization of the 16 enumerated vertices. -/
theorem mem_belowPositivePrefix_iff (v : Vertex 32) :
    v ∈ belowPositivePrefix ↔
      EvenFace (vertexRep 32 v) ∧
      27 ≤ (vertexRep 32 v).1 ∧ (vertexRep 32 v).1 ≤ 28 ∧
      (vertexRep 32 v).2 < 44 - (vertexRep 32 v).1 := by
  constructor
  · intro hv
    norm_num [belowPositivePrefix] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [vertexRep_vertexMod_of_coords 32 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)] <;>
      norm_num [EvenFace, Int.even_iff]
  · rintro ⟨he, hx0, hx1, hy⟩
    have hx : (vertexRep 32 v).1 = 27 ∨ (vertexRep 32 v).1 = 28 := by omega
    have hy0 : 0 ≤ (vertexRep 32 v).2 := by
      change 0 ≤ ((v.2.val : ℕ) : ℤ)
      positivity
    have hrepr : v = vertexMod 32 (vertexRep 32 v) := (vertexMod_vertexRep 32 v).symm
    rw [hrepr]
    rcases hx with hx | hx
    · have hp : vertexRep 32 v = (27, (vertexRep 32 v).2) := Prod.ext hx rfl
      rw [hp] at he hy ⊢
      interval_cases hyv : (vertexRep 32 v).2 <;>
        norm_num [EvenFace, Int.even_iff] at he <;> decide +kernel
    · have hp : vertexRep 32 v = (28, (vertexRep 32 v).2) := Prod.ext hx rfl
      rw [hp] at he hy ⊢
      interval_cases hyv : (vertexRep 32 v).2 <;>
        norm_num [EvenFace, Int.even_iff] at he <;> decide +kernel

lemma belowPositivePrefix_notMem_positiveReveal :
    ∀ x ∈ belowPositivePrefix, x ∉ positivePrefixReveal.spinSupport := by
  intro x hx hxR
  obtain ⟨u, hu, hux⟩ :=
    (mem_signedPathReveal_spinSupport (by decide) true positivePrefix_even x).mp hxR
  rw [← hux] at hx
  have hg := (mem_belowPositivePrefix_iff _).mp hx
  norm_num [positivePrefix] at hu
  rcases hu with rfl | rfl <;>
    rw [vertexRep_vertexMod_of_coords 32 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)] at hg <;>
    norm_num at hg

lemma belowPositivePrefix_notMem_negativeReveal :
    ∀ x ∈ belowPositivePrefix, x ∉ negativeHistoryPrefixReveal.spinSupport := by
  intro x hx hxR
  obtain ⟨u, hu, hux⟩ :=
    (mem_signedPathReveal_spinSupport (by decide) false negativeHistoryPrefix_even x).mp hxR
  rw [← hux] at hx
  have hg := (mem_belowPositivePrefix_iff _).mp hx
  norm_num [negativeHistoryPrefix] at hu
  rcases hu with rfl | rfl <;>
    rw [vertexRep_vertexMod_of_coords 32 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)] at hg <;>
    norm_num at hg

lemma belowPositivePrefix_even :
    ∀ x ∈ belowPositivePrefix, EvenFace (vertexRep 32 x) := by
  intro x hx
  exact ((mem_belowPositivePrefix_iff x).mp hx).1

/-- The exact conditional kernel on the actual signed E8 projection. -/
noncomputable def prefixKernel : PMF (TorusSignedState 32) :=
  ((spinPMF 32 1 le_rfl).filter
    (positivePrefixReveal.event ∩ negativeHistoryPrefixReveal.event)
    prefixSupported).map toSignedState

/-- The merged reveal still has its genuine positive projected normalizer. -/
theorem prefixMerged_totalMass_pos :
    0 < totalMass (projectedTorusSignedJointWeight (by decide : Even 32)
      (1 : ℝ) (positivePrefixReveal.merge negativeHistoryPrefixReveal prefixCompatible)) := by
  apply totalMass_projectedTorusSignedJointWeight_pos 32 (by decide) 1 le_rfl
  simpa only [EvenSpinReveal.merge_event] using prefixSupported

/-- The bounded all-plus estimate retains all 16 below-prefix sites and both
conditioning reveals, with the exact filtered-and-projected kernel. -/
theorem prefix_allPlus_lower_bound :
    ((32 * ((1 : ℝ≥0) : ℝ) ^ 4) ^ belowPositivePrefix.card)⁻¹ ≤
      prefixKernel.toMeasure.real (signedPositiveSetEvent belowPositivePrefix) := by
  exact inv_mul_le_map_filter_inter_measureReal_positiveSetEvent
    (by decide) 1 le_rfl positivePrefixReveal negativeHistoryPrefixReveal
    prefixCompatible prefixSupported belowPositivePrefix
    belowPositivePrefix_notMem_positiveReveal belowPositivePrefix_notMem_negativeReveal
    belowPositivePrefix_even

/-- In particular the all-plus numerator is nonzero on the supported cell. -/
theorem prefix_allPlus_pos :
    0 < prefixKernel.toMeasure.real (signedPositiveSetEvent belowPositivePrefix) := by
  have hδ : 0 < ((32 * ((1 : ℝ≥0) : ℝ) ^ 4) ^ belowPositivePrefix.card)⁻¹ := by
    positivity
  exact hδ.trans_le prefix_allPlus_lower_bound

/-- The two-reveal event is proper: an all-negative, all-closed raw state fails
its first positive spin constraint. -/
theorem prefix_conditioning_event_ne_univ :
    positivePrefixReveal.event ∩ negativeHistoryPrefixReveal.event ≠ Set.univ := by
  intro he
  let s : SpinState 32 := (fun _ => false, ∅)
  have hs : s ∈ positivePrefixReveal.event ∩ negativeHistoryPrefixReveal.event := by
    rw [he]
    exact Set.mem_univ _
  let v : Vertex 32 := vertexMod 32 (28, 16)
  have hv : v ∈ positivePrefixReveal.spinSupport := by
    apply (mem_signedPathReveal_spinSupport (by decide) true positivePrefix_even v).mpr
    exact ⟨(28, 16), by simp [positivePrefix], rfl⟩
  have hspin := hs.1.1 v hv
  have htrue : positivePrefixReveal.spinValue v = true := rfl
  rw [htrue] at hspin
  change (false : Bool) = true at hspin
  exact Bool.noConfusion hspin

/-- The candidate really has a vertex in the retained whole below-path set. -/
lemma candidate_head_mem_below : vertexMod 32 (28, 14) ∈ belowPositivePrefix := by
  decide +kernel

/-- One-stage (332) form on the supported two-prefix cell.  The candidate's
full signed open event (spins and `ω⁻` edges) is bounded; no unsupported claim
that the candidate occurs is needed. -/
theorem candidateNextPrefix_conditional_decrement :
    prefixKernel.toMeasure.real (signedOpenPathEvent false candidateNextPrefix) ≤
      1 - ((32 * ((1 : ℝ≥0) : ℝ) ^ 4) ^ belowPositivePrefix.card)⁻¹ := by
  apply map_filter_inter_negativePath_le_one_sub_inv
    (by decide) 1 le_rfl positivePrefixReveal negativeHistoryPrefixReveal
    prefixCompatible prefixSupported belowPositivePrefix
    belowPositivePrefix_notMem_positiveReveal belowPositivePrefix_notMem_negativeReveal
    belowPositivePrefix_even (u := (28, 14))
  · simp [candidateNextPrefix]
  · exact candidate_head_mem_below

/-- Every path in the two-member catalogue has a vertex in the whole
below-prefix region. -/
theorem candidateNextFamily_mem_below :
    ∀ γ ∈ candidateNextFamily, ∃ u, u ∈ γ ∧ vertexMod 32 u ∈ belowPositivePrefix := by
  intro γ hγ
  simp [candidateNextFamily] at hγ
  rcases hγ with rfl | rfl
  · exact ⟨(28, 14), by simp [candidateNextPrefix], candidate_head_mem_below⟩
  · exact ⟨(28, 12), by simp [alternateNextPrefix], by decide +kernel⟩

/-- The finite-family (332) form: the full union of both candidate next-path
events is bounded on the actual two-prefix conditional kernel. -/
theorem candidateNextFamily_conditional_decrement :
    prefixKernel.toMeasure.real (signedOpenPathFamilyEvent false candidateNextFamily) ≤
      1 - ((32 * ((1 : ℝ≥0) : ℝ) ^ 4) ^ belowPositivePrefix.card)⁻¹ := by
  exact map_filter_inter_negativePathFamily_le_one_sub_inv
    (by decide) 1 le_rfl positivePrefixReveal negativeHistoryPrefixReveal
    prefixCompatible prefixSupported belowPositivePrefix
    belowPositivePrefix_notMem_positiveReveal belowPositivePrefix_notMem_negativeReveal
    belowPositivePrefix_even candidateNextFamily candidateNextFamily_mem_below

end

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.AdaptiveSmallWidth.Client
