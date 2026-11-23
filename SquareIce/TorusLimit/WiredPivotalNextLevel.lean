import SquareIce.TorusLimit.WiredPivotalGeometricDegree

/-!
# Restricted pivotal packings and the exact next-level remainder

The quantitative old/new-key packing in `WiredPivotalMatching` charges all
candidate weight to a disjoint selected family. This module makes that
statement usable for a *restricted* finite candidate class, as needed by an
exploration or cellwise argument. No coverage field is added.

For a candidate class `S`, the selected inserted event is proved to be an
actual subset of the next-level arm event. Its complement inside that event
is retained as an explicit residual probability. If `d` is the exact finite
conflict degree of `S`, then

  `charge(S) ≤ d * selectedProbability`,
  `selectedProbability + residualProbability = nextProbability`.

Consequently `charge(S) + d * residualProbability ≤ d * nextProbability`.
For all candidates, the geometric degree theorem replaces `d` by `2*n*n`.
The remaining charge and residual estimates are deliberately separate open
inputs; no scale-uniform arm decay follows from the algebra in this file.

The finite separated-family mechanism was checked against the complete proof
of `ElboimSly.Paper.Heavy.Six.greedy_separated` in
`scottnarmstrong/elboim-sly`, immutable commit
`3191c5f9c55c0662ee0bc92b8c79ff27f22f7d46` (Apache-2.0, Lean 4.35.0).
That source deletes a bounded conflict neighbourhood and charges its deletion.
The proof below instead uses the root's maximum-weight old/new-key packing;
the external source is not imported and no external declaration is assumed.
-/

open scoped BigOperators ENNReal Classical
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

variable {n : ℕ} [NeZero n] {B : Set (Vertex n)}
variable {seed : Lattice} {R r : ℝ} {m : ℕ}

/-- Candidate charge carried by an arbitrary finite class. Multiplicity of
old profiles reaching the same inserted profile is intentionally retained. -/
def cutArmCandidateChargeOn [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (S : Finset (CutArmCandidate n B seed R r m)) : ℝ :=
  (∑ f ∈ S, cutArmCandidateWeight B f) /
    (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ)

/-- Restricted candidate charge is nonnegative, with the same finite-sector
normalisation as the original candidate charge. -/
lemma cutArmCandidateChargeOn_nonneg
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (S : Finset (CutArmCandidate n B seed R r m)) :
    0 ≤ cutArmCandidateChargeOn S := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun f _hf => insertedProfileMass_nonneg B f.1.new

/-- The part of the next-level event not selected by a packing. This is an
absolute-profile event, not an assertion that the profile has no other
possible pivotal representation. -/
def cutArmPackingResidualEvent
    (A : Finset (CutArmCandidate n B seed R r m))
    (ξ : NonnegativeTorusHeight n) : Prop :=
  AbsoluteCutArmTail seed R r (m + 1) ξ ∧ ¬ cutArmPackingInsertedEvent A ξ

/-- Probability of the exact next-level complement of the selected inserted
profiles in the original positively wired zero-winding torus sector. -/
def cutArmPackingResidualProbability
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (A : Finset (CutArmCandidate n B seed R r m)) : ℝ :=
  ∫ ω, (if cutArmPackingResidualEvent A (positiveBoundaryAbsoluteHeight ω)
    then (1 : ℝ) else 0) ∂positiveBoundaryZeroWindingMeasure n B

/-- Every inserted profile in an actual cut-arm packing belongs to the literal
next-level event. -/
lemma AbsoluteCutArmTail_of_cutArmPackingInsertedEvent
    {A : Finset (CutArmCandidate n B seed R r m)} {ξ : NonnegativeTorusHeight n}
    (h : cutArmPackingInsertedEvent A ξ) :
    AbsoluteCutArmTail seed R r (m + 1) ξ := by
  obtain ⟨f, _hf, hnew⟩ := h
  rw [← hnew]
  exact f.2.2.2

/-- The residual event is disjoint from the selected inserted event. -/
lemma not_cutArmPackingResidualEvent_of_inserted
    {A : Finset (CutArmCandidate n B seed R r m)} {ξ : NonnegativeTorusHeight n}
    (h : cutArmPackingInsertedEvent A ξ) : ¬ cutArmPackingResidualEvent A ξ :=
  fun hres => hres.2 h

/-- The selected probability is a nonnegative finite-sector probability. -/
lemma cutArmPackingProbability_nonneg
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (A : Finset (CutArmCandidate n B seed R r m)) :
    0 ≤ cutArmPackingProbability B seed R r m A := by
  unfold cutArmPackingProbability
  apply integral_nonneg
  intro ω
  simp only [Pi.zero_apply]
  split_ifs <;> norm_num

lemma cutArmPackingResidualProbability_nonneg
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (A : Finset (CutArmCandidate n B seed R r m)) :
    0 ≤ cutArmPackingResidualProbability A := by
  unfold cutArmPackingResidualProbability
  apply integral_nonneg
  intro ω
  simp only [Pi.zero_apply]
  split_ifs <;> norm_num

/-- **Exact next-level decomposition.** No next-level profile outside the
selected event is dropped from the accounting. -/
theorem cutArmPackingProbability_add_residualProbability
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (A : Finset (CutArmCandidate n B seed R r m)) :
    cutArmPackingProbability B seed R r m A + cutArmPackingResidualProbability A =
      cutArmProbability B seed R r (m + 1) := by
  rw [cutArmPackingProbability, cutArmPackingResidualProbability,
    cutArmProbability, integral_wired_indicator_eq_count_div_card,
    integral_wired_indicator_eq_count_div_card,
    integral_wired_indicator_eq_count_div_card, ← add_div]
  congr 1
  unfold finiteEventCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _hω
  by_cases hI : cutArmPackingInsertedEvent A (positiveBoundaryAbsoluteHeight ω)
  · have hA : AbsoluteCutArmTail seed R r (m + 1)
        (positiveBoundaryAbsoluteHeight ω) :=
      AbsoluteCutArmTail_of_cutArmPackingInsertedEvent hI
    simp [hI, hA, cutArmPackingResidualEvent]
  · by_cases hA : AbsoluteCutArmTail seed R r (m + 1)
        (positiveBoundaryAbsoluteHeight ω) <;>
      simp [hI, hA, cutArmPackingResidualEvent]

/-- In particular the selected packing is a genuine next-level lower bound. -/
theorem cutArmPackingProbability_le_succ
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (A : Finset (CutArmCandidate n B seed R r m)) :
    cutArmPackingProbability B seed R r m A ≤ cutArmProbability B seed R r (m + 1) := by
  have h := cutArmPackingProbability_add_residualProbability
    (B := B) (seed := seed) (R := R) (r := r) (m := m) A
  have hres := cutArmPackingResidualProbability_nonneg
    (B := B) (seed := seed) (R := R) (r := r) (m := m) A
  linarith

/-- For a key-independent selection, distinct selected candidates have
distinct inserted profiles, so their wired profile masses add exactly. -/
lemma sum_cutArmCandidateWeight_eq_packingCount
    (A : Finset (CutArmCandidate n B seed R r m))
    (hkeys : FibreKeyIndependent
      (fun f : CutArmCandidate n B seed R r m => f.1.old)
      (fun f => f.1.new) A) :
    (∑ f ∈ A, cutArmCandidateWeight B f) = finiteEventCount
      (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
        cutArmPackingInsertedEvent A (positiveBoundaryAbsoluteHeight ω)) := by
  classical
  let I := {f : CutArmCandidate n B seed R r m // f ∈ A}
  letI : Fintype I := Fintype.ofFinite _
  let g : I → PivotalFibre n B := fun i => i.1.1
  have hdis : ∀ {i j : I}, i ≠ j →
      ∀ (ω : PositiveBoundaryZeroWindingEnvironment n B),
        positiveBoundaryAbsoluteHeight ω = (g i).new →
        positiveBoundaryAbsoluteHeight ω = (g j).new → False := by
    intro i j hij ω hi hj
    have heq : (g i).new = (g j).new := hi.symm.trans hj
    exact hkeys i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h)) (Or.inr heq)
  have hcover := sum_fibreCount_eq_eventCount_of_exactCover
    (F := fun i (ω : PositiveBoundaryZeroWindingEnvironment n B) =>
      positiveBoundaryAbsoluteHeight ω = (g i).new)
    (P := fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
      ∃ i : I, positiveBoundaryAbsoluteHeight ω = (g i).new)
    hdis (fun _ _ h => ⟨_, h⟩) (fun _ h => h)
  calc
    (∑ f ∈ A, cutArmCandidateWeight B f) =
        ∑ i : I, cutArmCandidateWeight B i.1 :=
      Finset.sum_subtype A (fun _ => Iff.rfl) (cutArmCandidateWeight B)
    _ = finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
        ∃ i : I, positiveBoundaryAbsoluteHeight ω = (g i).new) := by
      simpa only [cutArmCandidateWeight, insertedProfileMass, g] using hcover
    _ = _ := by
      apply congrArg finiteEventCount
      funext ω
      apply propext
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i.1, i.2, hi.symm⟩
      · rintro ⟨f, hf, heq⟩
        exact ⟨⟨f, hf⟩, heq.symm⟩

/-- Normalized form of exact selected-profile additivity. -/
lemma cutArmPackingProbability_eq_sum_weight_div_card
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (A : Finset (CutArmCandidate n B seed R r m))
    (hkeys : FibreKeyIndependent
      (fun f : CutArmCandidate n B seed R r m => f.1.old)
      (fun f => f.1.new) A) :
    cutArmPackingProbability B seed R r m A =
      (∑ f ∈ A, cutArmCandidateWeight B f) /
        (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) := by
  rw [cutArmPackingProbability, integral_wired_indicator_eq_count_div_card,
    ← sum_cutArmCandidateWeight_eq_packingCount A hkeys]

/-- **Quantitative packing of an arbitrary finite candidate class.** The
charge loss uses the exact conflict degree of that class, and the full
next-level residual is retained. -/
theorem exists_cutArm_restricted_nextLevel_packing
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (S : Finset (CutArmCandidate n B seed R r m)) :
    ∃ A : Finset (CutArmCandidate n B seed R r m), A ⊆ S ∧
      FibreKeyIndependent (fun f : CutArmCandidate n B seed R r m => f.1.old)
        (fun f => f.1.new) A ∧
      (S = ∅ ∨ A.Nonempty) ∧
      (∀ {i j}, i ∈ A → j ∈ A → i ≠ j → ∀ ξ,
        i.1.Mem ξ → j.1.Mem ξ → False) ∧
      cutArmCandidateChargeOn S ≤
        (fibreConflictDegree (fun f : CutArmCandidate n B seed R r m => f.1.old)
          (fun f => f.1.new) S : ℝ) * cutArmPackingProbability B seed R r m A ∧
      cutArmPackingProbability B seed R r m A + cutArmPackingResidualProbability A =
        cutArmProbability B seed R r (m + 1) := by
  classical
  let old : CutArmCandidate n B seed R r m → NonnegativeTorusHeight n := fun f => f.1.old
  let new : CutArmCandidate n B seed R r m → NonnegativeTorusHeight n := fun f => f.1.new
  let w : CutArmCandidate n B seed R r m → ℝ := cutArmCandidateWeight B
  have hw : ∀ f, 0 ≤ w f := fun f => insertedProfileMass_nonneg B f.1.new
  obtain ⟨A, hAS, hkeys, hAne, hmass⟩ :=
    exists_fibreKey_packing_degree old new w hw S
  have hcard : (0 : ℝ) < Fintype.card
      (PositiveBoundaryZeroWindingEnvironment n B) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card
      (PositiveBoundaryZeroWindingEnvironment n B))
  have hcharge : cutArmCandidateChargeOn S ≤
      (fibreConflictDegree old new S : ℝ) * cutArmPackingProbability B seed R r m A := by
    rw [cutArmCandidateChargeOn, cutArmPackingProbability_eq_sum_weight_div_card A hkeys]
    calc
      (∑ f ∈ S, cutArmCandidateWeight B f) /
          (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) ≤
        ((fibreConflictDegree old new S : ℝ) * ∑ f ∈ A, cutArmCandidateWeight B f) /
          (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) := by
        apply div_le_div_of_nonneg_right _ hcard.le
        simpa only [w, old, new] using hmass
      _ = (fibreConflictDegree old new S : ℝ) *
          ((∑ f ∈ A, cutArmCandidateWeight B f) /
            (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ)) := by ring
  refine ⟨A, hAS, hkeys, hAne, ?_, hcharge,
    cutArmPackingProbability_add_residualProbability A⟩
  intro i j hi hj hij ξ hmi hmj
  exact (PivotalFibre.disjoint_of_event_keys
    (fun f : CutArmCandidate n B seed R r m => f.1)
    (AbsoluteCutArmTail seed R r (m + 1))
    (fun f => f.2.2.1) (fun f => f.2.2.2) A hkeys hi hj hij ξ) ⟨hmi, hmj⟩

/-- The residual-inclusive form of restricted charge retention: the amount
paid for the selected event and the exact residual cannot exceed the same
multiple of the whole next-level probability. -/
theorem exists_cutArm_restricted_charge_residual_budget
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (S : Finset (CutArmCandidate n B seed R r m)) :
    ∃ A : Finset (CutArmCandidate n B seed R r m), A ⊆ S ∧
      FibreKeyIndependent (fun f : CutArmCandidate n B seed R r m => f.1.old)
        (fun f => f.1.new) A ∧
      let d := (fibreConflictDegree
        (fun f : CutArmCandidate n B seed R r m => f.1.old) (fun f => f.1.new) S : ℝ)
      cutArmCandidateChargeOn S + d * cutArmPackingResidualProbability A ≤
        d * cutArmProbability B seed R r (m + 1) := by
  obtain ⟨A, hAS, hkeys, _hAne, _hdis, hcharge, hpartition⟩ :=
    exists_cutArm_restricted_nextLevel_packing (B := B) (seed := seed) S
  refine ⟨A, hAS, hkeys, ?_⟩
  dsimp only
  have hmul := mul_le_mul_of_nonneg_left hpartition.le
    (Nat.cast_nonneg (fibreConflictDegree
      (fun f : CutArmCandidate n B seed R r m => f.1.old) (fun f => f.1.new) S))
  nlinarith

/-- On all candidates, restricted charge is the root's original candidate
charge definitionally. -/
lemma cutArmCandidateChargeOn_univ
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] :
    cutArmCandidateChargeOn (B := B) (seed := seed) (R := R) (r := r) (m := m)
      Finset.univ = cutArmCandidateCharge B seed R r m := by
  rfl

/-- **Geometric next-level budget for all candidates.** The conflict factor
is the actual torus-volume bound `2*n*n`, not a uniform degree assumption. -/
theorem exists_cutArm_geometric_nextLevel_budget
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] :
    ∃ A : Finset (CutArmCandidate n B seed R r m),
      (∀ {i j}, i ∈ A → j ∈ A → i ≠ j → ∀ ξ,
        i.1.Mem ξ → j.1.Mem ξ → False) ∧
      cutArmCandidateCharge B seed R r m ≤
        ((2 * n * n : ℕ) : ℝ) * cutArmPackingProbability B seed R r m A ∧
      cutArmPackingProbability B seed R r m A + cutArmPackingResidualProbability A =
        cutArmProbability B seed R r (m + 1) ∧
      cutArmCandidateCharge B seed R r m +
          ((2 * n * n : ℕ) : ℝ) * cutArmPackingResidualProbability A ≤
        ((2 * n * n : ℕ) : ℝ) * cutArmProbability B seed R r (m + 1) := by
  obtain ⟨A, _hAS, _hkeys, _hAne, hdis, hcharge, hpartition⟩ :=
    exists_cutArm_restricted_nextLevel_packing (B := B) (seed := seed)
      (R := R) (r := r) (m := m) Finset.univ
  have hdegreeNat : fibreConflictDegree
      (fun f : CutArmCandidate n B seed R r m => f.1.old) (fun f => f.1.new)
      Finset.univ ≤ 2 * n * n := by
    simpa only [cutArmConflictDegree] using
      cutArmConflictDegree_le_two_mul_sq B seed R r m
  have hdegree : (fibreConflictDegree
      (fun f : CutArmCandidate n B seed R r m => f.1.old) (fun f => f.1.new)
      Finset.univ : ℝ) ≤ ((2 * n * n : ℕ) : ℝ) := by exact_mod_cast hdegreeNat
  have hP := cutArmPackingProbability_nonneg (B := B) (seed := seed)
    (R := R) (r := r) (m := m) A
  have hU := cutArmPackingResidualProbability_nonneg (B := B) (seed := seed)
    (R := R) (r := r) (m := m) A
  have hchargeGeom : cutArmCandidateCharge B seed R r m ≤
      ((2 * n * n : ℕ) : ℝ) * cutArmPackingProbability B seed R r m A := by
    rw [← cutArmCandidateChargeOn_univ]
    exact hcharge.trans (mul_le_mul_of_nonneg_right hdegree hP)
  refine ⟨A, hdis, hchargeGeom, hpartition, ?_⟩
  have hnext : ((2 * n * n : ℕ) : ℝ) *
      (cutArmPackingProbability B seed R r m A + cutArmPackingResidualProbability A) =
      ((2 * n * n : ℕ) : ℝ) * cutArmProbability B seed R r (m + 1) := by
    rw [hpartition]
  nlinarith

/-- Candidate charge is dominated by the geometric volume factor times the
actual next-level arm probability. This is a lower comparison for next-level
mass, auxiliary to the root's preceding-level upper estimate. -/
theorem cutArmCandidateCharge_le_geometric_mul_succ_probability
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] :
    cutArmCandidateCharge B seed R r m ≤
      ((2 * n * n : ℕ) : ℝ) * cutArmProbability B seed R r (m + 1) := by
  obtain ⟨A, _hdis, hcharge, _hpartition, _hbudget⟩ :=
    exists_cutArm_geometric_nextLevel_budget (B := B) (seed := seed)
      (R := R) (r := r) (m := m)
  exact hcharge.trans (mul_le_mul_of_nonneg_left
    (cutArmPackingProbability_le_succ A) (Nat.cast_nonneg _))

/-- If a future geometric or exploration argument supplies a candidate-charge
lower bound relative to the preceding arm probability, the selected packing
turns it into a next-level lower bound with the explicit conflict loss. -/
theorem geometric_nextLevel_lower_of_candidateCharge_lower
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    {c : ℝ} (hcharge : c * cutArmProbability B seed R r m ≤
      cutArmCandidateCharge B seed R r m) :
    c * cutArmProbability B seed R r m ≤
      ((2 * n * n : ℕ) : ℝ) * cutArmProbability B seed R r (m + 1) :=
  hcharge.trans cutArmCandidateCharge_le_geometric_mul_succ_probability

end
end SquareIce.TorusLimit
