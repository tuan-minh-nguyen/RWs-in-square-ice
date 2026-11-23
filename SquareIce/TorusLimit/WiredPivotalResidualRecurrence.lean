import SquareIce.TorusLimit.WiredPivotalNextLevel

/-!
# Packing residuals as adaptive uncovered probabilities

The residual in `WiredPivotalNextLevel` is not an auxiliary artificial
remainder.  On a next-level profile no eligible old branch can occur, hence
being outside all selected inserted profiles is exactly being pivotal-
uncovered for the selected family.  Choosing the all-candidate packing at
each level therefore gives an actual `AdaptiveCutArmBudget`.

The existing scaled adaptive recurrence consequently becomes

  `2^k p_(k+1) ≤ p_1 + Σ_(j<k) 2^(j+1) u_(j+1)`,

where `u_(j+1)` is the exact residual of the chosen level-`j+1` packing.
The candidate charge and `2*n*n` geometric loss are retained separately.
No coverage, residual decay, arm exponent, `thm:main`, or `qip` is asserted.

The public implementation comparison is the complete proof of
`ElboimSly.Paper.Heavy.greedy_separated` in
`scottnarmstrong/elboim-sly` at commit
`3191c5f9c55c0662ee0bc92b8c79ff27f22f7d46` (Apache-2.0, Lean 4.35.0).
That source extracts a separated family and charges deleted conflict
neighbourhoods.  Neither its declaration nor its later toolchain is imported;
the residual/uncovered identification and recurrence below use only the
current square-ice interfaces.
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

/-- On the next-level event, the old branch of every eligible candidate is
excluded.  Thus the exact packing residual is the ordinary pivotal-uncovered
event for the subtype of selected candidates.  No packing independence is
needed for this pointwise equivalence. -/
theorem cutArmPackingResidualEvent_iff_pivotalUncovered
    (A : Finset (CutArmCandidate n B seed R r m))
    (ξ : NonnegativeTorusHeight n) :
    cutArmPackingResidualEvent A ξ ↔
      PivotalUncovered (fun i : {f : CutArmCandidate n B seed R r m // f ∈ A} =>
        i.1.1) (AbsoluteCutArmTail seed R r (m + 1)) ξ := by
  constructor
  · rintro ⟨hnext, hnot⟩
    refine ⟨hnext, ?_⟩
    rintro ⟨i, hi⟩
    rcases (i.1.1.mem_iff ξ).1 hi with hold | hnew
    · have hOldNext : AbsoluteCutArmTail seed R r (m + 1) i.1.1.old := by
        rwa [← hold]
      exact i.1.2.2.1 hOldNext
    · exact hnot ⟨i.1, i.2, hnew.symm⟩
  · rintro ⟨hnext, hnot⟩
    refine ⟨hnext, ?_⟩
    rintro ⟨f, hf, hnew⟩
    apply hnot
    exact ⟨⟨f, hf⟩, (f.1.mem_iff ξ).2 (Or.inr hnew.symm)⟩

/-- Normalized form of the pointwise residual/uncovered identification, in
the original positively wired zero-winding torus sector. -/
theorem cutArmPackingResidualProbability_eq_uncovered
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (A : Finset (CutArmCandidate n B seed R r m)) :
    cutArmPackingResidualProbability A =
      @cutArmUncoveredProbability n _ B _
        {f : CutArmCandidate n B seed R r m // f ∈ A}
        (fun i => i.1.1) seed R r (m + 1) := by
  unfold cutArmPackingResidualProbability cutArmUncoveredProbability
  apply integral_congr_ae
  filter_upwards with ω
  by_cases h : cutArmPackingResidualEvent A (positiveBoundaryAbsoluteHeight ω)
  · have hu := (cutArmPackingResidualEvent_iff_pivotalUncovered A _).1 h
    simp [h, hu]
  · have hu : ¬ PivotalUncovered
        (fun i : {f : CutArmCandidate n B seed R r m // f ∈ A} => i.1.1)
        (AbsoluteCutArmTail seed R r (m + 1))
        (positiveBoundaryAbsoluteHeight ω) := fun hu =>
      h ((cutArmPackingResidualEvent_iff_pivotalUncovered A _).2 hu)
    simp [h, hu]

/-- The canonical all-candidate restricted packing supplied by the exact
next-level theorem.  Its multiplicity conflict factor remains the actual
finite conflict degree; the geometric theorem later bounds it by `2*n*n`. -/
noncomputable def cutArmResidualPacking
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    Finset (CutArmCandidate n B seed R r m) :=
  Classical.choose (exists_cutArm_restricted_nextLevel_packing
    (B := B) (seed := seed) (R := R) (r := r) (m := m) Finset.univ)

lemma cutArmResidualPacking_spec
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    cutArmResidualPacking (B := B) seed R r m ⊆ Finset.univ ∧
      FibreKeyIndependent (fun f : CutArmCandidate n B seed R r m => f.1.old)
        (fun f => f.1.new) (cutArmResidualPacking (B := B) seed R r m) ∧
      ((Finset.univ : Finset (CutArmCandidate n B seed R r m)) = ∅ ∨
        (cutArmResidualPacking (B := B) seed R r m).Nonempty) ∧
      (∀ {i j}, i ∈ cutArmResidualPacking (B := B) seed R r m →
        j ∈ cutArmResidualPacking (B := B) seed R r m → i ≠ j → ∀ ξ,
        i.1.Mem ξ → j.1.Mem ξ → False) ∧
      cutArmCandidateChargeOn (B := B) (seed := seed) (R := R) (r := r) (m := m)
        Finset.univ ≤
        (fibreConflictDegree (fun f : CutArmCandidate n B seed R r m => f.1.old)
          (fun f => f.1.new) Finset.univ : ℝ) *
          cutArmPackingProbability B seed R r m (cutArmResidualPacking (B := B) seed R r m) ∧
      cutArmPackingProbability B seed R r m (cutArmResidualPacking (B := B) seed R r m) +
        cutArmPackingResidualProbability (cutArmResidualPacking (B := B) seed R r m) =
        cutArmProbability B seed R r (m + 1) := by
  exact Classical.choose_spec (exists_cutArm_restricted_nextLevel_packing
    (B := B) (seed := seed) (R := R) (r := r) (m := m) Finset.univ)

/-- Old/new-key independence of the canonical selected family. -/
lemma cutArmResidualPacking_keyIndependent
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    FibreKeyIndependent (fun f : CutArmCandidate n B seed R r m => f.1.old)
      (fun f => f.1.new) (cutArmResidualPacking (B := B) seed R r m) :=
  (cutArmResidualPacking_spec (B := B) seed R r m).2.1

/-- Actual pivotal fibres in distinct selected candidates cannot both occur
on one absolute profile. -/
lemma cutArmResidualPacking_disjoint
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ)
    {i j : CutArmCandidate n B seed R r m}
    (hi : i ∈ cutArmResidualPacking (B := B) seed R r m)
    (hj : j ∈ cutArmResidualPacking (B := B) seed R r m) (hij : i ≠ j) (ξ) :
    i.1.Mem ξ → j.1.Mem ξ → False :=
  (cutArmResidualPacking_spec (B := B) seed R r m).2.2.2.1 hi hj hij ξ

/-- Exact selected-plus-residual decomposition for the canonical packing. -/
lemma cutArmResidualPacking_partition
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    cutArmPackingProbability B seed R r m (cutArmResidualPacking (B := B) seed R r m) +
      cutArmPackingResidualProbability (cutArmResidualPacking (B := B) seed R r m) =
      cutArmProbability B seed R r (m + 1) :=
  (cutArmResidualPacking_spec (B := B) seed R r m).2.2.2.2.2

/-- The chosen packings assemble into a genuine shifted adaptive budget.  At
stage `k` the fibres come from the candidates for the transition to level
`k+2`; full coverage is not a field of the budget and is not claimed. -/
noncomputable def cutArmResidualAdaptiveBudget
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) :
    AdaptiveCutArmBudget n B seed R r where
  Index k := {f : CutArmCandidate n B seed R r (k + 1) //
    f ∈ cutArmResidualPacking (B := B) seed R r (k + 1)}
  fintype _ := inferInstance
  fibre _ i := i.1.1
  disjoint k {i j} hij ξ hi hj := by
    exact cutArmResidualPacking_disjoint (B := B) seed R r (k + 1)
      i.2 j.2 (fun h => hij (Subtype.ext h)) ξ hi hj
  previousOld _ i := i.1.2.1
  previousNew _ i := le_trans (Nat.le_succ _) i.1.2.2.2
  oldNotNext _ i := i.1.2.2.1
  nextNew _ i := i.1.2.2.2

/-- The adaptive uncovered probability of the canonical budget is literally
its next-level packing residual, with no new remainder normalization. -/
lemma cutArmResidualAdaptiveBudget_uncoveredProbability
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (k : ℕ) :
    (cutArmResidualAdaptiveBudget (B := B) seed R r).uncoveredProbability k =
      cutArmPackingResidualProbability (cutArmResidualPacking (B := B) seed R r (k + 1)) := by
  symm
  simpa only [AdaptiveCutArmBudget.uncoveredProbability,
    cutArmResidualAdaptiveBudget] using
    (cutArmPackingResidualProbability_eq_uncovered
      (B := B) (seed := seed) (R := R) (r := r)
      (m := k + 1) (cutArmResidualPacking (B := B) seed R r (k + 1)))

/-- **Scaled iterated next-level residual recurrence.**  Every displayed
uncovered term is the exact residual probability of the canonical actual
packing.  In particular this remains valid when residuals are large. -/
theorem two_pow_mul_cutArmProbability_succ_le_initial_add_residuals
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (k : ℕ) :
    (2 : ℝ) ^ k * cutArmProbability B seed R r (k + 1) ≤
      cutArmProbability B seed R r 1 +
        ∑ j ∈ Finset.range k, (2 : ℝ) ^ (j + 1) *
          cutArmPackingResidualProbability
            (cutArmResidualPacking (B := B) seed R r (j + 1)) := by
  have h := (cutArmResidualAdaptiveBudget (B := B) seed R r).two_pow_mul_levelProbability_le k
  simpa only [AdaptiveCutArmBudget.levelProbability, Nat.zero_add,
    cutArmResidualAdaptiveBudget_uncoveredProbability] using h

/-- One-step specialization, stated directly with the original preceding and
next arm probabilities and the exact canonical residual. -/
theorem cutArmProbability_add_two_le_half_previous_add_residual
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    cutArmProbability B seed R r (m + 2) ≤
      (1 : ℝ) / 2 * cutArmProbability B seed R r (m + 1) +
        cutArmPackingResidualProbability (cutArmResidualPacking (B := B) seed R r (m + 1)) := by
  have h := (cutArmResidualAdaptiveBudget (B := B) seed R r).levelProbability_succ_le m
  simpa only [AdaptiveCutArmBudget.levelProbability, Nat.add_assoc, Nat.reduceAdd,
    cutArmResidualAdaptiveBudget_uncoveredProbability] using h

/-- The canonical packing retains the explicit torus-volume conflict loss.
This is kept separate from the residual recurrence: no residual estimate is
being inferred from a charge bound. -/
theorem cutArmCandidateCharge_le_geometric_mul_residualPackingProbability
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    cutArmCandidateCharge B seed R r m ≤
      ((2 * n * n : ℕ) : ℝ) *
        cutArmPackingProbability B seed R r m (cutArmResidualPacking (B := B) seed R r m) := by
  have h := (cutArmResidualPacking_spec (B := B) seed R r m).2.2.2.2.1
  rw [cutArmCandidateChargeOn_univ] at h
  have hdegreeNat : fibreConflictDegree
      (fun f : CutArmCandidate n B seed R r m => f.1.old)
      (fun f => f.1.new) Finset.univ ≤ 2 * n * n := by
    simpa only [cutArmConflictDegree] using
      cutArmConflictDegree_le_two_mul_sq B seed R r m
  have hdegree : (fibreConflictDegree
      (fun f : CutArmCandidate n B seed R r m => f.1.old)
      (fun f => f.1.new) Finset.univ : ℝ) ≤ ((2 * n * n : ℕ) : ℝ) := by
    exact_mod_cast hdegreeNat
  exact h.trans (mul_le_mul_of_nonneg_right hdegree
    (cutArmPackingProbability_nonneg (cutArmResidualPacking (B := B) seed R r m)))

end
end SquareIce.TorusLimit
