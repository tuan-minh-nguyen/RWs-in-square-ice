import SquareIce.TorusLimit.WiredPivotalResidualMassBound

/-!
# Residual-optimal old/new-key packings and maximal-fibre penalties

The finite family of all old/new-key-independent packings is nonempty, so a
packing minimizing the *actual* next-level residual exists. This is a
residual optimum, not a claim that the previous greedy packing was already
optimal. It retains every inserted-profile multiplicity and the original
positively wired zero-winding law.

Two consequences are proved. First, the optimal residual is at most the
canonical residual, hence it inherits the exact candidate-count penalty with
geometric loss `2*n*n - 1`. Second, comparison with every singleton packing
gives, for each candidate `f`,

  `weight(f) / card Ω + residualOpt ≤ nextProbability`.

Thus the largest genuine signed-fibre weight supplies a subtraction which can
be larger than the count/conflict-degree subtraction when many candidates
collide. Every optimal selected packing also satisfies the exact half-
previous-level estimate. Choosing these packings level by level gives a new
adaptive budget and the same scaled recurrence, now with residual-optimal
uncovered terms. No uniform residual ratio, full coverage, arm decay,
`thm:main`, or `qip` is asserted.

The finite extremizer mechanism was reviewed against Mathlib's complete
`Finset.exists_max_image`, `Finset.exists_min_image`, and
`SimpleGraph.exists_isExtremal_iff_exists` proof bodies at commit
`0df444a360eaa60ab8c11dca51a86af692955474` (Apache-2.0, Lean 4.33.1).
No separately downloaded Lean module or compiled copy is imported; the proof
uses only the project's pinned Mathlib and native square-ice declarations.
-/

open scoped BigOperators ENNReal Classical
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false
set_option linter.style.haveILetI false

variable {n : ℕ} [NeZero n] {B : Set (Vertex n)}
variable {seed : Lattice} {R r : ℝ} {m : ℕ}

/-- Every old/new-key-independent finset of candidates, retained as a genuine
finite type so that residual minimization needs no analytic compactness. -/
def cutArmIndependentPackings
    (B : Set (Vertex n)) (seed : Lattice) (R r : ℝ) (m : ℕ) :
    Finset (Finset (CutArmCandidate n B seed R r m)) :=
  Finset.univ.filter fun A =>
    FibreKeyIndependent (fun f : CutArmCandidate n B seed R r m => f.1.old)
      (fun f => f.1.new) A

lemma mem_cutArmIndependentPackings
    {A : Finset (CutArmCandidate n B seed R r m)} :
    A ∈ cutArmIndependentPackings B seed R r m ↔
      FibreKeyIndependent (fun f : CutArmCandidate n B seed R r m => f.1.old)
        (fun f => f.1.new) A := by
  classical
  simp [cutArmIndependentPackings]

lemma cutArmIndependentPackings_nonempty :
    (cutArmIndependentPackings B seed R r m).Nonempty := by
  classical
  refine ⟨∅, (mem_cutArmIndependentPackings (B := B) (seed := seed)
    (R := R) (r := r) (m := m)).2 ?_⟩
  simp [FibreKeyIndependent]

/-- Finite residual optimization over all old/new-key matchings. The minimum
is among actual residual probabilities; selected probability is therefore
maximized by the exact selected/residual partition. -/
theorem exists_cutArm_residualOptimalPacking
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    ∃ A : Finset (CutArmCandidate n B seed R r m),
      FibreKeyIndependent (fun f : CutArmCandidate n B seed R r m => f.1.old)
        (fun f => f.1.new) A ∧
      ∀ C : Finset (CutArmCandidate n B seed R r m),
        FibreKeyIndependent (fun f : CutArmCandidate n B seed R r m => f.1.old)
          (fun f => f.1.new) C →
        cutArmPackingResidualProbability A ≤ cutArmPackingResidualProbability C := by
  classical
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image
    (cutArmIndependentPackings B seed R r m)
    (fun A => cutArmPackingResidualProbability A)
    (cutArmIndependentPackings_nonempty (B := B) (seed := seed)
      (R := R) (r := r) (m := m))
  refine ⟨A, (mem_cutArmIndependentPackings (B := B) (seed := seed)
    (R := R) (r := r) (m := m)).1 hA, ?_⟩
  intro C hC
  exact hmin C ((mem_cutArmIndependentPackings (B := B) (seed := seed)
    (R := R) (r := r) (m := m)).2 hC)

/-- A chosen residual minimizer at each level. -/
noncomputable def cutArmResidualOptimalPacking
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    Finset (CutArmCandidate n B seed R r m) :=
  Classical.choose (exists_cutArm_residualOptimalPacking
    (B := B) (seed := seed) (R := R) (r := r) m)

lemma cutArmResidualOptimalPacking_keyIndependent
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    FibreKeyIndependent (fun f : CutArmCandidate n B seed R r m => f.1.old)
      (fun f => f.1.new) (cutArmResidualOptimalPacking (B := B) seed R r m) :=
  (Classical.choose_spec (exists_cutArm_residualOptimalPacking
    (B := B) (seed := seed) (R := R) (r := r) m)).1

lemma cutArmResidualOptimalPacking_residual_le
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ)
    {C : Finset (CutArmCandidate n B seed R r m)}
    (hC : FibreKeyIndependent (fun f : CutArmCandidate n B seed R r m => f.1.old)
      (fun f => f.1.new) C) :
    cutArmPackingResidualProbability
        (cutArmResidualOptimalPacking (B := B) seed R r m) ≤
      cutArmPackingResidualProbability C :=
  (Classical.choose_spec (exists_cutArm_residualOptimalPacking
    (B := B) (seed := seed) (R := R) (r := r) m)).2 C hC

/-- Distinct pivotal fibres in any key-independent packing are disjoint. -/
lemma cutArmPacking_disjoint_of_keyIndependent
    {A : Finset (CutArmCandidate n B seed R r m)}
    (hkeys : FibreKeyIndependent
      (fun f : CutArmCandidate n B seed R r m => f.1.old)
      (fun f => f.1.new) A)
    {i j : CutArmCandidate n B seed R r m}
    (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) (ξ) :
    i.1.Mem ξ → j.1.Mem ξ → False := by
  intro hmi hmj
  exact (PivotalFibre.disjoint_of_event_keys
    (fun f : CutArmCandidate n B seed R r m => f.1)
    (AbsoluteCutArmTail seed R r (m + 1))
    (fun f => f.2.2.1) (fun f => f.2.2.2) A hkeys hi hj hij ξ) ⟨hmi, hmj⟩

/-- The exact local half-previous-level bound applies to *every*
key-independent packing, in particular to a residual minimizer. -/
theorem two_mul_cutArmPackingProbability_le_previous_of_keyIndependent
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    {A : Finset (CutArmCandidate n B seed R r m)}
    (hkeys : FibreKeyIndependent
      (fun f : CutArmCandidate n B seed R r m => f.1.old)
      (fun f => f.1.new) A) :
    2 * cutArmPackingProbability B seed R r m A ≤
      cutArmProbability B seed R r m := by
  classical
  let I := {f : CutArmCandidate n B seed R r m // f ∈ A}
  letI : Fintype I := Fintype.ofFinite _
  let g : I → PivotalFibre n B := fun i => i.1.1
  have hdis : ∀ {i j : I}, i ≠ j → ∀ ξ,
      (g i).Mem ξ → (g j).Mem ξ → False := by
    intro i j hij ξ hi hj
    exact cutArmPacking_disjoint_of_keyIndependent hkeys i.2 j.2
      (fun h => hij (Subtype.ext h)) ξ hi hj
  have hstep := integral_cutArm_succ_le_half_previous_add_uncovered
    B seed R r m g hdis
    (fun i => i.1.2.1)
    (fun i => le_trans (Nat.le_succ m) i.1.2.2.2)
    (fun i => i.1.2.2.1) (fun i => i.1.2.2.2)
  have hu : @cutArmUncoveredProbability n _ B _ I g seed R r (m + 1) =
      cutArmPackingResidualProbability A := by
    symm
    exact cutArmPackingResidualProbability_eq_uncovered A
  change cutArmProbability B seed R r (m + 1) ≤
    (1 : ℝ) / 2 * cutArmProbability B seed R r m +
      @cutArmUncoveredProbability n _ B _ I g seed R r (m + 1) at hstep
  rw [hu] at hstep
  have hpartition := cutArmPackingProbability_add_residualProbability
    (B := B) (seed := seed) (R := R) (r := r) (m := m) A
  linarith

/-- Every singleton is an admissible old/new-key packing. -/
lemma fibreKeyIndependent_singleton
    (f : CutArmCandidate n B seed R r m) :
    FibreKeyIndependent (fun f : CutArmCandidate n B seed R r m => f.1.old)
      (fun f => f.1.new) {f} := by
  intro i hi j hj hij
  simp only [Finset.mem_singleton] at hi hj
  subst i
  subst j
  exact (hij rfl).elim

/-- A residual minimizer inherits the canonical candidate-count subtraction,
including the explicit `2*n*n - 1` geometric factor. -/
theorem cutArmResidualOptimalProbability_le_next_sub_candidateCount
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    cutArmPackingResidualProbability
        (cutArmResidualOptimalPacking (B := B) seed R r m) ≤
      cutArmProbability B seed R r (m + 1) -
        (Fintype.card (CutArmCandidate n B seed R r m) : ℝ) /
          (((2 * n * n - 1 : ℕ) : ℝ) *
            (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ)) := by
  exact (cutArmResidualOptimalPacking_residual_le (B := B) seed R r m
    (cutArmResidualPacking_keyIndependent (B := B) seed R r m)).trans
      (cutArmResidualProbability_le_next_sub_candidateCount
        (B := B) seed R r m)

/-- **Maximal-fibre residual penalty.** One candidate can be compared with
its singleton packing, so every actual inserted-profile weight—not merely the
coarse unit lower bound—contributes to the residual subtraction. -/
theorem cutArmCandidateWeight_div_card_add_residualOptimal_le_next
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ)
    (f : CutArmCandidate n B seed R r m) :
    cutArmCandidateWeight B f /
        (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) +
      cutArmPackingResidualProbability
        (cutArmResidualOptimalPacking (B := B) seed R r m) ≤
      cutArmProbability B seed R r (m + 1) := by
  have hs := fibreKeyIndependent_singleton (B := B) (seed := seed)
    (R := R) (r := r) (m := m) f
  have hmin := cutArmResidualOptimalPacking_residual_le (B := B)
    seed R r m hs
  have hpartition := cutArmPackingProbability_add_residualProbability
    (B := B) (seed := seed) (R := R) (r := r) (m := m) {f}
  have hprob : cutArmPackingProbability B seed R r m {f} =
      cutArmCandidateWeight B f /
        (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) := by
    rw [cutArmPackingProbability_eq_sum_weight_div_card {f} hs]
    simp
  rw [hprob] at hpartition
  linarith

/-- Normalized next-level residual ratio. The candidate itself forces the
next-level probability to be positive, so both displayed divisions are valid
without a separate nonzero-probability hypothesis. -/
theorem cutArmResidualOptimalProbability_div_next_le_one_sub_candidateWeight
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ)
    (f : CutArmCandidate n B seed R r m) :
    cutArmPackingResidualProbability
        (cutArmResidualOptimalPacking (B := B) seed R r m) /
        cutArmProbability B seed R r (m + 1) ≤
      1 - (cutArmCandidateWeight B f /
        (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ)) /
        cutArmProbability B seed R r (m + 1) := by
  have hbudget := cutArmCandidateWeight_div_card_add_residualOptimal_le_next
    (B := B) seed R r m f
  have hw : (0 : ℝ) < cutArmCandidateWeight B f /
      (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) := by
    apply div_pos
    · exact (show (0 : ℝ) < 1 by norm_num).trans_le
        (one_le_cutArmCandidateWeight (B := B) f)
    · exact_mod_cast (Fintype.card_pos : 0 < Fintype.card
        (PositiveBoundaryZeroWindingEnvironment n B))
  have hu : 0 ≤ cutArmPackingResidualProbability
      (cutArmResidualOptimalPacking (B := B) seed R r m) :=
    cutArmPackingResidualProbability_nonneg _
  have hp : 0 < cutArmProbability B seed R r (m + 1) := by
    nlinarith
  apply (div_le_iff₀ hp).2
  have hid : (1 - (cutArmCandidateWeight B f /
        (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ)) /
        cutArmProbability B seed R r (m + 1)) *
        cutArmProbability B seed R r (m + 1) =
        cutArmProbability B seed R r (m + 1) - cutArmCandidateWeight B f /
          (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) := by
    field_simp [hp.ne']
  rw [hid]
  linarith

/-- Any candidate gives strict residual reduction for the optimized packing;
its genuinely positive signed-fibre weight is retained in the proof. -/
theorem cutArmResidualOptimalProbability_lt_next
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ)
    (f : CutArmCandidate n B seed R r m) :
    cutArmPackingResidualProbability
        (cutArmResidualOptimalPacking (B := B) seed R r m) <
      cutArmProbability B seed R r (m + 1) := by
  have hbudget := cutArmCandidateWeight_div_card_add_residualOptimal_le_next
    (B := B) seed R r m f
  have hw : (0 : ℝ) < cutArmCandidateWeight B f /
      (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) := by
    apply div_pos
    · exact (show (0 : ℝ) < 1 by norm_num).trans_le
        (one_le_cutArmCandidateWeight (B := B) f)
    · exact_mod_cast (Fintype.card_pos : 0 < Fintype.card
        (PositiveBoundaryZeroWindingEnvironment n B))
  linarith

/-- The optimized packings form a shifted adaptive budget with exactly the
same level and fibre conventions as the canonical budget. -/
noncomputable def cutArmOptimalAdaptiveBudget
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) :
    AdaptiveCutArmBudget n B seed R r where
  Index k := {f : CutArmCandidate n B seed R r (k + 1) //
    f ∈ cutArmResidualOptimalPacking (B := B) seed R r (k + 1)}
  fintype _ := inferInstance
  fibre _ i := i.1.1
  disjoint k {i j} hij ξ hi hj := by
    exact cutArmPacking_disjoint_of_keyIndependent
      (cutArmResidualOptimalPacking_keyIndependent (B := B) seed R r (k + 1))
      i.2 j.2 (fun h => hij (Subtype.ext h)) ξ hi hj
  previousOld _ i := i.1.2.1
  previousNew _ i := le_trans (Nat.le_succ _) i.1.2.2.2
  oldNotNext _ i := i.1.2.2.1
  nextNew _ i := i.1.2.2.2

lemma cutArmOptimalAdaptiveBudget_uncoveredProbability
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (k : ℕ) :
    (cutArmOptimalAdaptiveBudget (B := B) seed R r).uncoveredProbability k =
      cutArmPackingResidualProbability
        (cutArmResidualOptimalPacking (B := B) seed R r (k + 1)) := by
  symm
  simpa only [AdaptiveCutArmBudget.uncoveredProbability,
    cutArmOptimalAdaptiveBudget] using
    (cutArmPackingResidualProbability_eq_uncovered
      (B := B) (seed := seed) (R := R) (r := r)
      (m := k + 1) (cutArmResidualOptimalPacking (B := B) seed R r (k + 1)))

/-- One-step recurrence driven by the residual-optimal packing. -/
theorem cutArmProbability_add_two_le_half_previous_add_residualOptimal
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    cutArmProbability B seed R r (m + 2) ≤
      (1 : ℝ) / 2 * cutArmProbability B seed R r (m + 1) +
        cutArmPackingResidualProbability
          (cutArmResidualOptimalPacking (B := B) seed R r (m + 1)) := by
  have h := (cutArmOptimalAdaptiveBudget (B := B) seed R r).levelProbability_succ_le m
  simpa only [AdaptiveCutArmBudget.levelProbability, Nat.add_assoc, Nat.reduceAdd,
    cutArmOptimalAdaptiveBudget_uncoveredProbability] using h

/-- Scaled iterated recurrence for the residual-optimal adaptive budget. No
uncovered term is discarded and no uniform ratio is assumed. -/
theorem two_pow_mul_cutArmProbability_succ_le_initial_add_residualOptimals
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (k : ℕ) :
    (2 : ℝ) ^ k * cutArmProbability B seed R r (k + 1) ≤
      cutArmProbability B seed R r 1 +
        ∑ j ∈ Finset.range k, (2 : ℝ) ^ (j + 1) *
          cutArmPackingResidualProbability
            (cutArmResidualOptimalPacking (B := B) seed R r (j + 1)) := by
  have h := (cutArmOptimalAdaptiveBudget (B := B) seed R r).two_pow_mul_levelProbability_le k
  simpa only [AdaptiveCutArmBudget.levelProbability, Nat.zero_add,
    cutArmOptimalAdaptiveBudget_uncoveredProbability] using h

end
end SquareIce.TorusLimit
