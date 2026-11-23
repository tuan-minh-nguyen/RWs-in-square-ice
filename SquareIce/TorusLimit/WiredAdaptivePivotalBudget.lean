import SquareIce.TorusLimit.WiredAdaptivePivotalObstruction

/-!
# Shifted adaptive pivotal budgets for the literal cut-arm counter

The original `AdaptiveCutArmCover` asks for full coverage already at the
transition from level zero to level one.  The flat odd profile proves that
this transition cannot be covered by neighbour-one insertions.  This module
changes the iteration interface, not the cut-arm event: levels are `m + 1`,
and every uncovered next-level event remains as an explicit probability.

A budget is only a sequence of pairwise disjoint actual pivotal fibre
families satisfying the one-step level hypotheses.  There is no coverage
field.  In particular the empty budget exists.  The scaled induction is

  `2^m p_(m+1) ≤ p_1 + Σ_(j<m) 2^(j+1) u_(j+1)`,

where `p_(m+1)` is the literal arm probability at level `m + 1` and
`u_(j+1)` is the exact uncovered probability for the supplied fibres.  If
`u_(m+1) ≤ rho * p_(m+1)` at every stage, then the one-step factor is at
most `1/2 + rho`.  This condition is an explicit additional geometric input,
not something proved by the empty budget or by the flat-profile calculation.

For the initial level, the flat odd profile gives the concrete normalized
lower bound `1 / card` on the empty-boundary wired sector.  Its counter is
exactly one, so it is not a target at any later budget stage.  No full cover,
DKKLM tail, radius asymptotic, `thm:main`, or `qip` is asserted.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

local instance adaptiveBudgetPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1000000

/-- The normalized probability of the literal absolute-profile cut-arm event
in the actual positively wired zero-winding torus sector. -/
def cutArmProbability {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) : ℝ :=
  ∫ ω, (if AbsoluteCutArmTail seed R r m (positiveBoundaryAbsoluteHeight ω)
    then (1 : ℝ) else 0) ∂positiveBoundaryZeroWindingMeasure n B

/-- The normalized probability that a literal level-`m` event is not in any
member of the supplied exact pivotal-fibre family. -/
def cutArmUncoveredProbability {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    {ι : Type*} (f : ι → PivotalFibre n B)
    (seed : Lattice) (R r : ℝ) (m : ℕ) : ℝ :=
  ∫ ω, (if PivotalUncovered f (AbsoluteCutArmTail seed R r m)
    (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
    ∂positiveBoundaryZeroWindingMeasure n B

/-- Candidate actual pivotal fibres for the altered iteration whose first
previous level is one.  There is deliberately no full-coverage field. -/
structure AdaptiveCutArmBudget (n : ℕ) [NeZero n] (B : Set (Vertex n))
    (seed : Lattice) (R r : ℝ) where
  Index : ℕ → Type
  fintype : ∀ m, Fintype (Index m)
  fibre : ∀ m, Index m → PivotalFibre n B
  disjoint : ∀ m {i j : Index m}, i ≠ j → ∀ ξ,
    (fibre m i).Mem ξ → (fibre m j).Mem ξ → False
  previousOld : ∀ m i, AbsoluteCutArmTail seed R r (m + 1) (fibre m i).old
  previousNew : ∀ m i, AbsoluteCutArmTail seed R r (m + 1) (fibre m i).new
  oldNotNext : ∀ m i, ¬ AbsoluteCutArmTail seed R r (m + 2) (fibre m i).old
  nextNew : ∀ m i, AbsoluteCutArmTail seed R r (m + 2) (fibre m i).new

/-- The empty candidate family is a genuine budget.  Thus the altered
interface is not vacuous, although it proves no decay without a further
bound on its uncovered probabilities. -/
def emptyAdaptiveCutArmBudget (n : ℕ) [NeZero n] (B : Set (Vertex n))
    (seed : Lattice) (R r : ℝ) : AdaptiveCutArmBudget n B seed R r where
  Index _ := Empty
  fintype _ := inferInstance
  fibre _ i := i.elim
  disjoint _ {i} := i.elim
  previousOld _ i := i.elim
  previousNew _ i := i.elim
  oldNotNext _ i := i.elim
  nextNew _ i := i.elim

/-- In particular the shifted interface is nonempty for every boundary and
all real scales. -/
theorem nonempty_adaptiveCutArmBudget (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) (seed : Lattice) (R r : ℝ) :
    Nonempty (AdaptiveCutArmBudget n B seed R r) :=
  ⟨emptyAdaptiveCutArmBudget n B seed R r⟩

namespace AdaptiveCutArmBudget

variable {n : ℕ} [NeZero n] {B : Set (Vertex n)} {seed : Lattice} {R r : ℝ}

/-- Probability at the altered level `m + 1`. -/
def levelProbability (_C : AdaptiveCutArmBudget n B seed R r)
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] (m : ℕ) : ℝ :=
  cutArmProbability B seed R r (m + 1)

/-- Exact uncovered probability at the transition from `m + 1` to `m + 2`. -/
def uncoveredProbability (C : AdaptiveCutArmBudget n B seed R r)
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] (m : ℕ) : ℝ :=
  @cutArmUncoveredProbability n _ B _ (C.Index m) (C.fibre m) seed R r (m + 2)

attribute [local instance] AdaptiveCutArmBudget.fintype

/-- One actual wired step, with no uncovered term discarded. -/
theorem levelProbability_succ_le (C : AdaptiveCutArmBudget n B seed R r)
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] (m : ℕ) :
    C.levelProbability (m + 1) ≤
      (1 : ℝ) / 2 * C.levelProbability m + C.uncoveredProbability m := by
  simpa only [levelProbability, uncoveredProbability, cutArmProbability,
    cutArmUncoveredProbability, Nat.add_assoc, Nat.reduceAdd] using
    (integral_cutArm_succ_le_half_previous_add_uncovered B seed R r (m + 1)
      (C.fibre m) (C.disjoint m) (C.previousOld m) (C.previousNew m)
      (C.oldNotNext m) (C.nextNew m))

/-- **Scaled iterated uncovered-budget inequality.**  The coefficient of the
uncovered term at stage `j` is `2^(j+1)`; nothing is hidden by summing or by
assuming coverage. -/
theorem two_pow_mul_levelProbability_le
    (C : AdaptiveCutArmBudget n B seed R r)
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] (m : ℕ) :
    (2 : ℝ) ^ m * C.levelProbability m ≤ C.levelProbability 0 +
      ∑ j ∈ Finset.range m, (2 : ℝ) ^ (j + 1) * C.uncoveredProbability j := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hstep := C.levelProbability_succ_le m
      have hmul := mul_le_mul_of_nonneg_left hstep
        (show 0 ≤ (2 : ℝ) ^ (m + 1) by positivity)
      calc
        (2 : ℝ) ^ (m + 1) * C.levelProbability (m + 1) ≤
            (2 : ℝ) ^ (m + 1) *
              ((1 : ℝ) / 2 * C.levelProbability m + C.uncoveredProbability m) := hmul
        _ = (2 : ℝ) ^ m * C.levelProbability m +
            (2 : ℝ) ^ (m + 1) * C.uncoveredProbability m := by ring
        _ ≤ (C.levelProbability 0 +
            ∑ j ∈ Finset.range m, (2 : ℝ) ^ (j + 1) * C.uncoveredProbability j) +
            (2 : ℝ) ^ (m + 1) * C.uncoveredProbability m :=
          add_le_add ih (le_refl _)
        _ = C.levelProbability 0 +
            ∑ j ∈ Finset.range (m + 1),
              (2 : ℝ) ^ (j + 1) * C.uncoveredProbability j := by
          rw [Finset.sum_range_succ]
          ring

/-- The explicit local condition which turns the budget recurrence into a
single geometric factor.  For `rho < 1/2`, this factor is strictly less than
one. -/
theorem levelProbability_le_pow_mul_initial
    (C : AdaptiveCutArmBudget n B seed R r)
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (rho : ℝ) (_hrho : 0 ≤ rho)
    (hbudget : ∀ m, C.uncoveredProbability m ≤ rho * C.levelProbability m)
    (m : ℕ) :
    C.levelProbability m ≤
      ((1 : ℝ) / 2 + rho) ^ m * C.levelProbability 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hstep := (C.levelProbability_succ_le m).trans
        (add_le_add (le_refl ((1 : ℝ) / 2 * C.levelProbability m)) (hbudget m))
      have hcombined : C.levelProbability (m + 1) ≤
          ((1 : ℝ) / 2 + rho) * C.levelProbability m := by
        nlinarith
      have hfactor : (0 : ℝ) ≤ 1 / 2 + rho := by positivity
      calc
        C.levelProbability (m + 1) ≤
            ((1 : ℝ) / 2 + rho) * C.levelProbability m := hcombined
        _ ≤ ((1 : ℝ) / 2 + rho) *
            (((1 : ℝ) / 2 + rho) ^ m * C.levelProbability 0) := by
          exact mul_le_mul_of_nonneg_left ih hfactor
        _ = ((1 : ℝ) / 2 + rho) ^ (m + 1) * C.levelProbability 0 := by ring

end AdaptiveCutArmBudget

/-- The flat odd profile is below every target reached by the shifted
transition from level one to level two. -/
lemma not_flatOdd_absoluteCutArmTail_two {m : ℕ} [NeZero (2 * m)]
    (seed : Lattice) (R r : ℝ) :
    ¬ AbsoluteCutArmTail seed R r 2 (flatOddProfile m) := by
  change ¬ 2 ≤ scaledCutArmCounter (flatOddProfile m).1.1.1 seed R r
  rw [flatOdd_scaledCutArmCounter]
  norm_num

/-- **Positive initial arm mass with an explicit normalized lower bound.**
The sum of all environments in the flat odd absolute-profile fibre witnesses
at least one unit of the finite uniform count. -/
theorem one_div_card_le_cutArmProbability_one {m : ℕ} [NeZero (2 * m)]
    [Nonempty (PositiveBoundaryZeroWindingEnvironment (2 * m)
      (∅ : Set (Vertex (2 * m))))]
    (seed : Lattice) (R r : ℝ) :
    (1 : ℝ) / Fintype.card (PositiveBoundaryZeroWindingEnvironment
      (2 * m) (∅ : Set (Vertex (2 * m)))) ≤
    cutArmProbability (∅ : Set (Vertex (2 * m))) seed R r 1 := by
  let P : PositiveBoundaryZeroWindingEnvironment (2 * m)
      (∅ : Set (Vertex (2 * m))) → Prop := fun ω =>
    AbsoluteCutArmTail seed R r 1 (positiveBoundaryAbsoluteHeight ω)
  have hflat : P (flatOddEnvironment m) := by
    dsimp [P]
    rw [flatOddEnvironment_absoluteHeight]
    exact flatOdd_absoluteCutArmTail_one seed R r
  have hc : (1 : ℝ) ≤ finiteEventCount P := by
    unfold finiteEventCount
    have hle := Finset.single_le_sum
      (f := fun ω : PositiveBoundaryZeroWindingEnvironment (2 * m)
        (∅ : Set (Vertex (2 * m))) => if P ω then (1 : ℝ) else 0)
      (fun ω _ => by split_ifs <;> norm_num)
      (Finset.mem_univ (flatOddEnvironment m))
    simpa [hflat] using hle
  rw [cutArmProbability, integral_wired_indicator_eq_count_div_card]
  apply div_le_div_of_nonneg_right hc
  positivity

/-- In particular, the altered iteration starts from strictly positive
literal first-defect probability in the actual wired torus sector. -/
theorem cutArmProbability_one_pos {m : ℕ} [NeZero (2 * m)]
    [Nonempty (PositiveBoundaryZeroWindingEnvironment (2 * m)
      (∅ : Set (Vertex (2 * m))))]
    (seed : Lattice) (R r : ℝ) :
    0 < cutArmProbability (∅ : Set (Vertex (2 * m))) seed R r 1 := by
  have h := one_div_card_le_cutArmProbability_one (m := m) seed R r
  have hpos : 0 < (1 : ℝ) / Fintype.card
      (PositiveBoundaryZeroWindingEnvironment (2 * m)
        (∅ : Set (Vertex (2 * m)))) := by
    apply div_pos zero_lt_one
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card
      (PositiveBoundaryZeroWindingEnvironment (2 * m)
        (∅ : Set (Vertex (2 * m)))))
  exact hpos.trans_le h

end
end SquareIce.TorusLimit
