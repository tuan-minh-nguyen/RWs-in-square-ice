import SquareIce.TorusLimit.WiredPivotalOptimalResidual

/-!
# Initial residual floor and all-packing optimal subtraction

The flat odd profile is not merely an obstruction to the older full-cover
interface.  At the transition from level zero to level one it belongs to the
residual of **every** finite cut-arm packing on an empty-boundary positive even
torus.  This remains true for the residual-minimizing packing.  At least one
actual environment therefore survives selection, giving

  `residual(A) >= 1 / card Ω`

and, since the next-level event is a probability,

  `residual(A) / p₁ >= 1 / card Ω`.

Thus no initial residual-ratio upper bound below this explicit finite-sector
quantity can hold.  This is a scale-dependent coverage obstruction, not an arm
lower bound uniform in the torus size and not a universal ratio below `1/2`.

In the opposite direction, comparison with an arbitrary old/new-key-independent
packing, rather than just a singleton, gives the exact all-packing weighted
subtraction

  `(Σ f in A, weight f) / card Ω + residualOpt <= p_(m+1)`.

A nonempty such packing also gives the corresponding residual-ratio bound.
The theorem does not manufacture a nonempty or multi-candidate packing; those
remain geometric inputs.  No full coverage, scale-uniform fraction, arm decay,
`thm:main`, or `qip` is asserted.

The finite single-term and sum-comparison mechanisms were reviewed against the
complete `Finset.single_le_prod'`, `Finset.prod_le_prod'`, and
`Finset.exists_min_image` bodies in Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474` (Apache-2.0, Lean 4.33.1).
The remote immutable sources were byte-compared with the pinned local sources;
no foreign module or compiled artifact is imported.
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

local instance emptyBoundaryResidualFloorNonempty (m : ℕ) [NeZero (2 * m)] :
    Nonempty (PositiveBoundaryZeroWindingEnvironment (2 * m)
      (∅ : Set (Vertex (2 * m)))) := nonempty_flatOddEnvironmentSector m

/-- Compare the residual optimum with every admissible packing.  The entire
actual inserted-profile weight of the packing contributes, with no conflict-
degree or cardinality lower bound substituted for it. -/
theorem cutArmPackingWeight_div_card_add_residualOptimal_le_next
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ)
    (A : Finset (CutArmCandidate n B seed R r m))
    (hkeys : FibreKeyIndependent
      (fun f : CutArmCandidate n B seed R r m => f.1.old)
      (fun f => f.1.new) A) :
    (∑ f ∈ A, cutArmCandidateWeight B f) /
        (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) +
      cutArmPackingResidualProbability
        (cutArmResidualOptimalPacking (B := B) seed R r m) ≤
      cutArmProbability B seed R r (m + 1) := by
  have hmin := cutArmResidualOptimalPacking_residual_le (B := B)
    seed R r m hkeys
  have hpartition := cutArmPackingProbability_add_residualProbability
    (B := B) (seed := seed) (R := R) (r := r) (m := m) A
  rw [cutArmPackingProbability_eq_sum_weight_div_card A hkeys] at hpartition
  linarith

/-- A member of a key-independent packing makes its full selected weight and
next-level probability positive. -/
lemma cutArmPackingWeight_div_card_pos_of_mem
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (A : Finset (CutArmCandidate n B seed R r m))
    {f : CutArmCandidate n B seed R r m} (hf : f ∈ A) :
    0 < (∑ g ∈ A, cutArmCandidateWeight B g) /
      (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) := by
  have hone : (1 : ℝ) ≤ ∑ g ∈ A, cutArmCandidateWeight B g :=
    (one_le_cutArmCandidateWeight (B := B) f).trans
      (Finset.single_le_sum
        (fun g _hg => (show (0 : ℝ) ≤ 1 by norm_num).trans
          (one_le_cutArmCandidateWeight (B := B) g)) hf)
  have hW : (0 : ℝ) <
      (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card
      (PositiveBoundaryZeroWindingEnvironment n B))
  exact div_pos (zero_lt_one.trans_le hone) hW

/-- The normalized all-packing residual bound.  The explicitly named member
is only the positivity witness; all weights in `A` remain in the subtraction. -/
theorem cutArmResidualOptimalProbability_div_next_le_one_sub_packingWeight
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ)
    (A : Finset (CutArmCandidate n B seed R r m))
    (hkeys : FibreKeyIndependent
      (fun f : CutArmCandidate n B seed R r m => f.1.old)
      (fun f => f.1.new) A)
    {f : CutArmCandidate n B seed R r m} (hf : f ∈ A) :
    cutArmPackingResidualProbability
        (cutArmResidualOptimalPacking (B := B) seed R r m) /
        cutArmProbability B seed R r (m + 1) ≤
      1 - ((∑ g ∈ A, cutArmCandidateWeight B g) /
        (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ)) /
        cutArmProbability B seed R r (m + 1) := by
  let W : ℝ := ∑ g ∈ A, cutArmCandidateWeight B g
  let C : ℝ := Fintype.card (PositiveBoundaryZeroWindingEnvironment n B)
  let u : ℝ := cutArmPackingResidualProbability
    (cutArmResidualOptimalPacking (B := B) seed R r m)
  let p : ℝ := cutArmProbability B seed R r (m + 1)
  have hbudget : W / C + u ≤ p :=
    cutArmPackingWeight_div_card_add_residualOptimal_le_next
      (B := B) seed R r m A hkeys
  have hW : 0 < W / C := cutArmPackingWeight_div_card_pos_of_mem A hf
  have hp : 0 < p := by
    have hu : 0 ≤ u := cutArmPackingResidualProbability_nonneg _
    linarith
  change u / p ≤ 1 - (W / C) / p
  apply (div_le_iff₀ hp).2
  have hid : (1 - (W / C) / p) * p = p - W / C := by
    field_simp [hp.ne']
  rw [hid]
  linarith

/-- The literal flat odd profile lies in every initial packing residual.
Only the candidate's proved old-not-next field is needed; no key independence
or choice of packing is used. -/
theorem flatOdd_cutArmPackingResidualEvent_zero
    {m : ℕ} [NeZero (2 * m)] (seed : Lattice) (R r : ℝ)
    (A : Finset (CutArmCandidate (2 * m)
      (∅ : Set (Vertex (2 * m))) seed R r 0)) :
    cutArmPackingResidualEvent A (flatOddProfile m) := by
  rw [cutArmPackingResidualEvent_iff_pivotalUncovered]
  apply flatOdd_pivotalUncovered_one
  intro i
  exact i.1.2.2.1

/-- The chosen actual flat-odd environment witnesses every initial packing
residual, before normalization. -/
lemma flatOddEnvironment_mem_cutArmPackingResidualEvent_zero
    {m : ℕ} [NeZero (2 * m)] (seed : Lattice) (R r : ℝ)
    (A : Finset (CutArmCandidate (2 * m)
      (∅ : Set (Vertex (2 * m))) seed R r 0)) :
    cutArmPackingResidualEvent A
      (positiveBoundaryAbsoluteHeight (flatOddEnvironment m)) := by
  rw [flatOddEnvironment_absoluteHeight]
  exact flatOdd_cutArmPackingResidualEvent_zero seed R r A

/-- Every initial residual has at least the mass of one actual environment in
the empty-boundary positive wired zero-winding sector. -/
theorem one_div_card_le_cutArmPackingResidualProbability_zero
    {m : ℕ} [NeZero (2 * m)] (seed : Lattice) (R r : ℝ)
    (A : Finset (CutArmCandidate (2 * m)
      (∅ : Set (Vertex (2 * m))) seed R r 0)) :
    (1 : ℝ) / Fintype.card (PositiveBoundaryZeroWindingEnvironment
      (2 * m) (∅ : Set (Vertex (2 * m)))) ≤
    cutArmPackingResidualProbability A := by
  let P : PositiveBoundaryZeroWindingEnvironment (2 * m)
      (∅ : Set (Vertex (2 * m))) → Prop := fun ω =>
    cutArmPackingResidualEvent A (positiveBoundaryAbsoluteHeight ω)
  have hflat : P (flatOddEnvironment m) :=
    flatOddEnvironment_mem_cutArmPackingResidualEvent_zero seed R r A
  have hle : (1 : ℝ) ≤ finiteEventCount P := by
    unfold finiteEventCount
    have h := Finset.single_le_sum
      (f := fun ω : PositiveBoundaryZeroWindingEnvironment (2 * m)
        (∅ : Set (Vertex (2 * m))) => if P ω then (1 : ℝ) else 0)
      (fun ω _hω => by split_ifs <;> norm_num)
      (Finset.mem_univ (flatOddEnvironment m))
    simpa [hflat] using h
  rw [cutArmPackingResidualProbability,
    integral_wired_indicator_eq_count_div_card]
  exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

/-- The residual optimum cannot remove the explicit flat-odd mass. -/
theorem one_div_card_le_cutArmResidualOptimalProbability_zero
    {m : ℕ} [NeZero (2 * m)] (seed : Lattice) (R r : ℝ) :
    (1 : ℝ) / Fintype.card (PositiveBoundaryZeroWindingEnvironment
      (2 * m) (∅ : Set (Vertex (2 * m)))) ≤
    cutArmPackingResidualProbability
      (cutArmResidualOptimalPacking
        (B := (∅ : Set (Vertex (2 * m)))) seed R r 0) :=
  one_div_card_le_cutArmPackingResidualProbability_zero seed R r _

/-- Every finite-sector cut-arm probability is at most one. -/
lemma cutArmProbability_le_one
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    cutArmProbability B seed R r m ≤ 1 := by
  have hW : (0 : ℝ) <
      (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card
      (PositiveBoundaryZeroWindingEnvironment n B))
  rw [cutArmProbability, integral_wired_indicator_eq_count_div_card]
  apply (div_le_one hW).2
  unfold finiteEventCount
  calc
    (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if AbsoluteCutArmTail seed R r m (positiveBoundaryAbsoluteHeight ω)
          then (1 : ℝ) else 0) ≤
        ∑ _ω : PositiveBoundaryZeroWindingEnvironment n B, (1 : ℝ) :=
      Finset.sum_le_sum fun ω _hω => by split_ifs <;> norm_num
    _ = (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) := by
      simp

/-- The initial residual occupies at least one over the environment-sector
cardinality of the next-level probability, for every packing. -/
theorem one_div_card_le_cutArmPackingResidualProbability_zero_div_next
    {m : ℕ} [NeZero (2 * m)] (seed : Lattice) (R r : ℝ)
    (A : Finset (CutArmCandidate (2 * m)
      (∅ : Set (Vertex (2 * m))) seed R r 0)) :
    (1 : ℝ) / Fintype.card (PositiveBoundaryZeroWindingEnvironment
      (2 * m) (∅ : Set (Vertex (2 * m)))) ≤
    cutArmPackingResidualProbability A /
      cutArmProbability (∅ : Set (Vertex (2 * m))) seed R r 1 := by
  let c : ℝ := 1 / Fintype.card (PositiveBoundaryZeroWindingEnvironment
    (2 * m) (∅ : Set (Vertex (2 * m))))
  let u : ℝ := cutArmPackingResidualProbability A
  let p : ℝ := cutArmProbability (∅ : Set (Vertex (2 * m))) seed R r 1
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hfloor : c ≤ u := one_div_card_le_cutArmPackingResidualProbability_zero
    seed R r A
  have hpartition := cutArmPackingProbability_add_residualProbability
    (B := (∅ : Set (Vertex (2 * m)))) (seed := seed) (R := R) (r := r) (m := 0) A
  have hselected := cutArmPackingProbability_nonneg A
  have hup : u ≤ p := by
    dsimp [u, p]
    norm_num only [Nat.zero_add] at hpartition ⊢
    linarith
  have hp : 0 < p := hc.trans_le (hfloor.trans hup)
  have hpone : p ≤ 1 := cutArmProbability_le_one seed R r 1
  change c ≤ u / p
  apply (le_div_iff₀ hp).2
  calc
    c * p ≤ c * 1 := mul_le_mul_of_nonneg_left hpone hc.le
    _ = c := mul_one c
    _ ≤ u := hfloor

/-- Specialization to the residual-minimizing initial packing. -/
theorem one_div_card_le_cutArmResidualOptimalProbability_zero_div_next
    {m : ℕ} [NeZero (2 * m)] (seed : Lattice) (R r : ℝ) :
    (1 : ℝ) / Fintype.card (PositiveBoundaryZeroWindingEnvironment
      (2 * m) (∅ : Set (Vertex (2 * m)))) ≤
    cutArmPackingResidualProbability
        (cutArmResidualOptimalPacking
          (B := (∅ : Set (Vertex (2 * m)))) seed R r 0) /
      cutArmProbability (∅ : Set (Vertex (2 * m))) seed R r 1 :=
  one_div_card_le_cutArmPackingResidualProbability_zero_div_next seed R r _

/-- Exact obstruction to an overly small initial upper residual fraction.
Any valid bound for the residual optimum must retain the explicit flat-odd
sector mass; no quantifier over scales is hidden in this statement. -/
theorem one_div_card_le_rho_of_cutArmResidualOptimalRatio_le_zero
    {m : ℕ} [NeZero (2 * m)] (seed : Lattice) (R r : ℝ) (rho : ℝ)
    (hupper : cutArmPackingResidualProbability
        (cutArmResidualOptimalPacking
          (B := (∅ : Set (Vertex (2 * m)))) seed R r 0) /
        cutArmProbability (∅ : Set (Vertex (2 * m))) seed R r 1 ≤ rho) :
    (1 : ℝ) / Fintype.card (PositiveBoundaryZeroWindingEnvironment
      (2 * m) (∅ : Set (Vertex (2 * m)))) ≤ rho :=
  (one_div_card_le_cutArmResidualOptimalProbability_zero_div_next
    seed R r).trans hupper

end
end SquareIce.TorusLimit
