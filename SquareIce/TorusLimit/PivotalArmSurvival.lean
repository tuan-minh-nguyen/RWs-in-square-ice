import SquareIce.TorusLimit.WiredPivotalCutArm

/-!
# Conditional survival on an actual pivotal square-ice fibre

The root proves upper bounds for the inserted branch of an exact two-profile
insertion class. This file proves the complementary conditional laws. On
such a class the no-cut-arm ratio is exactly DCHLRR's old zero-height mass,
and is at least `1/2`. The literal large-component radius event has the same
conditional survival lower bound.

The final weighted set forms are suitable for summation over disjoint pivotal
classes. No covering of every large-component configuration, iterated arm
estimate, or scale-uniform probability bound is asserted.

The finite complement/set-form argument is an independent implementation of
the standard mechanism also used by `IsSRW.prob_G` and
`concBernoulli_hyp_iff_condExp` in scottnarmstrong/elboim-sly at commit
3191c5f9c55c0662ee0bc92b8c79ff27f22f7d46 (Apache-2.0). No declaration from
that repository is imported.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

attribute [local instance] wiredPivotalCutArmPropDecidable

set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

/-- The complementary conditional ratio on an exact outside-one-site class.
Specializing the conditioning predicate here keeps its finite-dimensional
decidability instance identical to the root's insertion theorems. -/
lemma outsideOneSite_compl_eventRatio {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (v : Vertex n) (ξ : NonnegativeTorusHeight n)
    (P : PositiveBoundaryZeroWindingEnvironment n B → Prop)
    (hden : (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
      if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) ≠ 0) :
    (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) ∧
            ¬ P ω then (1 : ℝ) else 0) /
        (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
          if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) =
      1 - (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) ∧
            P ω then (1 : ℝ) else 0) /
        (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
          if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) := by
  have hpartition :
      (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
          if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) ∧
              P ω then (1 : ℝ) else 0) +
        (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
          if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) ∧
              ¬ P ω then (1 : ℝ) else 0) =
        ∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
          if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _hω
    by_cases hout : OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) <;>
      by_cases hP : P ω <;> simp [hP]
  have hcompl :
      (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
          if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) ∧
              ¬ P ω then (1 : ℝ) else 0) =
        (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
          if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) -
        ∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
          if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) ∧
              P ω then (1 : ℝ) else 0 := by
    linarith
  rw [hcompl, sub_div, div_self hden]

/-- A positive exact formula for an event ratio makes its conditioning mass
positive. The numerator and denominator parameters avoid baking a different
propositional decidability instance into this elementary algebraic lemma. -/
lemma eventRatio_conditioning_pos {N D q : ℝ} (hq : 0 < q)
    (hratio : N / D = q) (hDnonneg : 0 ≤ D) : 0 < D := by
  have hnum : 0 < N / D := by rw [hratio]; exact hq
  have hden : D ≠ 0 := by
    intro hzero
    simp [hzero] at hnum
  exact lt_of_le_of_ne hDnonneg (Ne.symm hden)

/-- The set form of a conditional survival lower bound. -/
lemma conditioning_le_two_mul_of_half_le_div {N D : ℝ}
    (hden : 0 < D) (hsurvive : (1 : ℝ) / 2 ≤ N / D) : D ≤ 2 * N := by
  have h := (le_div_iff₀ hden).mp hsurvive
  linarith

/-- **Exact conditional cut-arm survival law.** On the original positively
wired zero-winding environments, the no-defect fraction of the exact
outside-one-site pivotal class is the old zero-height mass. -/
theorem actual_pivotalNoCutArm_eventRatio {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v)
    (hnbr : ∀ u : Vertex n, (torusGraph n).Adj u v → torusHeightAt ξ.1 u = 1)
    (hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v)
    (hBξ : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B)
    (seed : Lattice) (R r : ℝ)
    (hold : ¬ AbsoluteCutArmTail seed R r 1 ξ)
    (hnew : AbsoluteCutArmTail seed R r 1 η) :
    (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) ∧
            ¬ AbsoluteCutArmTail seed R r 1 (positiveBoundaryAbsoluteHeight ω)
          then (1 : ℝ) else 0) /
      (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) =
      insertionOldZeroMass hins B hBξ hvB := by
  let hBη := positiveBoundaryCondition_insertion_of_not_mem hins B hBξ hvB
  have hratio := actual_insertion_new_eventRatio B hins hnbr hu0 hBξ hBη
    (AbsoluteCutArmTail seed R r 1) hold hnew
  have hweight : 0 < positiveBoundaryWeight (⟨η, hBη⟩ : PositiveBoundaryProfile n B) /
      (positiveBoundaryWeight (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) +
        positiveBoundaryWeight (⟨η, hBη⟩ : PositiveBoundaryProfile n B)) := by
    exact div_pos (positiveBoundaryWeight_pos _)
      (add_pos (positiveBoundaryWeight_pos _) (positiveBoundaryWeight_pos _))
  have hden := eventRatio_conditioning_pos hweight hratio
    (Finset.sum_nonneg fun ω _hω => by split_ifs <;> norm_num)
  rw [outsideOneSite_compl_eventRatio B v ξ _ (ne_of_gt hden), hratio,
    actual_insertion_new_weightRatio hins B hBξ hvB]
  ring

/-- **Conditional pivotal arm survival.** Revealing the exact exterior of
an eligible pivotal insertion leaves at least half of the original wired
zero-winding mass on the no-first-cut-arm-defect side. -/
theorem actual_pivotalNoCutArm_conditional_ge_half {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v)
    (hnbr : ∀ u : Vertex n, (torusGraph n).Adj u v → torusHeightAt ξ.1 u = 1)
    (hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v)
    (hBξ : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B)
    [Nonempty (AdjacentFreeComponent ξ B v)]
    (seed : Lattice) (R r : ℝ)
    (hold : ¬ AbsoluteCutArmTail seed R r 1 ξ)
    (hnew : AbsoluteCutArmTail seed R r 1 η) :
    (1 : ℝ) / 2 ≤
      (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) ∧
            ¬ AbsoluteCutArmTail seed R r 1 (positiveBoundaryAbsoluteHeight ω)
          then (1 : ℝ) else 0) /
      (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) := by
  rw [actual_pivotalNoCutArm_eventRatio B hins hnbr hu0 hBξ hvB seed R r hold hnew]
  exact one_half_le_insertionOldZeroMass_of_nonempty hins B hBξ hvB

/-- Set form of conditional pivotal arm survival: the whole pivotal class has
at most twice its no-cut-arm mass. -/
theorem actual_pivotalNoCutArm_weighted_set_bound {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v)
    (hnbr : ∀ u : Vertex n, (torusGraph n).Adj u v → torusHeightAt ξ.1 u = 1)
    (hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v)
    (hBξ : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B)
    [Nonempty (AdjacentFreeComponent ξ B v)]
    (seed : Lattice) (R r : ℝ)
    (hold : ¬ AbsoluteCutArmTail seed R r 1 ξ)
    (hnew : AbsoluteCutArmTail seed R r 1 η) :
    (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) ≤
      2 * ∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) ∧
            ¬ AbsoluteCutArmTail seed R r 1 (positiveBoundaryAbsoluteHeight ω)
          then (1 : ℝ) else 0 := by
  let hBη := positiveBoundaryCondition_insertion_of_not_mem hins B hBξ hvB
  have hratio := actual_insertion_new_eventRatio B hins hnbr hu0 hBξ hBη
    (AbsoluteCutArmTail seed R r 1) hold hnew
  have hweight : 0 < positiveBoundaryWeight (⟨η, hBη⟩ : PositiveBoundaryProfile n B) /
      (positiveBoundaryWeight (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) +
        positiveBoundaryWeight (⟨η, hBη⟩ : PositiveBoundaryProfile n B)) :=
    div_pos (positiveBoundaryWeight_pos _)
      (add_pos (positiveBoundaryWeight_pos _) (positiveBoundaryWeight_pos _))
  have hden := eventRatio_conditioning_pos hweight hratio
    (Finset.sum_nonneg fun ω _hω => by split_ifs <;> norm_num)
  exact conditioning_le_two_mul_of_half_le_div hden
    (actual_pivotalNoCutArm_conditional_ge_half B hins hnbr hu0 hBξ hvB
      seed R r hold hnew)

/-- **Conditional survival of the literal radius event.** This uses the
actual `AbsoluteComponentRadiusGt`, not a capped radius or an arm proxy. -/
theorem actual_pivotalNoRadiusTail_conditional_ge_half {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v)
    (hnbr : ∀ u : Vertex n, (torusGraph n).Adj u v → torusHeightAt ξ.1 u = 1)
    (hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v)
    (hBξ : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B)
    [Nonempty (AdjacentFreeComponent ξ B v)]
    (seed : Lattice) {L : ℝ} (hL : 64 ≤ L)
    (hold : ¬ AbsoluteCutArmTail seed (L / 8) 4 1 ξ)
    (hnew : AbsoluteCutArmTail seed (L / 8) 4 1 η) :
    (1 : ℝ) / 2 ≤
      (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) ∧
            ¬ AbsoluteComponentRadiusGt seed L (positiveBoundaryAbsoluteHeight ω)
          then (1 : ℝ) else 0) /
      (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) := by
  let hBη := positiveBoundaryCondition_insertion_of_not_mem hins B hBξ hvB
  have hratio := actual_insertion_new_eventRatio B hins hnbr hu0 hBξ hBη
    (AbsoluteCutArmTail seed (L / 8) 4 1) hold hnew
  have hweight : 0 < positiveBoundaryWeight (⟨η, hBη⟩ : PositiveBoundaryProfile n B) /
      (positiveBoundaryWeight (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) +
        positiveBoundaryWeight (⟨η, hBη⟩ : PositiveBoundaryProfile n B)) :=
    div_pos (positiveBoundaryWeight_pos _)
      (add_pos (positiveBoundaryWeight_pos _) (positiveBoundaryWeight_pos _))
  have hden := eventRatio_conditioning_pos hweight hratio
    (Finset.sum_nonneg fun ω _hω => by split_ifs <;> norm_num)
  rw [outsideOneSite_compl_eventRatio B v ξ _ (ne_of_gt hden)]
  have htail := actual_pivotalCutArm_conditional_radius_le_half
    B hins hnbr hu0 hBξ hvB seed hL hold hnew
  linarith

/-- Set form of conditional literal-radius survival on the original wired
zero-winding environments. -/
theorem actual_pivotalNoRadiusTail_weighted_set_bound {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v)
    (hnbr : ∀ u : Vertex n, (torusGraph n).Adj u v → torusHeightAt ξ.1 u = 1)
    (hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v)
    (hBξ : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B)
    [Nonempty (AdjacentFreeComponent ξ B v)]
    (seed : Lattice) {L : ℝ} (hL : 64 ≤ L)
    (hold : ¬ AbsoluteCutArmTail seed (L / 8) 4 1 ξ)
    (hnew : AbsoluteCutArmTail seed (L / 8) 4 1 η) :
    (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) ≤
      2 * ∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) ∧
            ¬ AbsoluteComponentRadiusGt seed L (positiveBoundaryAbsoluteHeight ω)
          then (1 : ℝ) else 0 := by
  let hBη := positiveBoundaryCondition_insertion_of_not_mem hins B hBξ hvB
  have hratio := actual_insertion_new_eventRatio B hins hnbr hu0 hBξ hBη
    (AbsoluteCutArmTail seed (L / 8) 4 1) hold hnew
  have hweight : 0 < positiveBoundaryWeight (⟨η, hBη⟩ : PositiveBoundaryProfile n B) /
      (positiveBoundaryWeight (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) +
        positiveBoundaryWeight (⟨η, hBη⟩ : PositiveBoundaryProfile n B)) :=
    div_pos (positiveBoundaryWeight_pos _)
      (add_pos (positiveBoundaryWeight_pos _) (positiveBoundaryWeight_pos _))
  have hden := eventRatio_conditioning_pos hweight hratio
    (Finset.sum_nonneg fun ω _hω => by split_ifs <;> norm_num)
  exact conditioning_le_two_mul_of_half_le_div hden
    (actual_pivotalNoRadiusTail_conditional_ge_half B hins hnbr hu0 hBξ hvB
      seed hL hold hnew)

end
end SquareIce.TorusLimit
