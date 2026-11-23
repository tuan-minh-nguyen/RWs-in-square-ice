import SquareIce.TorusLimit.AbsoluteProfileActualConditionalMass
import SquareIce.TorusLimit.WiredRadiusArmMoment

/-!
# A pivotal one-site fibre for wired cut arms and component radii

Condition on the exact exterior of an actual one-site profile insertion
`ξ → η`.  Under the hypotheses of `agree_off_iff_eq_old_or_new`, this class
contains precisely the two absolute profiles `ξ` and `η`.  The original
positively wired zero-winding environments over that class have the exact
DCHLRR signed-fibre weights; they are not replaced by a Bernoulli model.

If the old profile has no first cut-arm defect and the inserted profile has
one, the conditional inserted-branch mass is
`w(η) / (w(ξ) + w(η)) = 1 - insertionOldZeroMass`.  With at least one old free
component adjacent to the insertion, this is at most `1/2`.  At scale `L ≥ 64`
the same fibre's literal component-radius conditional tail is at most `1/2`.

These are conditional two-profile statements.  No exploration covering every
large-radius configuration, global arm exponent, uniform capped-radius moment,
or `thm:main`/`qip` conclusion is asserted.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

local instance wiredPivotalCutArmPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

/-- Equality of two actual absolute torus profiles away from `v`, oriented
against the old profile `ξ`. -/
abbrev OutsideOneSite {n : ℕ} [NeZero n] (v : Vertex n)
    (ξ ζ : NonnegativeTorusHeight n) : Prop :=
  ∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1 u = torusHeightAt ξ.1 u

/-- An insertion class has exactly its old and new profiles. -/
lemma outsideOneSite_insertion_iff {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v)
    (hnbr : ∀ u : Vertex n, (torusGraph n).Adj u v → torusHeightAt ξ.1 u = 1)
    (hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v)
    (ζ : NonnegativeTorusHeight n) :
    OutsideOneSite v ξ ζ ↔ ζ = ξ ∨ ζ = η := by
  exact agree_off_iff_eq_old_or_new hins hnbr hu0 ζ

/-- **Original-environment conditional law of the inserted branch.**  For any
absolute-profile event true only on the inserted side of an exact
outside-`v` class, the ordinary finite sum over actual positively wired
zero-winding environments has ratio `wη / (wξ + wη)`. -/
theorem actual_insertion_new_eventRatio {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v)
    (hnbr : ∀ u : Vertex n, (torusGraph n).Adj u v → torusHeightAt ξ.1 u = 1)
    (hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v)
    (hBξ : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (hBη : ∀ u ∈ B, 0 < torusHeightAt η.1 u)
    (P : NonnegativeTorusHeight n → Prop) (hPξ : ¬ P ξ) (hPη : P η) :
    (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) ∧
            P (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) /
      (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) =
      positiveBoundaryWeight (⟨η, hBη⟩ : PositiveBoundaryProfile n B) /
        (positiveBoundaryWeight (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) +
          positiveBoundaryWeight (⟨η, hBη⟩ : PositiveBoundaryProfile n B)) := by
  classical
  let F : NonnegativeTorusHeight n → ℝ := fun ζ =>
    if OutsideOneSite v ξ ζ ∧ P ζ then 1 else 0
  let G : NonnegativeTorusHeight n → ℝ := fun ζ =>
    if OutsideOneSite v ξ ζ then 1 else 0
  have hden : (∑ ζ : PositiveBoundaryProfile n B,
      positiveBoundaryWeight ζ * G ζ.1) =
      positiveBoundaryWeight (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) +
        positiveBoundaryWeight (⟨η, hBη⟩ : PositiveBoundaryProfile n B) := by
    simp only [G, mul_indicator]
    change (∑ ζ : PositiveBoundaryProfile n B,
      (if (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u)
        then positiveBoundaryWeight ζ else 0)) = _
    have hsumDen := sum_weight_class hins hnbr hu0 B hBξ hBη
    exact hsumDen
  have hdenpos : 0 < positiveBoundaryWeight
      (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) + positiveBoundaryWeight
      (⟨η, hBη⟩ : PositiveBoundaryProfile n B) :=
    add_pos (positiveBoundaryWeight_pos _) (positiveBoundaryWeight_pos _)
  have hnum : (∑ ζ : PositiveBoundaryProfile n B,
      positiveBoundaryWeight ζ * F ζ.1) =
      positiveBoundaryWeight (⟨η, hBη⟩ : PositiveBoundaryProfile n B) := by
    simp only [F, mul_indicator]
    rw [Finset.sum_eq_single (⟨η, hBη⟩ : PositiveBoundaryProfile n B)]
    · rw [if_pos]
      exact ⟨(outsideOneSite_insertion_iff hins hnbr hu0 η).2 (Or.inr rfl),
        hPη⟩
    · intro ζ _hζ hζη
      by_cases hout : ∀ u : Vertex n, u ≠ v →
          torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u
      · rcases (outsideOneSite_insertion_iff hins hnbr hu0 ζ.1).1 hout with h | h
        · simp [h, hPξ]
        · exact False.elim (hζη (Subtype.ext h))
      · exact if_neg (fun hc => hout hc.1)
    · simp
  calc
    _ = (∑ ζ : PositiveBoundaryProfile n B, positiveBoundaryWeight ζ * F ζ.1) /
        (∑ ζ : PositiveBoundaryProfile n B, positiveBoundaryWeight ζ * G ζ.1) :=
      (profileRatio_eq_environmentRatio B F G
        (by rw [hden]; exact ne_of_gt hdenpos)).symm
    _ = _ := by rw [hnum, hden]

/-- The inserted branch is the complement of DCHLRR's old zero-height mass
inside the same exact two-profile fibre. -/
lemma actual_insertion_new_weightRatio {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (hBξ : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B) :
    let hBη := positiveBoundaryCondition_insertion_of_not_mem hins B hBξ hvB
    positiveBoundaryWeight (⟨η, hBη⟩ : PositiveBoundaryProfile n B) /
        (positiveBoundaryWeight (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) +
          positiveBoundaryWeight (⟨η, hBη⟩ : PositiveBoundaryProfile n B)) =
      1 - insertionOldZeroMass hins B hBξ hvB := by
  dsimp only
  unfold insertionOldZeroMass
  dsimp only
  rw [insertionOldProfileAverage_eq_weight_ratio]
  have hden : positiveBoundaryWeight (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) +
      positiveBoundaryWeight
        (⟨η, positiveBoundaryCondition_insertion_of_not_mem hins B hBξ hvB⟩ :
          PositiveBoundaryProfile n B) ≠ 0 :=
    ne_of_gt (add_pos (positiveBoundaryWeight_pos _) (positiveBoundaryWeight_pos _))
  field_simp [hden]
  ring

/-- At least one adjacent old free component forces the old zero-height mass
to be at least one half, in both the free and boundary-contact cases. -/
lemma one_half_le_insertionOldZeroMass_of_nonempty {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (hBξ : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B)
    [Nonempty (AdjacentFreeComponent ξ B v)] :
    (1 : ℝ) / 2 ≤ insertionOldZeroMass hins B hBξ hvB := by
  have hk : 1 ≤ Fintype.card (AdjacentFreeComponent ξ B v) := Fintype.card_pos
  have ha : (2 : ℝ) ≤ 2 ^ Fintype.card (AdjacentFreeComponent ξ B v) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  rw [insertionOldZeroMass_eq_cases]
  split_ifs
  · unfold insertionWiredZeroMass
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [show (0 : ℝ) < 2 ^ Fintype.card (AdjacentFreeComponent ξ B v) by positivity]
  · unfold insertionFreeZeroMass
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [show (0 : ℝ) < 2 ^ Fintype.card (AdjacentFreeComponent ξ B v) by positivity]

/-- **Conditional pivotal cut-arm estimate.**  Reveal the exact exterior of an
insertion for which the old counter is zero and the inserted counter has its
first defect.  In the original wired torus law, the conditional defect mass
on this fibre is at most `1/2`. -/
theorem actual_pivotalCutArm_conditional_le_half {n : ℕ} [NeZero n]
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
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) ∧
            AbsoluteCutArmTail seed R r 1 (positiveBoundaryAbsoluteHeight ω)
          then (1 : ℝ) else 0) /
      (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) ≤
      (1 : ℝ) / 2 := by
  let hBη := positiveBoundaryCondition_insertion_of_not_mem hins B hBξ hvB
  rw [actual_insertion_new_eventRatio B hins hnbr hu0 hBξ hBη
    (AbsoluteCutArmTail seed R r 1) hold hnew]
  rw [actual_insertion_new_weightRatio hins B hBξ hvB]
  linarith [one_half_le_insertionOldZeroMass_of_nonempty hins B hBξ hvB]

/-- On a zero-counter profile the literal component cannot cross the source
radius. -/
lemma not_absoluteComponentRadiusGt_of_cutArmCounter_zero {n : ℕ}
    {ξ : NonnegativeTorusHeight n} {seed : Lattice} {L : ℝ} (hL : 64 ≤ L)
    (hgood : ¬ AbsoluteCutArmTail seed (L / 8) 4 1 ξ) :
    ¬ AbsoluteComponentRadiusGt seed L ξ := by
  intro hr
  have hzero : scaledCutArmCounter ξ.1.1.1 seed (L / 8) 4 = 0 :=
    Nat.eq_zero_of_not_pos hgood
  exact (not_lt_of_ge (componentRadiusTop_le_of_scaledCutArmCounter_eq_zero hL hzero)) hr

/-- **Conditional radius consequence at the `WiredRadiusArmMoment` scale.**
The same pivotal fibre has conditional literal radius-tail mass at most
`1/2`; no assumption that the inserted profile itself has a large component
is needed. -/
theorem actual_pivotalCutArm_conditional_radius_le_half {n : ℕ} [NeZero n]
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
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) ∧
            AbsoluteComponentRadiusGt seed L (positiveBoundaryAbsoluteHeight ω)
          then (1 : ℝ) else 0) /
      (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) ≤
      (1 : ℝ) / 2 := by
  have hnum : (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
      if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) ∧
          AbsoluteComponentRadiusGt seed L (positiveBoundaryAbsoluteHeight ω)
        then (1 : ℝ) else 0) ≤
      ∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
      if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) ∧
          AbsoluteCutArmTail seed (L / 8) 4 1 (positiveBoundaryAbsoluteHeight ω)
        then (1 : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro ω _hω
    by_cases hr : OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) ∧
        AbsoluteComponentRadiusGt seed L (positiveBoundaryAbsoluteHeight ω)
    · have ha : AbsoluteCutArmTail seed (L / 8) 4 1
          (positiveBoundaryAbsoluteHeight ω) := by
        change 1 ≤ scaledCutArmCounter
          (positiveBoundaryAbsoluteHeight ω).1.1.1 seed (L / 8) 4
        by_contra hn
        have hz : scaledCutArmCounter
            (positiveBoundaryAbsoluteHeight ω).1.1.1 seed (L / 8) 4 = 0 :=
          Nat.eq_zero_of_not_pos hn
        exact (not_lt_of_ge
          (componentRadiusTop_le_of_scaledCutArmCounter_eq_zero hL hz)) hr.2
      simp [hr, ha]
    · simp only [hr, if_false]
      split_ifs <;> norm_num
  calc
    _ ≤ (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) ∧
            AbsoluteCutArmTail seed (L / 8) 4 1 (positiveBoundaryAbsoluteHeight ω)
          then (1 : ℝ) else 0) /
      (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if OutsideOneSite v ξ (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) := by
      apply div_le_div_of_nonneg_right hnum
      apply Finset.sum_nonneg
      intro ω _hω
      split_ifs <;> norm_num
    _ ≤ (1 : ℝ) / 2 := actual_pivotalCutArm_conditional_le_half
      B hins hnbr hu0 hBξ hvB seed (L / 8) 4 hold hnew

end
end SquareIce.TorusLimit
