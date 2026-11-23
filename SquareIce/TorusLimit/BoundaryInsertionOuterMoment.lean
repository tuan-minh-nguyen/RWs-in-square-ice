import SquareIce.TorusLimit.BoundaryInsertionTower

/-!
# Normalized outer moments through a boundary insertion

For `B ⊆ B'`, the larger-boundary signed law has outer weight `w_old * p`
and normalization the sum of these weights. This module uses that *same*
normalization on both sides of a fixed-fibre comparison. It therefore proves
an outer comparison with the old fibre law, tilted by the literal insertion
probability, rather than incorrectly averaging the new fibres with the old
normalization.

The main application is the literal squared height difference after two-site
positive wiring. A strict version is available on any free, distinct component
pair. The differently normalized original old law is not asserted to satisfy
the same inequality: an exact cross-multiplied equivalence records precisely
the remaining outer-profile input.

The public implementation comparison is the complete finite normalization
and discrete-coupling proof bodies in `nitromannitol/Lattice-Probability` at
commit `0b6994229ccf31047ae7b654ecbec59496594700` (Apache-2.0, Lean 4.32.0).
They are used only as proof-pattern background; no foreign declaration or
artifact is imported here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

local instance boundaryInsertionOuterMomentPropDecidable (p : Prop) :
    Decidable p := Classical.propDecidable p

set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false
set_option linter.style.haveILetI false

/-- The exact contribution of an old absolute profile to the larger-boundary
normalization. Incompatible profiles contribute zero; compatible profiles
carry their native old weight times the old-fibre insertion probability. -/
noncomputable def boundaryInsertionProfileMass {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (ξ : PositiveBoundaryProfile n B)
    (B' : Set (Vertex n)) : ℝ :=
  if PositiveBoundaryCondition B' ξ.1.1 then
    positiveBoundaryWeight ξ * boundaryInsertionProbability ξ.1 B B' else 0

/-- The larger-boundary normalization, expressed on the old profile carrier. -/
noncomputable def boundaryInsertionTotalMass {n : ℕ} [NeZero n]
    (B B' : Set (Vertex n)) : ℝ :=
  ∑ ξ : PositiveBoundaryProfile n B, boundaryInsertionProfileMass ξ B'

/-- The old signed-fibre numerator on the literal extra-positivity event. -/
noncomputable def boundaryInsertionEventNumerator {n : ℕ} [NeZero n]
    (B B' : Set (Vertex n)) (F : TorusHeight n → ℝ) : ℝ :=
  ∑ ξ : PositiveBoundaryProfile n B,
    if PositiveBoundaryCondition B' ξ.1.1 then
      positiveBoundaryWeight ξ * boundaryFiberAverage ξ.1 B (fun h =>
        if PositiveBoundaryCondition B' h.1.1 then F h.1.1 else 0)
    else 0

/-- The old, not yet fibre-restricted, second argument of an insertion
comparison. Its outer weights are exactly those of the larger-boundary law;
thus its denominator is `boundaryInsertionTotalMass B B'`, not the old law's
unweighted normalization. -/
noncomputable def boundaryInsertionOldNumerator {n : ℕ} [NeZero n]
    (B B' : Set (Vertex n)) (F : TorusHeight n → ℝ) : ℝ :=
  ∑ ξ : PositiveBoundaryProfile n B,
    if PositiveBoundaryCondition B' ξ.1.1 then
      (positiveBoundaryWeight ξ * boundaryInsertionProbability ξ.1 B B') *
        boundaryFiberAverage ξ.1 B (fun h => F h.1.1)
    else 0

/-- The old-fibre observable with the exact insertion tilt and its matching
normalization. -/
noncomputable def boundaryInsertionOldFiberAverage {n : ℕ} [NeZero n]
    (B B' : Set (Vertex n)) (F : TorusHeight n → ℝ) : ℝ :=
  boundaryInsertionOldNumerator B B' F / boundaryInsertionTotalMass B B'

/-- The larger-boundary normalization is exactly the sum of the old-profile
insertion weights. -/
theorem boundaryInsertionTotalMass_eq {n : ℕ} [NeZero n]
    {B B' : Set (Vertex n)} (hBB : B ⊆ B') :
    boundaryInsertionTotalMass B B' =
      ∑ ξ : PositiveBoundaryProfile n B', positiveBoundaryWeight ξ := by
  simpa only [boundaryInsertionTotalMass, boundaryInsertionProfileMass,
    mul_one] using
    (sum_positiveBoundaryProfileWeight_ofLargerBoundary hBB (fun _ => (1 : ℝ))).symm

/-- Compatibility implies strictly positive insertion probability. -/
theorem boundaryInsertionProbability_pos_of_compatible {n : ℕ} [NeZero n]
    {B B' : Set (Vertex n)} (hBB : B ⊆ B')
    (ξ : PositiveBoundaryProfile n B)
    (hξ : PositiveBoundaryCondition B' ξ.1.1) :
    0 < boundaryInsertionProbability ξ.1 B B' := by
  let ξ' : PositiveBoundaryProfile n B' := ⟨ξ.1, hξ⟩
  have hw := positiveBoundaryWeight_eq_mul_boundaryInsertionProbability hBB ξ'
  change positiveBoundaryWeight ξ' = positiveBoundaryWeight ξ *
    boundaryInsertionProbability ξ.1 B B' at hw
  have hprod : 0 < positiveBoundaryWeight ξ *
      boundaryInsertionProbability ξ.1 B B' := by
    rw [← hw]
    exact positiveBoundaryWeight_pos ξ'
  exact (mul_pos_iff_of_pos_left (positiveBoundaryWeight_pos ξ)).mp hprod

/-- Multiply the conditional-fibre formula by its probability denominator.
This is the local identity used before summing over outer profiles. -/
theorem boundaryInsertionProbability_mul_fiberAverage {n : ℕ} [NeZero n]
    {B B' : Set (Vertex n)} (hBB : B ⊆ B')
    (ξ : PositiveBoundaryProfile n B)
    (hξ : PositiveBoundaryCondition B' ξ.1.1) (F : TorusHeight n → ℝ) :
    boundaryInsertionProbability ξ.1 B B' *
        boundaryFiberAverage ξ.1 B' (fun h => F h.1.1) =
      boundaryFiberAverage ξ.1 B (fun h =>
        if PositiveBoundaryCondition B' h.1.1 then F h.1.1 else 0) := by
  have hp := ne_of_gt (boundaryInsertionProbability_pos_of_compatible hBB ξ hξ)
  have havg := boundaryFiberAverage_ofLargerBoundary hBB hξ F
  have hmul := (eq_div_iff hp).mp havg
  simpa only [mul_comm] using hmul

/-- Exact transport of a new-fibre numerator to indicated old fibres. -/
theorem sum_weight_mul_fiberAverage_ofLargerBoundary {n : ℕ} [NeZero n]
    {B B' : Set (Vertex n)} (hBB : B ⊆ B') (F : TorusHeight n → ℝ) :
    (∑ ξ : PositiveBoundaryProfile n B', positiveBoundaryWeight ξ *
        boundaryFiberAverage ξ.1 B' (fun h => F h.1.1)) =
      boundaryInsertionEventNumerator B B' F := by
  rw [sum_positiveBoundaryProfileWeight_ofLargerBoundary hBB
    (fun ξ => boundaryFiberAverage ξ B' (fun h => F h.1.1))]
  unfold boundaryInsertionEventNumerator
  apply Finset.sum_congr rfl
  intro ξ _hξ
  by_cases hξ : PositiveBoundaryCondition B' ξ.1.1
  · simp only [hξ, if_true]
    have havg := boundaryInsertionProbability_mul_fiberAverage hBB ξ hξ F
    calc
      (positiveBoundaryWeight ξ * boundaryInsertionProbability ξ.1 B B') *
          boundaryFiberAverage ξ.1 B' (fun h => F h.1.1) =
        positiveBoundaryWeight ξ *
          (boundaryInsertionProbability ξ.1 B B' *
            boundaryFiberAverage ξ.1 B' (fun h => F h.1.1)) := by ring
      _ = _ := by rw [havg]
  · simp only [hξ, if_false]

/-- The larger-boundary expectation, with numerator and denominator both
expressed on the old profile carrier. -/
theorem positiveBoundaryHeightAverage_ofLargerBoundary {n : ℕ} [NeZero n]
    {B B' : Set (Vertex n)} (hBB : B ⊆ B') (F : TorusHeight n → ℝ) :
    positiveBoundaryHeightAverage B' (fun h => F h.1) =
      boundaryInsertionEventNumerator B B' F / boundaryInsertionTotalMass B B' := by
  rw [positiveBoundaryHeightAverage_eq_fiber_tower,
    sum_weight_mul_fiberAverage_ofLargerBoundary hBB,
    ← boundaryInsertionTotalMass_eq hBB]

/-- Positivity of the common insertion normalization. -/
theorem boundaryInsertionTotalMass_pos {n : ℕ} [NeZero n]
    {B B' : Set (Vertex n)} (hBB : B ⊆ B')
    [Nonempty (PositiveBoundaryProfile n B')] :
    0 < boundaryInsertionTotalMass B B' := by
  rw [boundaryInsertionTotalMass_eq hBB]
  exact positiveBoundaryWeight_sum_pos n B'

/-- Cross-multiplied form of the exact normalized insertion law. -/
theorem positiveBoundaryHeightAverage_mul_insertionTotalMass {n : ℕ} [NeZero n]
    {B B' : Set (Vertex n)} (hBB : B ⊆ B')
    [Nonempty (PositiveBoundaryProfile n B')] (F : TorusHeight n → ℝ) :
    positiveBoundaryHeightAverage B' (fun h => F h.1) *
        boundaryInsertionTotalMass B B' = boundaryInsertionEventNumerator B B' F := by
  rw [positiveBoundaryHeightAverage_ofLargerBoundary hBB]
  exact div_mul_cancel₀ _ (ne_of_gt (boundaryInsertionTotalMass_pos hBB))

/-- A fixed-fibre comparison becomes a genuine normalized outer comparison
when the old fibre is given exactly the new law's insertion tilt. -/
theorem positiveBoundaryHeightAverage_le_insertionOldFiberAverage {n : ℕ}
    [NeZero n] {B B' : Set (Vertex n)} (hBB : B ⊆ B')
    [Nonempty (PositiveBoundaryProfile n B')] (F : TorusHeight n → ℝ)
    (hle : ∀ ξ : PositiveBoundaryProfile n B,
      PositiveBoundaryCondition B' ξ.1.1 →
      boundaryFiberAverage ξ.1 B' (fun h => F h.1.1) ≤
        boundaryFiberAverage ξ.1 B (fun h => F h.1.1)) :
    positiveBoundaryHeightAverage B' (fun h => F h.1) ≤
      boundaryInsertionOldFiberAverage B B' F := by
  have hp := boundaryInsertionTotalMass_pos (B := B) hBB
  have hnum : boundaryInsertionEventNumerator B B' F ≤
      boundaryInsertionOldNumerator B B' F := by
    unfold boundaryInsertionEventNumerator boundaryInsertionOldNumerator
    apply Finset.sum_le_sum
    intro ξ _hξ
    by_cases hξ : PositiveBoundaryCondition B' ξ.1.1
    · simp only [hξ, if_true]
      have hpξ := boundaryInsertionProbability_pos_of_compatible hBB ξ hξ
      have havg := boundaryInsertionProbability_mul_fiberAverage hBB ξ hξ F
      calc
        positiveBoundaryWeight ξ * boundaryFiberAverage ξ.1 B (fun h =>
            if PositiveBoundaryCondition B' h.1.1 then F h.1.1 else 0) =
            positiveBoundaryWeight ξ *
              (boundaryInsertionProbability ξ.1 B B' *
                boundaryFiberAverage ξ.1 B' (fun h => F h.1.1)) := by rw [havg]
        _ ≤ positiveBoundaryWeight ξ *
              (boundaryInsertionProbability ξ.1 B B' *
                boundaryFiberAverage ξ.1 B (fun h => F h.1.1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hle ξ hξ) hpξ.le)
            (positiveBoundaryWeight_pos ξ).le
        _ = (positiveBoundaryWeight ξ * boundaryInsertionProbability ξ.1 B B') *
              boundaryFiberAverage ξ.1 B (fun h => F h.1.1) := by ring
    · simp only [hξ, if_false, le_refl]
  rw [positiveBoundaryHeightAverage_ofLargerBoundary hBB]
  exact (div_le_div_iff_of_pos_right hp).2 hnum

/-- Strict outer comparison from one strict compatible fibre. Only that one
profile is required to satisfy the strict hypothesis; all other profiles use
the non-strict comparison. -/
theorem positiveBoundaryHeightAverage_lt_insertionOldFiberAverage {n : ℕ}
    [NeZero n] {B B' : Set (Vertex n)} (hBB : B ⊆ B')
    [Nonempty (PositiveBoundaryProfile n B')] (F : TorusHeight n → ℝ)
    (hle : ∀ ξ : PositiveBoundaryProfile n B,
      PositiveBoundaryCondition B' ξ.1.1 →
      boundaryFiberAverage ξ.1 B' (fun h => F h.1.1) ≤
        boundaryFiberAverage ξ.1 B (fun h => F h.1.1))
    (hlt : ∃ ξ : PositiveBoundaryProfile n B,
      ∃ _hξ : PositiveBoundaryCondition B' ξ.1.1,
        boundaryFiberAverage ξ.1 B' (fun h => F h.1.1) <
          boundaryFiberAverage ξ.1 B (fun h => F h.1.1)) :
    positiveBoundaryHeightAverage B' (fun h => F h.1) <
      boundaryInsertionOldFiberAverage B B' F := by
  have hp := boundaryInsertionTotalMass_pos (B := B) hBB
  have hterm (ξ : PositiveBoundaryProfile n B) :
      (if PositiveBoundaryCondition B' ξ.1.1 then
        positiveBoundaryWeight ξ * boundaryFiberAverage ξ.1 B (fun h =>
          if PositiveBoundaryCondition B' h.1.1 then F h.1.1 else 0)
       else 0) ≤
      (if PositiveBoundaryCondition B' ξ.1.1 then
        (positiveBoundaryWeight ξ * boundaryInsertionProbability ξ.1 B B') *
          boundaryFiberAverage ξ.1 B (fun h => F h.1.1)
       else 0) := by
    by_cases hξ : PositiveBoundaryCondition B' ξ.1.1
    · simp only [hξ, if_true]
      have hpξ := boundaryInsertionProbability_pos_of_compatible hBB ξ hξ
      have havg := boundaryInsertionProbability_mul_fiberAverage hBB ξ hξ F
      calc
        positiveBoundaryWeight ξ * boundaryFiberAverage ξ.1 B (fun h =>
            if PositiveBoundaryCondition B' h.1.1 then F h.1.1 else 0) =
            positiveBoundaryWeight ξ *
              (boundaryInsertionProbability ξ.1 B B' *
                boundaryFiberAverage ξ.1 B' (fun h => F h.1.1)) := by rw [havg]
        _ ≤ positiveBoundaryWeight ξ *
              (boundaryInsertionProbability ξ.1 B B' *
                boundaryFiberAverage ξ.1 B (fun h => F h.1.1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hle ξ hξ) hpξ.le)
            (positiveBoundaryWeight_pos ξ).le
        _ = (positiveBoundaryWeight ξ * boundaryInsertionProbability ξ.1 B B') *
              boundaryFiberAverage ξ.1 B (fun h => F h.1.1) := by ring
    · simp only [hξ, if_false, le_refl]
  have hone : ∃ ξ ∈ (Finset.univ : Finset (PositiveBoundaryProfile n B)),
      (if PositiveBoundaryCondition B' ξ.1.1 then
        positiveBoundaryWeight ξ * boundaryFiberAverage ξ.1 B (fun h =>
          if PositiveBoundaryCondition B' h.1.1 then F h.1.1 else 0)
       else 0) <
      (if PositiveBoundaryCondition B' ξ.1.1 then
        (positiveBoundaryWeight ξ * boundaryInsertionProbability ξ.1 B B') *
          boundaryFiberAverage ξ.1 B (fun h => F h.1.1)
       else 0) := by
    obtain ⟨ξ, hξ, hstrict⟩ := hlt
    refine ⟨ξ, Finset.mem_univ _, ?_⟩
    simp only [hξ, if_true]
    have hpξ := boundaryInsertionProbability_pos_of_compatible hBB ξ hξ
    have havg := boundaryInsertionProbability_mul_fiberAverage hBB ξ hξ F
    calc
      positiveBoundaryWeight ξ * boundaryFiberAverage ξ.1 B (fun h =>
          if PositiveBoundaryCondition B' h.1.1 then F h.1.1 else 0) =
          positiveBoundaryWeight ξ *
            (boundaryInsertionProbability ξ.1 B B' *
              boundaryFiberAverage ξ.1 B' (fun h => F h.1.1)) := by rw [havg]
      _ < positiveBoundaryWeight ξ *
            (boundaryInsertionProbability ξ.1 B B' *
              boundaryFiberAverage ξ.1 B (fun h => F h.1.1)) :=
        mul_lt_mul_of_pos_left
          (mul_lt_mul_of_pos_left hstrict hpξ) (positiveBoundaryWeight_pos ξ)
      _ = (positiveBoundaryWeight ξ * boundaryInsertionProbability ξ.1 B B') *
            boundaryFiberAverage ξ.1 B (fun h => F h.1.1) := by ring
  have hnum : boundaryInsertionEventNumerator B B' F <
      boundaryInsertionOldNumerator B B' F := by
    unfold boundaryInsertionEventNumerator boundaryInsertionOldNumerator
    exact Finset.sum_lt_sum (fun ξ _hξ => hterm ξ) hone
  rw [positiveBoundaryHeightAverage_ofLargerBoundary hBB]
  exact (div_lt_div_iff_of_pos_right hp).2 hnum

/-- The literal squared height difference evaluated on a signed torus height. -/
def boundaryHeightDifferenceSq {n : ℕ} [NeZero n]
    (u v : Vertex n) (h : TorusHeight n) : ℝ :=
  ((torusHeightAt h u : ℝ) - (torusHeightAt h v : ℝ)) ^ 2

/-- The boundary obtained by positively wiring first `u`, then `v`. -/
def doubleWiredBoundary {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (u v : Vertex n) : Set (Vertex n) :=
  Set.insert v (Set.insert u B)

lemma subset_doubleWiredBoundary {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (u v : Vertex n) : B ⊆ doubleWiredBoundary B u v := by
  intro w hw
  exact Set.mem_insert_of_mem v (Set.mem_insert_of_mem u hw)

/-- On every old profile compatible with the double wiring, the existing
fixed-fibre comparison has the exact global squared-height observable. -/
theorem boundaryFiberAverage_doubleWiring_le_of_compatible {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (u v : Vertex n) (ξ : PositiveBoundaryProfile n B)
    (hξ : PositiveBoundaryCondition (doubleWiredBoundary B u v) ξ.1.1) :
    boundaryFiberAverage ξ.1 (doubleWiredBoundary B u v)
        (fun h => boundaryHeightDifferenceSq u v h.1.1) ≤
      boundaryFiberAverage ξ.1 B
        (fun h => boundaryHeightDifferenceSq u v h.1.1) := by
  have hu : 0 < torusHeightAt ξ.1.1 u := hξ u (by
    exact Set.mem_insert_of_mem v (Set.mem_insert u B))
  have hv : 0 < torusHeightAt ξ.1.1 v := hξ v (by
    exact Set.mem_insert v (Set.insert u B))
  let u' : positiveSupport ξ.1 := ⟨u, hu⟩
  let v' : positiveSupport ξ.1 := ⟨v, hv⟩
  have hB : ∀ w ∈ B, 0 < torusHeightAt ξ.1.1 w := fun w hw =>
    hξ w (subset_doubleWiredBoundary B u v hw)
  have hfixed := boundaryFiberAverage_heightDifference_sq_double_wiring_le
    ξ.1 B hB u' v'
  simpa only [doubleWiredBoundary, boundaryHeightDifferenceSq,
    boundarySignedHeight, u', v'] using hfixed

/-- Strict fixed-fibre drop on one compatible old profile, with explicit
positive-support representatives and exactly the usual freeness/distinctness
hypotheses. -/
theorem boundaryFiberAverage_doubleWiring_lt_of_free {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (u v : Vertex n) (ξ : PositiveBoundaryProfile n B)
    (u' v' : positiveSupport ξ.1) (hu_eq : u'.1 = u) (hv_eq : v'.1 = v)
    (hξ : PositiveBoundaryCondition (doubleWiredBoundary B u v) ξ.1.1)
    (hu : ¬ ComponentTouches ξ.1 B
      ((positiveSupportGraph ξ.1).connectedComponentMk u'))
    (hv : ¬ ComponentTouches ξ.1 B
      ((positiveSupportGraph ξ.1).connectedComponentMk v'))
    (huv : (positiveSupportGraph ξ.1).connectedComponentMk u' ≠
      (positiveSupportGraph ξ.1).connectedComponentMk v') :
    boundaryFiberAverage ξ.1 (doubleWiredBoundary B u v)
        (fun h => boundaryHeightDifferenceSq u v h.1.1) <
      boundaryFiberAverage ξ.1 B
        (fun h => boundaryHeightDifferenceSq u v h.1.1) := by
  have hB : ∀ w ∈ B, 0 < torusHeightAt ξ.1.1 w := fun w hw =>
    hξ w (subset_doubleWiredBoundary B u v hw)
  have hfixed := boundaryFiberAverage_heightDifference_sq_double_wiring_lt
    ξ.1 B hB u' v' hu hv huv
  rw [hu_eq, hv_eq] at hfixed
  simpa only [doubleWiredBoundary, boundaryHeightDifferenceSq,
    boundarySignedHeight] using hfixed

/-- **Normalized outer two-site second-moment comparison.** The larger,
doubly wired signed law is compared with the *old* sign fibres carrying the
literal insertion weights and their exact common normalization. This is not
an unproved comparison with the original, differently normalized old law. -/
theorem positiveBoundaryHeightAverage_doubleWiring_le_insertionOldFiberAverage
    {n : ℕ} [NeZero n] (B : Set (Vertex n)) (u v : Vertex n)
    [Nonempty (PositiveBoundaryProfile n (doubleWiredBoundary B u v))] :
    positiveBoundaryHeightAverage (doubleWiredBoundary B u v)
        (fun h => boundaryHeightDifferenceSq u v h.1) ≤
      boundaryInsertionOldFiberAverage B (doubleWiredBoundary B u v)
        (boundaryHeightDifferenceSq u v) := by
  exact positiveBoundaryHeightAverage_le_insertionOldFiberAverage
    (subset_doubleWiredBoundary B u v) (boundaryHeightDifferenceSq u v)
    (boundaryFiberAverage_doubleWiring_le_of_compatible u v)

/-- Strict normalized outer comparison from one actual old profile whose two
evaluation components are free and distinct before the double wiring. The
positive outer mass of that profile makes the sum strict. -/
theorem positiveBoundaryHeightAverage_doubleWiring_lt_insertionOldFiberAverage
    {n : ℕ} [NeZero n] {B : Set (Vertex n)} (u v : Vertex n)
    [Nonempty (PositiveBoundaryProfile n (doubleWiredBoundary B u v))]
    (ξ : PositiveBoundaryProfile n B) (u' v' : positiveSupport ξ.1)
    (hu_eq : u'.1 = u) (hv_eq : v'.1 = v)
    (hξ : PositiveBoundaryCondition (doubleWiredBoundary B u v) ξ.1.1)
    (hu : ¬ ComponentTouches ξ.1 B
      ((positiveSupportGraph ξ.1).connectedComponentMk u'))
    (hv : ¬ ComponentTouches ξ.1 B
      ((positiveSupportGraph ξ.1).connectedComponentMk v'))
    (huv : (positiveSupportGraph ξ.1).connectedComponentMk u' ≠
      (positiveSupportGraph ξ.1).connectedComponentMk v') :
    positiveBoundaryHeightAverage (doubleWiredBoundary B u v)
        (fun h => boundaryHeightDifferenceSq u v h.1) <
      boundaryInsertionOldFiberAverage B (doubleWiredBoundary B u v)
        (boundaryHeightDifferenceSq u v) := by
  apply positiveBoundaryHeightAverage_lt_insertionOldFiberAverage
    (subset_doubleWiredBoundary B u v) (boundaryHeightDifferenceSq u v)
    (boundaryFiberAverage_doubleWiring_le_of_compatible u v)
  exact ⟨ξ, hξ, boundaryFiberAverage_doubleWiring_lt_of_free
    u v ξ u' v' hu_eq hv_eq hξ hu hv huv⟩

/-- Exact full-law comparison gate. Unlike the tilted comparison above, this
uses the original old normalization. It is equivalent to the displayed
cross-multiplied inequality; no such inequality is supplied without further
cross-profile input. -/
theorem positiveBoundaryHeightAverage_doubleWiring_le_old_iff {n : ℕ}
    [NeZero n] (B : Set (Vertex n)) (u v : Vertex n)
    [Nonempty (PositiveBoundaryProfile n B)]
    [Nonempty (PositiveBoundaryProfile n (doubleWiredBoundary B u v))] :
    positiveBoundaryHeightAverage (doubleWiredBoundary B u v)
        (fun h => boundaryHeightDifferenceSq u v h.1) ≤
      positiveBoundaryHeightAverage B (fun h => boundaryHeightDifferenceSq u v h.1) ↔
    (∑ ξ : PositiveBoundaryProfile n (doubleWiredBoundary B u v),
        positiveBoundaryWeight ξ * boundaryFiberAverage ξ.1
          (doubleWiredBoundary B u v)
          (fun h => boundaryHeightDifferenceSq u v h.1.1)) *
        (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ) ≤
      (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ *
        boundaryFiberAverage ξ.1 B
          (fun h => boundaryHeightDifferenceSq u v h.1.1)) *
        (∑ ξ : PositiveBoundaryProfile n (doubleWiredBoundary B u v),
          positiveBoundaryWeight ξ) := by
  rw [positiveBoundaryHeightAverage_eq_fiber_tower,
    positiveBoundaryHeightAverage_eq_fiber_tower]
  exact div_le_div_iff₀
    (positiveBoundaryWeight_sum_pos n (doubleWiredBoundary B u v))
    (positiveBoundaryWeight_sum_pos n B)

end
end SquareIce.TorusLimit
