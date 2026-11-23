import SquareIce.TorusLimit.AbsoluteProfileGlobalFKG
import SquareIce.TorusLimit.FiniteMonotoneFKG

/-!
# Positive-association bounds for genuine rooted component paths

The rooted positive-support graph is monotone in the absolute-height profile.
Consequently the existing global FKG theorem for the literal positively wired
zero-winding law applies to component-to-boundary paths.  We prove the
arbitrary-real and decreasing-observable forms needed for avoidance events,
then a finite-family product inequality for simultaneous avoidance.

This is an actual finite-volume component-path estimate.  It is not a decay
bound for `componentRadiusTop`, and it does not assert monotonicity of signed
agreement arms.  Any numerical one-root probability input in the final
corollary is kept explicit.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume
open SimpleGraph

noncomputable section

local instance rootedPathPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Positive-support edges and boundary wires persist when the absolute
height is increased pointwise. -/
lemma rootedPositiveGraph_mono {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} (hξη : ξ ≤ η) (B : Set (Vertex n)) :
    rootedPositiveGraph ξ B ≤ rootedPositiveGraph η B := by
  intro x y hxy
  cases x with
  | none =>
      cases y with
      | none => exact hxy
      | some v =>
          exact ⟨hxy.1, lt_of_lt_of_le hxy.2
            (hξη (planeRepresentative v))⟩
  | some u =>
      cases y with
      | none =>
          exact ⟨hxy.1, lt_of_lt_of_le hxy.2
            (hξη (planeRepresentative u))⟩
      | some v =>
          exact ⟨hxy.1,
            lt_of_lt_of_le hxy.2.1 (hξη (planeRepresentative u)),
            lt_of_lt_of_le hxy.2.2 (hξη (planeRepresentative v))⟩

/-- The literal event that a vertex is joined by a positive-support path to
the positively wired root. -/
def RootedPositiveArm {n : ℕ} (ξ : NonnegativeTorusHeight n)
    (B : Set (Vertex n)) (u : Vertex n) : Prop :=
  (rootedPositiveGraph ξ B).Reachable (some u) none

lemma rootedPositiveArm_mono {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} (hξη : ξ ≤ η)
    {B : Set (Vertex n)} {u : Vertex n} :
    RootedPositiveArm ξ B u → RootedPositiveArm η B u := by
  intro h
  exact h.mono (rootedPositiveGraph_mono hξη B)

/-- On a positive starting vertex this is exactly the already-defined event
that its positive component touches the boundary. -/
theorem rootedPositiveArm_iff_componentTouches {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (u : positiveSupport ξ) :
    RootedPositiveArm ξ B u.1 ↔
      ComponentTouches ξ B ((positiveSupportGraph ξ).connectedComponentMk u) := by
  exact ⟨touches_of_rooted_reachable_root B u,
    rooted_reachable_root_of_touches B u⟩

/-- The real indicator of a rooted positive arm. -/
def rootedArmIndicator {n : ℕ} (B : Set (Vertex n)) (u : Vertex n)
    (ξ : NonnegativeTorusHeight n) : ℝ :=
  if RootedPositiveArm ξ B u then 1 else 0

/-- The real indicator that there is no rooted positive arm. -/
def rootedNoArmIndicator {n : ℕ} (B : Set (Vertex n)) (u : Vertex n)
    (ξ : NonnegativeTorusHeight n) : ℝ :=
  if ¬ RootedPositiveArm ξ B u then 1 else 0

lemma rootedArmIndicator_nonneg {n : ℕ} (B : Set (Vertex n))
    (u : Vertex n) : 0 ≤ rootedArmIndicator B u := by
  intro ξ
  unfold rootedArmIndicator
  split_ifs <;> norm_num

lemma rootedNoArmIndicator_nonneg {n : ℕ} (B : Set (Vertex n))
    (u : Vertex n) : 0 ≤ rootedNoArmIndicator B u := by
  intro ξ
  unfold rootedNoArmIndicator
  split_ifs <;> norm_num

lemma rootedArmIndicator_monotone {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (u : Vertex n) :
    Monotone (rootedArmIndicator B u) := by
  intro ξ η hξη
  by_cases hξ : RootedPositiveArm ξ B u
  · have hη := rootedPositiveArm_mono hξη hξ
    simp [rootedArmIndicator, hξ, hη]
  · simp only [rootedArmIndicator, hξ, if_false]
    split_ifs <;> norm_num

lemma rootedNoArmIndicator_antitone {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (u : Vertex n) :
    Antitone (rootedNoArmIndicator B u) := by
  intro ξ η hξη
  by_cases hη : RootedPositiveArm η B u
  · have hnη : ¬ ¬ RootedPositiveArm η B u := not_not_intro hη
    simp only [rootedNoArmIndicator, hnη, if_false]
    split_ifs <;> norm_num
  · have hnξ : ¬ RootedPositiveArm ξ B u := by
      intro hξ
      exact hη (rootedPositiveArm_mono hξη hξ)
    have hnη : ¬ RootedPositiveArm η B u := hη
    simp [rootedNoArmIndicator, hnξ, hnη]

lemma integrable_rootedArmIndicator {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (u : Vertex n) :
    Integrable (fun ω => rootedArmIndicator B u (positiveBoundaryAbsoluteHeight ω))
      (positiveBoundaryZeroWindingMeasure n B) := by
  apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
  filter_upwards [] with ω
  unfold rootedArmIndicator
  split_ifs <;> simp

lemma integrable_rootedNoArmIndicator {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (u : Vertex n) :
    Integrable (fun ω => rootedNoArmIndicator B u (positiveBoundaryAbsoluteHeight ω))
      (positiveBoundaryZeroWindingMeasure n B) := by
  apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
  filter_upwards [] with ω
  unfold rootedNoArmIndicator
  split_ifs <;> simp

lemma rootedNoArmIndicator_eq_one_sub {n : ℕ} (B : Set (Vertex n))
    (u : Vertex n) (ξ : NonnegativeTorusHeight n) :
    rootedNoArmIndicator B u ξ = 1 - rootedArmIndicator B u ξ := by
  unfold rootedNoArmIndicator rootedArmIndicator
  by_cases h : RootedPositiveArm ξ B u <;> simp [h]

/-- The avoidance integral is exactly one minus the corresponding genuine
rooted component-path probability. -/
theorem integral_rootedNoArm_eq_one_sub_integral_rootedArm
    {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] (u : Vertex n) :
    (∫ ω, rootedNoArmIndicator B u (positiveBoundaryAbsoluteHeight ω)
        ∂positiveBoundaryZeroWindingMeasure n B) =
      1 - ∫ ω, rootedArmIndicator B u (positiveBoundaryAbsoluteHeight ω)
        ∂positiveBoundaryZeroWindingMeasure n B := by
  have heq : (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
      rootedNoArmIndicator B u (positiveBoundaryAbsoluteHeight ω)) =
      (fun ω => 1 - rootedArmIndicator B u (positiveBoundaryAbsoluteHeight ω)) := by
    funext ω
    exact rootedNoArmIndicator_eq_one_sub B u _
  rw [heq, integral_sub (integrable_const 1) (integrable_rootedArmIndicator B u)]
  simp

/-- Weighted FKG for arbitrary real increasing observables on the literal
positive-boundary profile law.  Nonnegativity is removed by the proved shift
argument, not by an extra hypothesis. -/
theorem positiveBoundaryProfile_normalized_fkg_of_monotone {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryProfile n B)]
    (F G : PositiveBoundaryProfile n B → ℝ)
    (hF : Monotone F) (hG : Monotone G) :
    ((∑ ξ, positiveBoundaryWeight ξ * F ξ) /
        (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ)) *
      ((∑ ξ, positiveBoundaryWeight ξ * G ξ) /
        (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ)) ≤
    (∑ ξ, positiveBoundaryWeight ξ * (F ξ * G ξ)) /
      (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ) := by
  let Z : ℝ := ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ
  let A : ℝ := ∑ ξ, positiveBoundaryWeight ξ * F ξ
  let C : ℝ := ∑ ξ, positiveBoundaryWeight ξ * G ξ
  let D : ℝ := ∑ ξ, positiveBoundaryWeight ξ * (F ξ * G ξ)
  have hZ : 0 < Z := positiveBoundaryWeight_sum_pos n B
  have h : A * C ≤ Z * D :=
    weighted_fkg_of_monotone_of_nonneg_version positiveBoundaryWeight
      (fun K L hK₀ hL₀ hK hL => positiveBoundaryProfile_weighted_fkg B K L
        hK₀ hL₀ hK hL) F G hF hG
  change (A / Z) * (C / Z) ≤ D / Z
  rw [div_mul_div_comm]
  refine (div_le_div_iff₀ (mul_pos hZ hZ) hZ).2 ?_
  calc
    (A * C) * Z ≤ (Z * D) * Z := mul_le_mul_of_nonneg_right h hZ.le
    _ = D * (Z * Z) := by ring

/-- Actual square-ice integral FKG for arbitrary real increasing observables. -/
theorem positiveBoundaryZeroWinding_abs_fkg_integral_of_monotone
    {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (F G : NonnegativeTorusHeight n → ℝ)
    (hF : Monotone F) (hG : Monotone G) :
    (∫ ω, F (positiveBoundaryAbsoluteHeight ω)
        ∂positiveBoundaryZeroWindingMeasure n B) *
      (∫ ω, G (positiveBoundaryAbsoluteHeight ω)
        ∂positiveBoundaryZeroWindingMeasure n B) ≤
    ∫ ω, F (positiveBoundaryAbsoluteHeight ω) *
      G (positiveBoundaryAbsoluteHeight ω) ∂positiveBoundaryZeroWindingMeasure n B := by
  let ω := Classical.arbitrary (PositiveBoundaryZeroWindingEnvironment n B)
  let h := zeroWindingPositiveBoundaryEquiv n B ω
  let ξ := (positiveBoundaryHeightEquiv n B h).1
  letI : Nonempty (PositiveBoundaryProfile n B) := ⟨ξ⟩
  rw [integral_positiveBoundaryZeroWinding_abs n B F,
    integral_positiveBoundaryZeroWinding_abs n B G,
    integral_positiveBoundaryZeroWinding_abs n B (fun ξ => F ξ * G ξ)]
  exact positiveBoundaryProfile_normalized_fkg_of_monotone B
    (fun ξ => F ξ.1) (fun ξ => G ξ.1)
    (fun _ _ hξη => hF hξη) (fun _ _ hξη => hG hξη)

/-- Harris/FKG lower correlation for arbitrary real decreasing
observables on the actual positively wired law. -/
theorem positiveBoundaryZeroWinding_abs_fkg_integral_of_antitone
    {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (F G : NonnegativeTorusHeight n → ℝ)
    (hF : Antitone F) (hG : Antitone G) :
    (∫ ω, F (positiveBoundaryAbsoluteHeight ω)
        ∂positiveBoundaryZeroWindingMeasure n B) *
      (∫ ω, G (positiveBoundaryAbsoluteHeight ω)
        ∂positiveBoundaryZeroWindingMeasure n B) ≤
    ∫ ω, F (positiveBoundaryAbsoluteHeight ω) *
      G (positiveBoundaryAbsoluteHeight ω) ∂positiveBoundaryZeroWindingMeasure n B := by
  have h := positiveBoundaryZeroWinding_abs_fkg_integral_of_monotone B
    (fun ξ => -F ξ) (fun ξ => -G ξ)
    (fun _ _ hξη => neg_le_neg (hF hξη))
    (fun _ _ hξη => neg_le_neg (hG hξη))
  simpa only [integral_neg, neg_mul_neg] using h

/-- Simultaneous avoidance of the root by every vertex in a finite set. -/
def RootedNoArms {n : ℕ} (s : Finset (Vertex n))
    (B : Set (Vertex n)) (ξ : NonnegativeTorusHeight n) : Prop :=
  ∀ u ∈ s, ¬ RootedPositiveArm ξ B u

/-- Its real indicator. -/
def rootedNoArmsIndicator {n : ℕ} (s : Finset (Vertex n))
    (B : Set (Vertex n)) (ξ : NonnegativeTorusHeight n) : ℝ :=
  if RootedNoArms s B ξ then 1 else 0

lemma rootedNoArmsIndicator_nonneg {n : ℕ} (s : Finset (Vertex n))
    (B : Set (Vertex n)) : 0 ≤ rootedNoArmsIndicator s B := by
  intro ξ
  unfold rootedNoArmsIndicator
  split_ifs <;> norm_num

lemma rootedNoArmsIndicator_antitone {n : ℕ} [NeZero n]
    (s : Finset (Vertex n)) (B : Set (Vertex n)) :
    Antitone (rootedNoArmsIndicator s B) := by
  intro ξ η hξη
  by_cases hη : RootedNoArms s B η
  · have hξ : RootedNoArms s B ξ := by
      intro u hu harm
      exact hη u hu (rootedPositiveArm_mono hξη harm)
    simp [rootedNoArmsIndicator, hξ, hη]
  · have hnη : ¬ RootedNoArms s B η := hη
    simp only [rootedNoArmsIndicator, hnη, if_false]
    split_ifs <;> norm_num

@[simp] lemma rootedNoArms_empty {n : ℕ} (B : Set (Vertex n))
    (ξ : NonnegativeTorusHeight n) : RootedNoArms ∅ B ξ := by
  simp [RootedNoArms]

lemma rootedNoArms_insert_iff {n : ℕ} {u : Vertex n}
    {s : Finset (Vertex n)} {B : Set (Vertex n)}
    {ξ : NonnegativeTorusHeight n} :
    RootedNoArms (insert u s) B ξ ↔
      (¬ RootedPositiveArm ξ B u) ∧ RootedNoArms s B ξ := by
  simp [RootedNoArms]

lemma rootedNoArmsIndicator_insert {n : ℕ} (u : Vertex n)
    (s : Finset (Vertex n)) (B : Set (Vertex n))
    (ξ : NonnegativeTorusHeight n) :
    rootedNoArmIndicator B u ξ * rootedNoArmsIndicator s B ξ =
      rootedNoArmsIndicator (insert u s) B ξ := by
  by_cases hu : RootedPositiveArm ξ B u
  · have hnu : ¬ ¬ RootedPositiveArm ξ B u := not_not_intro hu
    have hins : ¬ RootedNoArms (insert u s) B ξ := by
      rw [rootedNoArms_insert_iff]
      simp [hu]
    simp [rootedNoArmIndicator, rootedNoArmsIndicator, hnu, hins]
  · by_cases hs : RootedNoArms s B ξ
    · have hins : RootedNoArms (insert u s) B ξ :=
        rootedNoArms_insert_iff.mpr ⟨hu, hs⟩
      simp [rootedNoArmIndicator, rootedNoArmsIndicator, hu, hs, hins]
    · have hins : ¬ RootedNoArms (insert u s) B ξ := by
        rw [rootedNoArms_insert_iff]
        simp [hs]
      simp [rootedNoArmIndicator, rootedNoArmsIndicator, hu, hs, hins]

/-- Pairwise positive association of one-root avoidance and finite-family
avoidance on the actual positively wired zero-winding law. -/
theorem integral_rootedNoArm_mul_rootedNoArms_le
    {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (u : Vertex n) (s : Finset (Vertex n)) :
    (∫ ω, rootedNoArmIndicator B u (positiveBoundaryAbsoluteHeight ω)
        ∂positiveBoundaryZeroWindingMeasure n B) *
      (∫ ω, rootedNoArmsIndicator s B (positiveBoundaryAbsoluteHeight ω)
        ∂positiveBoundaryZeroWindingMeasure n B) ≤
    ∫ ω, rootedNoArmIndicator B u (positiveBoundaryAbsoluteHeight ω) *
      rootedNoArmsIndicator s B (positiveBoundaryAbsoluteHeight ω)
      ∂positiveBoundaryZeroWindingMeasure n B := by
  exact positiveBoundaryZeroWinding_abs_fkg_integral_of_antitone B
    (rootedNoArmIndicator B u) (rootedNoArmsIndicator s B)
    (rootedNoArmIndicator_antitone B u) (rootedNoArmsIndicator_antitone s B)

/-- **Finite rooted-path avoidance product bound.**  The product of the exact
single-root avoidance probabilities is a lower bound for simultaneous
avoidance.  No product law, independence, signed-arm monotonicity, or
numerical arm-tail estimate is assumed. -/
theorem prod_integral_rootedNoArm_le_integral_rootedNoArms
    {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (s : Finset (Vertex n)) :
    (∏ u ∈ s, ∫ ω, rootedNoArmIndicator B u (positiveBoundaryAbsoluteHeight ω)
        ∂positiveBoundaryZeroWindingMeasure n B) ≤
    ∫ ω, rootedNoArmsIndicator s B (positiveBoundaryAbsoluteHeight ω)
      ∂positiveBoundaryZeroWindingMeasure n B := by
  induction s using Finset.induction_on with
  | empty =>
      simp [rootedNoArmsIndicator]
  | @insert u s hu ih =>
      rw [Finset.prod_insert hu]
      calc
        _ ≤ (∫ ω, rootedNoArmIndicator B u (positiveBoundaryAbsoluteHeight ω)
            ∂positiveBoundaryZeroWindingMeasure n B) *
          (∫ ω, rootedNoArmsIndicator s B (positiveBoundaryAbsoluteHeight ω)
            ∂positiveBoundaryZeroWindingMeasure n B) := by
          apply mul_le_mul_of_nonneg_left ih
          exact integral_nonneg (fun ω => rootedNoArmIndicator_nonneg B u _)
        _ ≤ _ := integral_rootedNoArm_mul_rootedNoArms_le B u s
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [] with ω
          exact rootedNoArmsIndicator_insert u s B _

/-- Explicit scaling from any separately supplied uniform lower bound on the
one-root avoidance probabilities.  The hypothesis is exactly the remaining
probabilistic input; no such bound is manufactured here. -/
theorem pow_one_sub_le_integral_rootedNoArms_of_uniform
    {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (s : Finset (Vertex n)) (q : ℝ) (hq : q ≤ 1)
    (hroot : ∀ u ∈ s, 1 - q ≤
      ∫ ω, rootedNoArmIndicator B u (positiveBoundaryAbsoluteHeight ω)
        ∂positiveBoundaryZeroWindingMeasure n B) :
    (1 - q) ^ s.card ≤
      ∫ ω, rootedNoArmsIndicator s B (positiveBoundaryAbsoluteHeight ω)
        ∂positiveBoundaryZeroWindingMeasure n B := by
  calc
    (1 - q) ^ s.card = ∏ _u ∈ s, (1 - q : ℝ) := by simp
    _ ≤ ∏ u ∈ s, ∫ ω, rootedNoArmIndicator B u
        (positiveBoundaryAbsoluteHeight ω)
        ∂positiveBoundaryZeroWindingMeasure n B := by
      apply Finset.prod_le_prod
      · intro u hu
        exact sub_nonneg.mpr hq
      · intro u hu
        exact hroot u hu
    _ ≤ _ := prod_integral_rootedNoArm_le_integral_rootedNoArms B s

/-- Direct root-probability form of the finite-family bound.  If every
one-root path probability is at most `q`, simultaneous avoidance of all roots
is at least `(1-q)^|s|`.  This is an explicit conditional component-path
estimate, not an asserted estimate on `q` itself. -/
theorem pow_one_sub_le_integral_rootedNoArms_of_arm_le
    {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (s : Finset (Vertex n)) (q : ℝ) (hq : q ≤ 1)
    (harm : ∀ u ∈ s,
      (∫ ω, rootedArmIndicator B u (positiveBoundaryAbsoluteHeight ω)
        ∂positiveBoundaryZeroWindingMeasure n B) ≤ q) :
    (1 - q) ^ s.card ≤
      ∫ ω, rootedNoArmsIndicator s B (positiveBoundaryAbsoluteHeight ω)
        ∂positiveBoundaryZeroWindingMeasure n B := by
  apply pow_one_sub_le_integral_rootedNoArms_of_uniform B s q hq
  intro u hu
  rw [integral_rootedNoArm_eq_one_sub_integral_rootedArm B u]
  have h := harm u hu
  linarith

end
end SquareIce.TorusLimit
