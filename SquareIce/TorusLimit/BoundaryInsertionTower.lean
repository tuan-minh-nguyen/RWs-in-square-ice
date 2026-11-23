import SquareIce.TorusLimit.BoundaryDoubleWiring

/-!
# Outer absolute-profile transport through positive boundary insertions

On one fixed absolute profile, enlarging the positive boundary restricts the
sign fibre. This module makes the accompanying outer `2^k` reweighting exact:
the new profile weight is the old weight times the old-fibre probability of the
insertion event. Consequently the insertion probabilities multiply along a
chain of three nested boundaries. We also prove the normalized conditional
expectation identity on the actual positively wired zero-winding sector.

These are restriction identities, not a comparison between the outer profile
laws. In particular they do not average the fixed-fibre double-wiring
inequality, align arbitrary absolute profiles, or prove logarithmic variance.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

local instance boundaryInsertionTowerPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false
set_option linter.style.haveILetI false

/-- Forget the additional positivity constraints of a larger boundary on one
fixed absolute-height fibre. -/
def boundaryFiberOfLargerBoundary {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} {B B' : Set (Vertex n)} (hBB : B ⊆ B')
    (h : BoundaryHeightFiber ξ B') : BoundaryHeightFiber ξ B :=
  ⟨h.1, fun u hu => h.2 u (hBB hu)⟩

/-- Forget the additional positivity constraints on an outer absolute
profile, without changing its underlying heights or its component graph. -/
def positiveBoundaryProfileOfLargerBoundary {n : ℕ} [NeZero n]
    {B B' : Set (Vertex n)} (hBB : B ⊆ B')
    (ξ : PositiveBoundaryProfile n B') : PositiveBoundaryProfile n B :=
  ⟨ξ.1, fun u hu => ξ.2 u (hBB hu)⟩

/-- Profiles compatible with the larger boundary are exactly the compatible
subtype of old profiles; the underlying absolute height is unchanged. -/
def positiveBoundaryProfileInsertionEquiv {n : ℕ} [NeZero n]
    {B B' : Set (Vertex n)} (hBB : B ⊆ B') :
    PositiveBoundaryProfile n B' ≃
      {ξ : PositiveBoundaryProfile n B // PositiveBoundaryCondition B' ξ.1.1} where
  toFun ξ := ⟨positiveBoundaryProfileOfLargerBoundary hBB ξ, ξ.2⟩
  invFun ξ := ⟨ξ.1.1, ξ.2⟩
  left_inv _ξ := Subtype.ext rfl
  right_inv _ξ := Subtype.ext (Subtype.ext rfl)

/-- Probability, under the old fixed-profile sign law, of all the additional
positivity constraints imposed by `B'`. -/
noncomputable def boundaryInsertionProbability {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B B' : Set (Vertex n)) : ℝ :=
  boundaryFiberAverage ξ B (fun h =>
    if PositiveBoundaryCondition B' h.1.1 then (1 : ℝ) else 0)

/-- The new fibre is exactly the insertion-event subtype of the old fibre. -/
def boundaryFiberInsertionEquiv {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} {B B' : Set (Vertex n)} (hBB : B ⊆ B') :
    BoundaryHeightFiber ξ B' ≃
      {h : BoundaryHeightFiber ξ B // PositiveBoundaryCondition B' h.1.1} where
  toFun h := ⟨boundaryFiberOfLargerBoundary hBB h, h.2⟩
  invFun h := ⟨h.1.1, h.2⟩
  left_inv _h := Subtype.ext rfl
  right_inv _h := Subtype.ext (Subtype.ext rfl)

/-- Finite-sum restriction on a common absolute profile. -/
theorem sum_boundaryFiber_ofLargerBoundary {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} {B B' : Set (Vertex n)} (hBB : B ⊆ B')
    (F : TorusHeight n → ℝ) :
    (∑ h : BoundaryHeightFiber ξ B', F h.1.1) =
      ∑ h : BoundaryHeightFiber ξ B,
        if PositiveBoundaryCondition B' h.1.1 then F h.1.1 else 0 := by
  calc
    (∑ h : BoundaryHeightFiber ξ B', F h.1.1) =
        ∑ h : {h : BoundaryHeightFiber ξ B //
          PositiveBoundaryCondition B' h.1.1}, F h.1.1.1 := by
      apply Fintype.sum_equiv (boundaryFiberInsertionEquiv hBB)
      intro h
      rfl
    _ = ∑ h ∈ Finset.univ.filter (fun h : BoundaryHeightFiber ξ B =>
          PositiveBoundaryCondition B' h.1.1), F h.1.1 := by
      symm
      apply Finset.sum_subtype
      intro h
      simp
    _ = _ := by rw [Finset.sum_filter]

/-- The ordinary profile weight is the real cardinality of its sign fibre. -/
lemma positiveBoundaryWeight_eq_card_fiber {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (ξ : PositiveBoundaryProfile n B) :
    positiveBoundaryWeight ξ = (Fintype.card (BoundaryHeightFiber ξ.1 B) : ℝ) := by
  simp [positiveBoundaryWeight, card_boundaryHeightFiber ξ.1 B ξ.2]

/-- The old-fibre insertion probability is the ratio of the new and old fibre
cardinalities. -/
theorem boundaryInsertionProbability_eq_card_div {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} {B B' : Set (Vertex n)} (hBB : B ⊆ B') :
    boundaryInsertionProbability ξ B B' =
      (Fintype.card (BoundaryHeightFiber ξ B') : ℝ) /
        Fintype.card (BoundaryHeightFiber ξ B) := by
  unfold boundaryInsertionProbability boundaryFiberAverage
  rw [Fintype.expect_eq_sum_div_card,
    ← sum_boundaryFiber_ofLargerBoundary hBB (fun _ => (1 : ℝ))]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Conditioning a fixed absolute fibre on the insertion event gives exactly
the uniform law on the larger-boundary fibre. -/
theorem boundaryFiberAverage_ofLargerBoundary {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} {B B' : Set (Vertex n)} (hBB : B ⊆ B')
    (hB' : ∀ u ∈ B', 0 < torusHeightAt ξ.1 u) (F : TorusHeight n → ℝ) :
    boundaryFiberAverage ξ B' (fun h => F h.1.1) =
      (boundaryFiberAverage ξ B (fun h =>
        if PositiveBoundaryCondition B' h.1.1 then F h.1.1 else 0)) /
        boundaryInsertionProbability ξ B B' := by
  let q : BoundaryHeightFiber ξ B' := boundaryFiberOfSign ξ B' hB' (fun _ => false)
  letI : Nonempty (BoundaryHeightFiber ξ B') := ⟨q⟩
  letI : Nonempty (BoundaryHeightFiber ξ B) :=
    ⟨boundaryFiberOfLargerBoundary hBB q⟩
  unfold boundaryFiberAverage
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    ← sum_boundaryFiber_ofLargerBoundary hBB F,
    boundaryInsertionProbability_eq_card_div hBB]
  have hn : (Fintype.card (BoundaryHeightFiber ξ B') : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (BoundaryHeightFiber ξ B') ≠ 0)
  have ho : (Fintype.card (BoundaryHeightFiber ξ B) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (BoundaryHeightFiber ξ B) ≠ 0)
  field_simp

/-- **Exact outer-profile reweighting.** On a common absolute profile, the
new `2^k` weight is the old weight times the literal insertion probability.
The free-component geometries on the two sides are recomputed, not identified. -/
theorem positiveBoundaryWeight_eq_mul_boundaryInsertionProbability {n : ℕ} [NeZero n]
    {B B' : Set (Vertex n)} (hBB : B ⊆ B')
    (ξ : PositiveBoundaryProfile n B') :
    positiveBoundaryWeight ξ =
      positiveBoundaryWeight (positiveBoundaryProfileOfLargerBoundary hBB ξ) *
        boundaryInsertionProbability ξ.1 B B' := by
  rw [positiveBoundaryWeight_eq_card_fiber, positiveBoundaryWeight_eq_card_fiber,
    boundaryInsertionProbability_eq_card_div hBB]
  let q : BoundaryHeightFiber ξ.1 B' :=
    boundaryFiberOfSign ξ.1 B' ξ.2 (fun _ => false)
  letI : Nonempty (BoundaryHeightFiber ξ.1 B') := ⟨q⟩
  letI : Nonempty (BoundaryHeightFiber ξ.1 B) :=
    ⟨boundaryFiberOfLargerBoundary hBB q⟩
  have hc : (Fintype.card (BoundaryHeightFiber
      (positiveBoundaryProfileOfLargerBoundary hBB ξ).1 B) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (BoundaryHeightFiber ξ.1 B) ≠ 0)
  field_simp
  exact congrArg (fun k : ℕ => (k : ℝ))
    (Fintype.card_congr (Equiv.refl (BoundaryHeightFiber ξ.1 B)))

/-- **Two-insertion tower.** Along nested boundaries, the fixed-profile
insertion probabilities multiply. Each factor uses exactly the intermediate
free-component geometry. -/
theorem boundaryInsertionProbability_mul_tower {n : ℕ} [NeZero n]
    {B₀ B₁ B₂ : Set (Vertex n)} (h₀₁ : B₀ ⊆ B₁) (h₁₂ : B₁ ⊆ B₂)
    (ξ : PositiveBoundaryProfile n B₂) :
    boundaryInsertionProbability ξ.1 B₀ B₂ =
      boundaryInsertionProbability ξ.1 B₀ B₁ *
        boundaryInsertionProbability ξ.1 B₁ B₂ := by
  let ξ₁ := positiveBoundaryProfileOfLargerBoundary h₁₂ ξ
  let ξ₀ := positiveBoundaryProfileOfLargerBoundary (h₀₁.trans h₁₂) ξ
  have h02 := positiveBoundaryWeight_eq_mul_boundaryInsertionProbability
    (h₀₁.trans h₁₂) ξ
  have h01 := positiveBoundaryWeight_eq_mul_boundaryInsertionProbability h₀₁ ξ₁
  have h12 := positiveBoundaryWeight_eq_mul_boundaryInsertionProbability h₁₂ ξ
  change positiveBoundaryWeight ξ₁ = positiveBoundaryWeight ξ₀ *
    boundaryInsertionProbability ξ.1 B₀ B₁ at h01
  have hw : positiveBoundaryWeight ξ₀ ≠ 0 := ne_of_gt (positiveBoundaryWeight_pos ξ₀)
  apply mul_left_cancel₀ hw
  calc
    positiveBoundaryWeight ξ₀ * boundaryInsertionProbability ξ.1 B₀ B₂ =
        positiveBoundaryWeight ξ := h02.symm
    _ = positiveBoundaryWeight ξ₁ * boundaryInsertionProbability ξ.1 B₁ B₂ := h12
    _ = (positiveBoundaryWeight ξ₀ * boundaryInsertionProbability ξ.1 B₀ B₁) *
        boundaryInsertionProbability ξ.1 B₁ B₂ := by rw [h01]
    _ = positiveBoundaryWeight ξ₀ *
        (boundaryInsertionProbability ξ.1 B₀ B₁ *
          boundaryInsertionProbability ξ.1 B₁ B₂) := by ring

/-- **Outer weighted-sum transport.**  A weighted observable over all profiles
compatible with `B'` is the sum over old profiles of their old weight times
the insertion probability.  Old profiles incompatible with `B'` contribute
zero; no identification of new and old free-component counts is used. -/
theorem sum_positiveBoundaryProfileWeight_ofLargerBoundary {n : ℕ} [NeZero n]
    {B B' : Set (Vertex n)} (hBB : B ⊆ B') (F : NonnegativeTorusHeight n → ℝ) :
    (∑ ξ : PositiveBoundaryProfile n B', positiveBoundaryWeight ξ * F ξ.1) =
      ∑ ξ : PositiveBoundaryProfile n B,
        if PositiveBoundaryCondition B' ξ.1.1 then
          (positiveBoundaryWeight ξ * boundaryInsertionProbability ξ.1 B B') * F ξ.1
        else 0 := by
  calc
    (∑ ξ : PositiveBoundaryProfile n B', positiveBoundaryWeight ξ * F ξ.1) =
        ∑ ξ : {ξ : PositiveBoundaryProfile n B //
          PositiveBoundaryCondition B' ξ.1.1},
          positiveBoundaryWeight (⟨ξ.1.1, ξ.2⟩ : PositiveBoundaryProfile n B') *
            F ξ.1.1 := by
      apply Fintype.sum_equiv (positiveBoundaryProfileInsertionEquiv hBB)
      intro ξ
      rfl
    _ = ∑ ξ : {ξ : PositiveBoundaryProfile n B //
          PositiveBoundaryCondition B' ξ.1.1},
          (positiveBoundaryWeight ξ.1 * boundaryInsertionProbability ξ.1.1 B B') *
            F ξ.1.1 := by
      apply Finset.sum_congr rfl
      intro ξ _hξ
      have hw := positiveBoundaryWeight_eq_mul_boundaryInsertionProbability hBB
        (⟨ξ.1.1, ξ.2⟩ : PositiveBoundaryProfile n B')
      change positiveBoundaryWeight (⟨ξ.1.1, ξ.2⟩ : PositiveBoundaryProfile n B') =
        positiveBoundaryWeight ξ.1 * boundaryInsertionProbability ξ.1.1 B B' at hw
      rw [hw]
    _ = ∑ ξ ∈ Finset.univ.filter (fun ξ : PositiveBoundaryProfile n B =>
          PositiveBoundaryCondition B' ξ.1.1),
          (positiveBoundaryWeight ξ * boundaryInsertionProbability ξ.1 B B') * F ξ.1 := by
      symm
      apply Finset.sum_subtype
      intro ξ
      simp
    _ = _ := by rw [Finset.sum_filter]

/-- Forget additional positive boundary constraints on an actual
zero-winding square-ice environment. -/
def positiveBoundaryZeroWindingOfLargerBoundary {n : ℕ} [NeZero n]
    {B B' : Set (Vertex n)} (hBB : B ⊆ B')
    (ω : PositiveBoundaryZeroWindingEnvironment n B') :
    PositiveBoundaryZeroWindingEnvironment n B :=
  ⟨ω.1, fun u hu => ω.2 u (hBB hu)⟩

/-- The larger positive-boundary environment sector is the insertion-event
subtype of the old sector. -/
def positiveBoundaryZeroWindingInsertionEquiv (n : ℕ) [NeZero n]
    {B B' : Set (Vertex n)} (hBB : B ⊆ B') :
    PositiveBoundaryZeroWindingEnvironment n B' ≃
      {ω : PositiveBoundaryZeroWindingEnvironment n B //
        PositiveBoundaryCondition B' (zeroWindingHeight ω.1)} where
  toFun ω := ⟨positiveBoundaryZeroWindingOfLargerBoundary hBB ω, ω.2⟩
  invFun ω := ⟨ω.1.1, ω.2⟩
  left_inv _ω := Subtype.ext rfl
  right_inv _ω := Subtype.ext (Subtype.ext rfl)

/-- Finite-sum restriction for actual zero-winding square-ice configurations. -/
theorem sum_positiveBoundaryZeroWinding_ofLargerBoundary (n : ℕ) [NeZero n]
    {B B' : Set (Vertex n)} (hBB : B ⊆ B') (F : TorusHeight n → ℝ) :
    (∑ ω : PositiveBoundaryZeroWindingEnvironment n B',
        F (zeroWindingHeight ω.1)) =
      ∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        if PositiveBoundaryCondition B' (zeroWindingHeight ω.1) then
          F (zeroWindingHeight ω.1) else 0 := by
  calc
    (∑ ω : PositiveBoundaryZeroWindingEnvironment n B',
        F (zeroWindingHeight ω.1)) =
        ∑ ω : {ω : PositiveBoundaryZeroWindingEnvironment n B //
          PositiveBoundaryCondition B' (zeroWindingHeight ω.1)},
            F (zeroWindingHeight ω.1.1) := by
      apply Fintype.sum_equiv (positiveBoundaryZeroWindingInsertionEquiv n hBB)
      intro ω
      rfl
    _ = ∑ ω ∈ Finset.univ.filter
          (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
            PositiveBoundaryCondition B' (zeroWindingHeight ω.1)),
          F (zeroWindingHeight ω.1) := by
      symm
      apply Finset.sum_subtype
      intro ω
      simp
    _ = _ := by rw [Finset.sum_filter]

/-- The old native-sector probability of the larger-boundary event is exactly
the ratio of the two environment-sector cardinalities. -/
theorem integral_positiveBoundaryZeroWinding_insertionProbability (n : ℕ) [NeZero n]
    {B B' : Set (Vertex n)} (hBB : B ⊆ B')
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B')] :
    letI : Nonempty (PositiveBoundaryZeroWindingEnvironment n B) :=
      ⟨positiveBoundaryZeroWindingOfLargerBoundary hBB
        (Classical.arbitrary (PositiveBoundaryZeroWindingEnvironment n B'))⟩
    (∫ ω, (if PositiveBoundaryCondition B' (zeroWindingHeight ω.1) then
        (1 : ℝ) else 0) ∂positiveBoundaryZeroWindingMeasure n B) =
      (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B') : ℝ) /
        Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) := by
  let ω := Classical.arbitrary (PositiveBoundaryZeroWindingEnvironment n B')
  letI : Nonempty (PositiveBoundaryZeroWindingEnvironment n B) :=
    ⟨positiveBoundaryZeroWindingOfLargerBoundary hBB ω⟩
  unfold positiveBoundaryZeroWindingMeasure
  rw [integral_uniformPmfMeasure,
    ← sum_positiveBoundaryZeroWinding_ofLargerBoundary n hBB (fun _ => (1 : ℝ))]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- **Native-sector conditioning across a boundary insertion.**  The larger
wired uniform law is the old zero-winding law conditioned on the literal extra
positivity event.  Nonemptiness of the new sector is an explicit premise; the
old-sector nonemptiness and nonzero event probability are proved from it. -/
theorem integral_positiveBoundaryZeroWinding_ofLargerBoundary (n : ℕ) [NeZero n]
    {B B' : Set (Vertex n)} (hBB : B ⊆ B')
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B')]
    (F : TorusHeight n → ℝ) :
    letI : Nonempty (PositiveBoundaryZeroWindingEnvironment n B) :=
      ⟨positiveBoundaryZeroWindingOfLargerBoundary hBB
        (Classical.arbitrary (PositiveBoundaryZeroWindingEnvironment n B'))⟩
    (∫ ω, F (zeroWindingHeight ω.1) ∂positiveBoundaryZeroWindingMeasure n B') =
      (∫ ω, (if PositiveBoundaryCondition B' (zeroWindingHeight ω.1) then
          F (zeroWindingHeight ω.1) else 0)
        ∂positiveBoundaryZeroWindingMeasure n B) /
      (∫ ω, (if PositiveBoundaryCondition B' (zeroWindingHeight ω.1) then
          (1 : ℝ) else 0) ∂positiveBoundaryZeroWindingMeasure n B) := by
  let ω := Classical.arbitrary (PositiveBoundaryZeroWindingEnvironment n B')
  letI : Nonempty (PositiveBoundaryZeroWindingEnvironment n B) :=
    ⟨positiveBoundaryZeroWindingOfLargerBoundary hBB ω⟩
  unfold positiveBoundaryZeroWindingMeasure
  rw [integral_uniformPmfMeasure, integral_uniformPmfMeasure, integral_uniformPmfMeasure,
    ← sum_positiveBoundaryZeroWinding_ofLargerBoundary n hBB F,
    ← sum_positiveBoundaryZeroWinding_ofLargerBoundary n hBB (fun _ => (1 : ℝ))]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hn : (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B') : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero :
      Fintype.card (PositiveBoundaryZeroWindingEnvironment n B') ≠ 0)
  have ho : (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero :
      Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) ≠ 0)
  field_simp

end
end SquareIce.TorusLimit
