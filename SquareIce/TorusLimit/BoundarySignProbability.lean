import SquareIce.TorusLimit.TorusPositiveBoundaryLaw
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Exact sign-cylinder probabilities after positive boundary wiring

Fix a nonnegative torus height `ξ` and condition the signed height to have
absolute value `ξ` and to be strictly positive on `B`.  The existing boundary
sign-fiber equivalence gives the uniform product law on the components which
avoid `B`.  This file computes the resulting probabilities of finite positive
sign cylinders and proves that adding positive boundary wiring increases every
such probability.  The free-component set is part of every formula.

This is a conditional sign comparison used in the one-site analysis of
DCHLRR Proposition 2.2.  It is not the full absolute-height CBC or FKG theorem:
the merging of neighbouring components after inserting a vertex is not proved
here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false

/-- Restricting a Boolean sign vector to the complement of a finset is
 equivalent to prescribing `true` at every point of the finset. -/
def boolTrueOnEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    {τ : ι → Bool // ∀ i ∈ S, τ i = true} ≃ (↥(Sᶜ) → Bool) where
  toFun τ i := τ.1 i.1
  invFun ρ := ⟨fun i => if hi : i ∈ S then true else
      ρ ⟨i, Finset.mem_compl.mpr hi⟩, by
    intro i hi
    simp [hi]⟩
  left_inv τ := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · simp [hi, τ.2 i hi]
    · simp [hi]
  right_inv ρ := by
    funext i
    have hi : i.1 ∉ S := Finset.mem_compl.mp i.2
    simp [hi]

/-- Number of Boolean vectors which are positive on a prescribed finset. -/
theorem card_boolTrueOn {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    Fintype.card {τ : ι → Bool // ∀ i ∈ S, τ i = true} = 2 ^ Sᶜ.card := by
  rw [Fintype.card_congr (boolTrueOnEquiv S), Fintype.card_fun, Fintype.card_bool]
  simp only [Fintype.card_coe]

/-- The unnormalized probability mass of a positive Boolean cylinder. -/
theorem sum_bool_trueOn {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    (∑ τ : ι → Bool, if (∀ i ∈ S, τ i = true) then (1 : ℝ) else 0) =
      (2 : ℝ) ^ Sᶜ.card := by
  calc
    (∑ τ : ι → Bool, if (∀ i ∈ S, τ i = true) then (1 : ℝ) else 0) =
        (Fintype.card {τ : ι → Bool // ∀ i ∈ S, τ i = true} : ℝ) := by
      rw [Fintype.card_subtype]
      simpa using (Finset.sum_boole (R := ℝ)
        (fun τ : ι → Bool => ∀ i ∈ S, τ i = true) Finset.univ)
    _ = (2 : ℝ) ^ Sᶜ.card := by rw [card_boolTrueOn, Nat.cast_pow, Nat.cast_ofNat]

/-- Under the uniform Boolean product law, `r` distinct coordinates are
simultaneously positive with probability `2⁻ʳ`. -/
theorem bool_trueOn_average {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    (∑ τ : ι → Bool, if (∀ i ∈ S, τ i = true) then (1 : ℝ) else 0) /
        (2 : ℝ) ^ Fintype.card ι = ((2 : ℝ) ^ S.card)⁻¹ := by
  rw [sum_bool_trueOn]
  have hc := Finset.card_compl_add_card S
  have hpow : (2 : ℝ) ^ Fintype.card ι = (2 : ℝ) ^ Sᶜ.card * (2 : ℝ) ^ S.card := by
    rw [← hc, pow_add]
  rw [hpow]
  have hc0 : (2 : ℝ) ^ Sᶜ.card ≠ 0 := by positivity
  have hs0 : (2 : ℝ) ^ S.card ≠ 0 := by positivity
  field_simp

/-- Uniform expectation on one exact positively wired absolute-height fiber. -/
noncomputable def boundaryFiberAverage {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (F : BoundaryHeightFiber ξ B → ℝ) : ℝ :=
  𝔼 h : BoundaryHeightFiber ξ B, F h

/-- Conditional on the absolute profile, the normalized fiber law is exactly
the uniform product law of the free component signs. -/
theorem boundaryFiberAverage_eq_signAverage {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (F : BoundaryHeightFiber ξ B → ℝ) :
    boundaryFiberAverage ξ B F =
      (∑ τ : FreeComponent ξ B → Bool, F (boundaryFiberOfSign ξ B hB τ)) /
        (2 : ℝ) ^ Fintype.card (FreeComponent ξ B) := by
  have hsum : (∑ h : BoundaryHeightFiber ξ B, F h) =
      ∑ τ : FreeComponent ξ B → Bool, F (boundaryFiberOfSign ξ B hB τ) := by
    apply Fintype.sum_equiv (boundaryHeightFiberEquiv ξ B hB)
    intro h
    exact congrArg F ((boundaryHeightFiberEquiv ξ B hB).left_inv h).symm
  unfold boundaryFiberAverage
  rw [Fintype.expect_eq_sum_div_card, hsum, card_boundaryHeightFiber ξ B hB]
  simp

/-- The selected free components contained in a set of positive components. -/
def freeComponentsIn {n : ℕ} [NeZero n] (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (S : Finset (PositiveComponent ξ)) : Finset (FreeComponent ξ B) :=
  Finset.univ.filter fun c => c.1 ∈ S

/-- On a fixed profile, positivity on a set of components is equivalent to
positivity precisely on its free part; every boundary-wired part is automatic. -/
lemma extendBoundarySign_trueOn_iff {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (S : Finset (PositiveComponent ξ)) (τ : FreeComponent ξ B → Bool) :
    (∀ c ∈ S, extendBoundarySign τ c = true) ↔
      ∀ c ∈ freeComponentsIn ξ B S, τ c = true := by
  constructor
  · intro h c hc
    calc
      τ c = extendBoundarySign τ c.1 := (extendBoundarySign_of_free τ c).symm
      _ = true := h c.1 (Finset.mem_filter.mp hc).2
  · intro h c hcS
    by_cases hc : ComponentTouches ξ B c
    · exact extendBoundarySign_of_touches τ hc
    · let c' : FreeComponent ξ B := ⟨c, hc⟩
      have hc' : c' ∈ freeComponentsIn ξ B S := by
        simp [freeComponentsIn, c', hcS]
      calc
        extendBoundarySign τ c = extendBoundarySign τ c'.1 := rfl
        _ = τ c' := extendBoundarySign_of_free τ c'
        _ = true := h c' hc'

/-- Exact probability of a finite positive component-sign cylinder after
conditioning on `|h| = ξ` and on positivity on `B`. -/
theorem boundaryPositiveCylinderAverage_eq {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (S : Finset (PositiveComponent ξ)) :
    boundaryFiberAverage ξ B (fun h =>
        if (∀ c ∈ S, fiberSign h.1 c = true) then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ (freeComponentsIn ξ B S).card)⁻¹ := by
  rw [boundaryFiberAverage_eq_signAverage ξ B hB]
  have hsign (τ : FreeComponent ξ B → Bool) :
      fiberSign (boundaryFiberOfSign ξ B hB τ).1 = extendBoundarySign τ := by
    exact fiberSign_fiberOfSign ξ (extendBoundarySign τ)
  simp_rw [hsign]
  have hevent (τ : FreeComponent ξ B → Bool) :
      ((∀ c ∈ S, extendBoundarySign τ c = true) ↔
        ∀ c ∈ freeComponentsIn ξ B S, τ c = true) :=
    extendBoundarySign_trueOn_iff ξ B S τ
  simp_rw [hevent]
  exact bool_trueOn_average (freeComponentsIn ξ B S)

/-- Positive boundary wiring is monotone: components avoiding a larger wired
set also avoid the smaller one. -/
lemma ComponentTouches.mono {n : ℕ} {ξ : NonnegativeTorusHeight n}
    {B B' : Set (Vertex n)} (hBB' : B ⊆ B') {c : PositiveComponent ξ}
    (hc : ComponentTouches ξ B c) : ComponentTouches ξ B' c := by
  obtain ⟨u, hu, huc⟩ := hc
  exact ⟨u, hBB' hu, huc⟩

/-- The canonical embedding of components free for a larger wired set into
those free for a smaller one. -/
def freeComponentOfLargerBoundary {n : ℕ} {ξ : NonnegativeTorusHeight n}
    {B B' : Set (Vertex n)} (hBB' : B ⊆ B')
    (c : FreeComponent ξ B') : FreeComponent ξ B :=
  ⟨c.1, fun hc => c.2 (ComponentTouches.mono hBB' hc)⟩

/-- Adding positive boundary wiring cannot increase the number of free
components in any fixed collection. -/
lemma card_freeComponentsIn_le_of_subset {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) {B B' : Set (Vertex n)} (hBB' : B ⊆ B')
    (S : Finset (PositiveComponent ξ)) :
    (freeComponentsIn ξ B' S).card ≤ (freeComponentsIn ξ B S).card := by
  classical
  apply Finset.card_le_card_of_injOn (freeComponentOfLargerBoundary hBB')
  · intro c hc
    simp only [Finset.mem_coe, freeComponentsIn, Finset.mem_filter,
      Finset.mem_univ, true_and, freeComponentOfLargerBoundary] at hc ⊢
    exact hc
  · intro a _ha b _hb hab
    apply Subtype.ext
    exact congrArg (fun c : FreeComponent ξ B => c.1) hab

/-- **Wiring comparison for actual conditional sign laws.** Increasing the
positively wired boundary increases the probability that every component in a
fixed finite collection has positive sign.  The absolute profile `ξ` is fixed,
so no signed independence beyond the proved sign-fiber equivalence is assumed. -/
theorem boundaryPositiveCylinderAverage_mono_of_subset {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) {B B' : Set (Vertex n)} (hBB' : B ⊆ B')
    (hB' : ∀ u ∈ B', 0 < torusHeightAt ξ.1 u)
    (S : Finset (PositiveComponent ξ)) :
    boundaryFiberAverage ξ B (fun h =>
        if (∀ c ∈ S, fiberSign h.1 c = true) then (1 : ℝ) else 0) ≤
      boundaryFiberAverage ξ B' (fun h =>
        if (∀ c ∈ S, fiberSign h.1 c = true) then (1 : ℝ) else 0) := by
  have hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u := fun u hu => hB' u (hBB' hu)
  rw [boundaryPositiveCylinderAverage_eq ξ B hB S,
    boundaryPositiveCylinderAverage_eq ξ B' hB' S]
  have hc := card_freeComponentsIn_le_of_subset ξ hBB' S
  have hp : (2 : ℝ) ^ (freeComponentsIn ξ B' S).card ≤
      (2 : ℝ) ^ (freeComponentsIn ξ B S).card := by
    exact pow_le_pow_right₀ (by norm_num) hc
  have hp0 : (0 : ℝ) < (2 : ℝ) ^ (freeComponentsIn ξ B S).card := by positivity
  exact (inv_le_inv₀ hp0 (by positivity)).2 hp

/-- Uniform expectation on the entire positively wired signed-height sector. -/
noncomputable def positiveBoundaryHeightAverage {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (F : PositiveBoundaryHeight n B → ℝ) : ℝ :=
  𝔼 h : PositiveBoundaryHeight n B, F h

/-- **Exact fiber-tower law.** The uniform positively wired signed law is the
`2^k`-weighted mixture over absolute profiles (`B_sym` data) of the uniform
free-sign laws on their fibers.  This transports the conditional formula above
to arbitrary observables on the actual signed sector. -/
theorem positiveBoundaryHeightAverage_eq_fiber_tower {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (F : TorusHeight n → ℝ) :
    positiveBoundaryHeightAverage B (fun h => F h.1) =
      (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ *
        boundaryFiberAverage ξ.1 B (fun q => F q.1.1)) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  have hfiber (ξ : PositiveBoundaryProfile n B) :
      boundaryFiberAverage ξ.1 B (fun q => F q.1.1) =
        (∑ τ : FreeComponent ξ.1 B → Bool,
          F (signedTorusHeight ξ.1 (extendBoundarySign τ))) /
          positiveBoundaryWeight ξ := by
    rw [boundaryFiberAverage_eq_signAverage ξ.1 B ξ.2]
    rfl
  unfold positiveBoundaryHeightAverage
  rw [Fintype.expect_eq_sum_div_card, sum_positiveBoundaryHeight,
    card_positiveBoundaryHeight_cast]
  apply congrArg (fun z : ℝ => z /
    ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ)
  apply Finset.sum_congr rfl
  intro ξ _hξ
  rw [hfiber, ← mul_div_assoc]
  exact (mul_div_cancel_left₀ _ (ne_of_gt (positiveBoundaryWeight_pos ξ))).symm

/-- Only the selected free components are counted, so conditioning does not
increase their number beyond the original collection. -/
lemma card_freeComponentsIn_le {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (S : Finset (PositiveComponent ξ)) :
    (freeComponentsIn ξ B S).card ≤ S.card := by
  apply Finset.card_le_card_of_injOn (fun c : FreeComponent ξ B => c.1)
  · intro c hc
    simp only [Finset.mem_coe, freeComponentsIn, Finset.mem_filter,
      Finset.mem_univ, true_and] at hc ⊢
    exact hc
  · intro a _ha b _hb hab
    exact Subtype.ext hab

/-- Uniformly in the positive boundary wiring, a positive cylinder on `r`
selected components has conditional probability at least `2⁻ʳ`. -/
theorem boundaryPositiveCylinderAverage_lower_bound {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (S : Finset (PositiveComponent ξ)) :
    ((2 : ℝ) ^ S.card)⁻¹ ≤
      boundaryFiberAverage ξ B (fun h =>
        if (∀ c ∈ S, fiberSign h.1 c = true) then (1 : ℝ) else 0) := by
  rw [boundaryPositiveCylinderAverage_eq ξ B hB S]
  have hc := card_freeComponentsIn_le ξ B S
  have hp : (2 : ℝ) ^ (freeComponentsIn ξ B S).card ≤ (2 : ℝ) ^ S.card := by
    exact pow_le_pow_right₀ (by norm_num) hc
  exact (inv_le_inv₀ (by positivity : (0 : ℝ) < 2 ^ S.card)
    (by positivity : (0 : ℝ) < 2 ^ (freeComponentsIn ξ B S).card)).2 hp

lemma freeComponentsIn_singleton_eq_empty_of_touches {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n)) {c : PositiveComponent ξ}
    (hc : ComponentTouches ξ B c) :
    freeComponentsIn ξ B {c} = ∅ := by
  ext d
  simp only [freeComponentsIn, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, Finset.notMem_empty, iff_false]
  intro hdc
  apply d.2
  rwa [hdc]

lemma freeComponentsIn_singleton_eq_singleton_of_free {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n)) {c : PositiveComponent ξ}
    (hc : ¬ ComponentTouches ξ B c) :
    freeComponentsIn ξ B {c} = {⟨c, hc⟩} := by
  ext d
  simp only [freeComponentsIn, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro hdc
    exact Subtype.ext hdc
  · intro hdc
    exact congrArg Subtype.val hdc

/-- A component meeting the positive boundary is forced positive in every lift. -/
theorem boundaryPositiveSingletonAverage_eq_one_of_touches {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) {c : PositiveComponent ξ}
    (hc : ComponentTouches ξ B c) :
    boundaryFiberAverage ξ B (fun h =>
        if fiberSign h.1 c = true then (1 : ℝ) else 0) = 1 := by
  have heq := boundaryPositiveCylinderAverage_eq ξ B hB {c}
  simp only [Finset.mem_singleton, forall_eq] at heq
  rw [heq, freeComponentsIn_singleton_eq_empty_of_touches ξ B hc]
  norm_num

/-- A component avoiding the positive boundary is positive with conditional
probability exactly one half. -/
theorem boundaryPositiveSingletonAverage_eq_inv_two_of_free {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) {c : PositiveComponent ξ}
    (hc : ¬ ComponentTouches ξ B c) :
    boundaryFiberAverage ξ B (fun h =>
        if fiberSign h.1 c = true then (1 : ℝ) else 0) = (2 : ℝ)⁻¹ := by
  have heq := boundaryPositiveCylinderAverage_eq ξ B hB {c}
  simp only [Finset.mem_singleton, forall_eq] at heq
  rw [heq, freeComponentsIn_singleton_eq_singleton_of_free ξ B hc]
  norm_num

end

end SquareIce.TorusLimit
