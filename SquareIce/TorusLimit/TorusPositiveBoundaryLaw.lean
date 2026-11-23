import SquareIce.TorusLimit.TorusBoundarySignFibers
import SquareIce.TorusLimit.FiniteExpectation

/-!
# The normalized absolute-height law with positive boundary wiring

Original Lean formalization by Open Math OS swarm member `m4`, Apache-2.0.
Building on the checked sign-fiber equivalence, this file groups all signed
periodic heights satisfying a strict positivity condition on `B` according to
their nonnegative absolute-height profile. The profile multiplicity is exactly
`2^k`, where `k` is the number of positive-support components avoiding `B`.
The same normalized law is proved on actual zero-winding square-ice environments.

This is the finite-torus normalization underlying DCHLRR,
arXiv:1911.00092v2, equation (2.1), with the `B_pos` clause of Proposition 2.2.
Here the other boundary data are unrestricted (`B_sym` is free), and `B` is an
explicit set of torus vertices. No general interval boundary conditions, CBC,
one-site Holley step, or absolute-height FKG inequality is asserted.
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

/-- Strict positivity of a periodic height on an explicit torus boundary set. -/
def PositiveBoundaryCondition {n : ℕ} (B : Set (Vertex n))
    (h : TorusHeight n) : Prop :=
  ∀ u ∈ B, 0 < torusHeightAt h u

/-- Signed torus heights satisfying the positive boundary condition. -/
abbrev PositiveBoundaryHeight (n : ℕ) [NeZero n] (B : Set (Vertex n)) :=
  {h : TorusHeight n // PositiveBoundaryCondition B h}

/-- Nonnegative absolute profiles compatible with the boundary condition. -/
abbrev PositiveBoundaryProfile (n : ℕ) [NeZero n] (B : Set (Vertex n)) :=
  {ξ : NonnegativeTorusHeight n // PositiveBoundaryCondition B ξ.1}

@[simp] lemma torusHeightAt_nonnegativeAbs {n : ℕ}
    (h : TorusHeight n) (u : Vertex n) :
    torusHeightAt (nonnegativeAbs h).1 u = |torusHeightAt h u| := rfl

lemma positiveBoundaryCondition_abs {n : ℕ} {B : Set (Vertex n)}
    {h : TorusHeight n} (hh : PositiveBoundaryCondition B h) :
    PositiveBoundaryCondition B (nonnegativeAbs h).1 := by
  intro u hu
  rw [torusHeightAt_nonnegativeAbs, abs_of_pos (hh u hu)]
  exact hh u hu

/-- The absolute profile attached to a positively wired signed height. -/
def positiveBoundaryProfileOfHeight {n : ℕ} [NeZero n] {B : Set (Vertex n)}
    (h : PositiveBoundaryHeight n B) : PositiveBoundaryProfile n B :=
  ⟨nonnegativeAbs h.1, positiveBoundaryCondition_abs h.2⟩

/-- The signed height viewed in the fiber of its own absolute profile. -/
def positiveBoundaryFiberOfHeight {n : ℕ} [NeZero n] {B : Set (Vertex n)}
    (h : PositiveBoundaryHeight n B) :
    BoundaryHeightFiber (positiveBoundaryProfileOfHeight h).1 B :=
  ⟨⟨h.1, rfl⟩, h.2⟩

/-- At a fixed profile, the ordinary library fiber over the absolute-profile
map is exactly the positively wired sign fiber. -/
def positiveBoundaryFiberEquiv (n : ℕ) [NeZero n] (B : Set (Vertex n))
    (ξ : PositiveBoundaryProfile n B) :
    {h : PositiveBoundaryHeight n B // positiveBoundaryProfileOfHeight h = ξ} ≃
      BoundaryHeightFiber ξ.1 B where
  toFun q :=
    ⟨⟨q.1.1, congrArg (fun z : PositiveBoundaryProfile n B => z.1.1) q.2⟩,
      q.1.2⟩
  invFun h := by
    have hp : positiveBoundaryProfileOfHeight
        (⟨h.1.1, h.2⟩ : PositiveBoundaryHeight n B) = ξ := by
      apply Subtype.ext
      apply Subtype.ext
      exact h.1.2
    exact ⟨(⟨h.1.1, h.2⟩ : PositiveBoundaryHeight n B), hp⟩
  left_inv q := Subtype.ext (Subtype.ext rfl)
  right_inv h := Subtype.ext (Subtype.ext rfl)

/-- Positively wired signed heights are the disjoint union of their exact
absolute-height fibers. -/
def positiveBoundaryHeightEquiv (n : ℕ) [NeZero n] (B : Set (Vertex n)) :
    PositiveBoundaryHeight n B ≃
      (Σ ξ : PositiveBoundaryProfile n B, BoundaryHeightFiber ξ.1 B) :=
  (Equiv.sigmaFiberEquiv (@positiveBoundaryProfileOfHeight n _ B)).symm.trans
    (Equiv.sigmaCongrRight (positiveBoundaryFiberEquiv n B))

noncomputable instance positiveBoundaryHeightFintype (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) : Fintype (PositiveBoundaryHeight n B) :=
  Subtype.fintype _

noncomputable instance positiveBoundaryProfileFintype (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) : Fintype (PositiveBoundaryProfile n B) :=
  Subtype.fintype _

/-- The exact real multiplicity of an absolute profile: `2^k`, with only
components avoiding the positive boundary counted in `k`. -/
def positiveBoundaryWeight {n : ℕ} [NeZero n] {B : Set (Vertex n)}
    (ξ : PositiveBoundaryProfile n B) : ℝ :=
  2 ^ Fintype.card (FreeComponent ξ.1 B)

lemma positiveBoundaryWeight_pos {n : ℕ} [NeZero n] {B : Set (Vertex n)}
    (ξ : PositiveBoundaryProfile n B) : 0 < positiveBoundaryWeight ξ := by
  exact pow_pos (by norm_num) _

/-- The normalization is strictly positive whenever a compatible absolute
profile exists. -/
lemma positiveBoundaryWeight_sum_pos (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryProfile n B)] :
    0 < ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  exact Finset.sum_pos (fun ξ _ => positiveBoundaryWeight_pos ξ) Finset.univ_nonempty

/-- Every general signed observable decomposes into independent signs on the
free components of each compatible absolute profile. -/
theorem sum_positiveBoundaryHeight (n : ℕ) [NeZero n] (B : Set (Vertex n))
    (F : TorusHeight n → ℝ) :
    (∑ h : PositiveBoundaryHeight n B, F h.1) =
      ∑ ξ : PositiveBoundaryProfile n B,
        ∑ τ : FreeComponent ξ.1 B → Bool,
          F (signedTorusHeight ξ.1 (extendBoundarySign τ)) := by
  calc
    (∑ h : PositiveBoundaryHeight n B, F h.1) =
        ∑ q : (Σ ξ : PositiveBoundaryProfile n B, BoundaryHeightFiber ξ.1 B),
          F q.2.1.1 := by
      apply Fintype.sum_equiv (positiveBoundaryHeightEquiv n B)
      intro h
      change F h.1 = F ((positiveBoundaryFiberEquiv n B
        (positiveBoundaryProfileOfHeight h))
          (⟨h, rfl⟩ : {k : PositiveBoundaryHeight n B //
            positiveBoundaryProfileOfHeight k = positiveBoundaryProfileOfHeight h})).1.1
      rfl
    _ = ∑ ξ : PositiveBoundaryProfile n B,
        ∑ h : BoundaryHeightFiber ξ.1 B, F h.1.1 := by
      rw [Fintype.sum_sigma]
    _ = ∑ ξ : PositiveBoundaryProfile n B,
        ∑ τ : FreeComponent ξ.1 B → Bool,
          F (signedTorusHeight ξ.1 (extendBoundarySign τ)) := by
      apply Finset.sum_congr rfl
      intro ξ hξ
      exact sum_boundaryHeightFiber ξ.1 B ξ.2 F

/-- An observable of the absolute height has exactly the `2^k` fiber weight;
all free signs give the same value. -/
theorem sum_positiveBoundary_abs (n : ℕ) [NeZero n] (B : Set (Vertex n))
    (F : NonnegativeTorusHeight n → ℝ) :
    (∑ h : PositiveBoundaryHeight n B, F (nonnegativeAbs h.1)) =
      ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ * F ξ.1 := by
  calc
    (∑ h : PositiveBoundaryHeight n B, F (nonnegativeAbs h.1)) =
        ∑ q : (Σ ξ : PositiveBoundaryProfile n B, BoundaryHeightFiber ξ.1 B),
          F q.1.1 := by
      apply Fintype.sum_equiv (positiveBoundaryHeightEquiv n B)
      intro h
      rfl
    _ = ∑ ξ : PositiveBoundaryProfile n B,
        ∑ _h : BoundaryHeightFiber ξ.1 B, F ξ.1 := by
      rw [Fintype.sum_sigma]
    _ = ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ * F ξ.1 := by
      apply Finset.sum_congr rfl
      intro ξ hξ
      simp [positiveBoundaryWeight, card_boundaryHeightFiber ξ.1 B ξ.2,
        nsmul_eq_mul]

/-- The number of positively wired signed lifts is the sum of the exact fiber
multiplicities. -/
theorem card_positiveBoundaryHeight (n : ℕ) [NeZero n] (B : Set (Vertex n)) :
    Fintype.card (PositiveBoundaryHeight n B) =
      ∑ ξ : PositiveBoundaryProfile n B,
        2 ^ Fintype.card (FreeComponent ξ.1 B) := by
  rw [Fintype.card_congr (positiveBoundaryHeightEquiv n B), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro ξ hξ
  exact card_boundaryHeightFiber ξ.1 B ξ.2

lemma card_positiveBoundaryHeight_cast (n : ℕ) [NeZero n] (B : Set (Vertex n)) :
    (Fintype.card (PositiveBoundaryHeight n B) : ℝ) =
      ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  rw [card_positiveBoundaryHeight]
  simp only [positiveBoundaryWeight, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]

/-- The positive-boundary sector of the actual zero-winding configurations. -/
abbrev PositiveBoundaryZeroWindingEnvironment (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) :=
  {ω : ZeroWindingEnvironment n //
    PositiveBoundaryCondition B (zeroWindingHeight ω)}

noncomputable instance positiveBoundaryZeroWindingFintype (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) : Fintype (PositiveBoundaryZeroWindingEnvironment n B) :=
  Subtype.fintype _

instance positiveBoundaryZeroWindingMeasurableSpace (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) :
    MeasurableSpace (PositiveBoundaryZeroWindingEnvironment n B) := ⊤

instance positiveBoundaryZeroWindingMeasurableSingletonClass (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) :
    MeasurableSingletonClass (PositiveBoundaryZeroWindingEnvironment n B) :=
  ⟨fun _ => trivial⟩

/-- Height reconstruction identifies the environment and height boundary
sectors, including the strict positivity condition. -/
def zeroWindingPositiveBoundaryEquiv (n : ℕ) [NeZero n] (B : Set (Vertex n)) :
    PositiveBoundaryZeroWindingEnvironment n B ≃ PositiveBoundaryHeight n B :=
  (zeroWindingHeightEquiv n).subtypeEquiv (fun _ => Iff.rfl)

/-- The absolute-height observable on an actual positively wired environment. -/
def positiveBoundaryAbsoluteHeight {n : ℕ} [NeZero n] {B : Set (Vertex n)}
    (ω : PositiveBoundaryZeroWindingEnvironment n B) : NonnegativeTorusHeight n :=
  nonnegativeAbs (zeroWindingHeight ω.1)

/-- Compatibility of the actual environment sector implies that the `2^k`
partition function is strictly positive. -/
lemma positiveBoundaryWeight_sum_pos_of_zeroWinding (n : ℕ) [NeZero n]
    (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] :
    0 < ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  let ω := Classical.arbitrary (PositiveBoundaryZeroWindingEnvironment n B)
  let h := zeroWindingPositiveBoundaryEquiv n B ω
  let ξ := (positiveBoundaryHeightEquiv n B h).1
  let _ : Nonempty (PositiveBoundaryProfile n B) := ⟨ξ⟩
  exact positiveBoundaryWeight_sum_pos n B

lemma sum_positiveBoundaryZeroWinding_abs (n : ℕ) [NeZero n] (B : Set (Vertex n))
    (F : NonnegativeTorusHeight n → ℝ) :
    (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        F (positiveBoundaryAbsoluteHeight ω)) =
      ∑ h : PositiveBoundaryHeight n B, F (nonnegativeAbs h.1) := by
  apply Fintype.sum_equiv (zeroWindingPositiveBoundaryEquiv n B)
  intro ω
  rfl

/-- Exact normalized finite-sum law of `|h|` on the actual positively wired
zero-winding square-ice sector. -/
theorem positiveBoundaryZeroWinding_abs_average (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) (F : NonnegativeTorusHeight n → ℝ) :
    (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        F (positiveBoundaryAbsoluteHeight ω)) /
        (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) =
      (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ * F ξ.1) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  rw [sum_positiveBoundaryZeroWinding_abs, sum_positiveBoundary_abs,
    Fintype.card_congr (zeroWindingPositiveBoundaryEquiv n B),
    card_positiveBoundaryHeight_cast]

/-- The conditional uniform law on the positively wired sector. Nonemptiness
is an explicit compatibility hypothesis on `B`, not an additional probabilistic
assumption. -/
noncomputable def positiveBoundaryZeroWindingMeasure (n : ℕ) [NeZero n]
    (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] :
    Measure (PositiveBoundaryZeroWindingEnvironment n B) :=
  (PMF.uniformOfFintype _).toMeasure

instance positiveBoundaryZeroWindingMeasure_isProbability (n : ℕ) [NeZero n]
    (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] :
    IsProbabilityMeasure (positiveBoundaryZeroWindingMeasure n B) := by
  unfold positiveBoundaryZeroWindingMeasure
  infer_instance

/-- The normalized `2^k` law as a genuine integral against the uniform measure
on actual zero-winding environments satisfying the boundary condition. -/
theorem integral_positiveBoundaryZeroWinding_abs (n : ℕ) [NeZero n]
    (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (F : NonnegativeTorusHeight n → ℝ) :
    (∫ ω, F (positiveBoundaryAbsoluteHeight ω)
        ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ * F ξ.1) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  unfold positiveBoundaryZeroWindingMeasure
  rw [integral_uniformPmfMeasure]
  exact positiveBoundaryZeroWinding_abs_average n B F

/-- The weighted numerator for any absolute-height event. -/
def positiveBoundaryEventWeight {n : ℕ} [NeZero n] {B : Set (Vertex n)}
    (A : NonnegativeTorusHeight n → Prop) [DecidablePred A]
    (ξ : PositiveBoundaryProfile n B) : ℝ :=
  if A ξ.1 then positiveBoundaryWeight ξ else 0

/-- Exact event probability under the positively wired zero-winding law. No
monotonicity of `A` is needed for the normalization identity. -/
theorem integral_positiveBoundaryZeroWinding_event (n : ℕ) [NeZero n]
    (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (A : NonnegativeTorusHeight n → Prop) [DecidablePred A] :
    (∫ ω, (if A (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
        ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryEventWeight A ξ) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  rw [integral_positiveBoundaryZeroWinding_abs n B
    (fun ξ => if A ξ then (1 : ℝ) else 0)]
  apply congrArg (fun z : ℝ =>
    z / ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ)
  apply Finset.sum_congr rfl
  intro ξ hξ
  by_cases hA : A ξ.1 <;> simp [positiveBoundaryEventWeight, hA]

/-- With no wired vertices, every zero-winding environment is admissible. -/
instance positiveBoundaryZeroWindingNonempty_empty (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    Nonempty (PositiveBoundaryZeroWindingEnvironment n (∅ : Set (Vertex n))) := by
  let ω := Classical.arbitrary (ZeroWindingEnvironment n)
  exact ⟨⟨ω, by simp [PositiveBoundaryCondition]⟩⟩

end
end SquareIce.TorusLimit
