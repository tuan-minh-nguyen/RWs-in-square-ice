import SquareIce.TorusLimit.AbsoluteProfileCouplingInduction
import SquareIce.TorusLimit.WeightedAbsoluteHeightLocalLaw

/-!
# Square-ice instantiation of the conditional-weight induction

The finite law below is the normalized literal `2^k` law on
`PositiveBoundaryProfile n B`.  Its one-site fibers retain the actual profile
weights and therefore the changing rooted-component counts.  This module does
not say that the remaining local ordered coupling exists, and does not turn
the strict-positive torus wiring into general `B_pos`/`B_sym` data.
-/

open scoped BigOperators ENNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume
open PositiveFiniteLaw

noncomputable section

local instance absoluteProfileSquareIceInterfacePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Normalizing a positive total mass gives a `PositiveFiniteLaw`. -/
def positiveBoundaryFiniteLaw (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryProfile n B)] :
    PositiveFiniteLaw (PositiveBoundaryProfile n B) where
  weight ξ := positiveBoundaryWeight ξ /
    (∑ η : PositiveBoundaryProfile n B, positiveBoundaryWeight η)
  weight_pos ξ := div_pos (positiveBoundaryWeight_pos ξ)
    (positiveBoundaryWeight_sum_pos n B)
  sum_weight := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (positiveBoundaryWeight_sum_pos n B))

/-- The literal agreement-off-`v` relation on admissible absolute profiles. -/
def PositiveProfileSameOutside {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (v : Vertex n)
    (ξ η : PositiveBoundaryProfile n B) : Prop :=
  ∀ u : Vertex n, u ≠ v →
    torusHeightAt ξ.1.1 u = torusHeightAt η.1.1 u

lemma positiveProfileSameOutside_refl {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (v : Vertex n) (ξ : PositiveBoundaryProfile n B) :
    PositiveProfileSameOutside v ξ ξ := fun _ _ => rfl

lemma positiveProfileSameOutside_symm {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} {v : Vertex n} {ξ η : PositiveBoundaryProfile n B}
    (h : PositiveProfileSameOutside v ξ η) :
    PositiveProfileSameOutside v η ξ := fun u hu => (h u hu).symm

lemma positiveProfileSameOutside_trans {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} {v : Vertex n}
    {ξ η ζ : PositiveBoundaryProfile n B}
    (hξη : PositiveProfileSameOutside v ξ η)
    (hηζ : PositiveProfileSameOutside v η ζ) :
    PositiveProfileSameOutside v ξ ζ :=
  fun u hu => (hξη u hu).trans (hηζ u hu)

/-- Division of every weight by the same nonzero partition function does not
change any normalized fiber kernel. -/
lemma fiberKernel_div_const {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (outside : Ω → Ω → Prop) (Z : ℝ) (hZ : Z ≠ 0) (x y : Ω) :
    fiberKernel (fun z => w z / Z) outside x y = fiberKernel w outside x y := by
  have hnorm : fiberNorm (fun z => w z / Z) outside x =
      fiberNorm w outside x / Z := by
    unfold fiberNorm fiberWeight
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs <;> simp
  unfold fiberKernel
  rw [hnorm]
  by_cases hxy : outside x y
  · simp only [fiberWeight, hxy, if_true]
    exact div_div_div_cancel_right₀ hZ _ _
  · simp [fiberWeight, hxy]

/-- The normalized model has exactly the same one-site kernel as the raw
`2^k` weights. -/
lemma positiveBoundaryFiniteLaw_fiberKernel (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryProfile n B)]
    (v : Vertex n) (ξ η : PositiveBoundaryProfile n B) :
    fiberKernel (positiveBoundaryFiniteLaw n B).weight
        (PositiveProfileSameOutside v) ξ η =
      fiberKernel positiveBoundaryWeight (PositiveProfileSameOutside v) ξ η := by
  exact fiberKernel_div_const positiveBoundaryWeight (PositiveProfileSameOutside v)
    (∑ ζ : PositiveBoundaryProfile n B, positiveBoundaryWeight ζ)
    (ne_of_gt (positiveBoundaryWeight_sum_pos n B)) ξ η

/-- Every scheduled iteration preserves the literal normalized positive-law
weights.  The schedule is over actual torus vertices and the exterior is the
actual agreement-off-a-site relation. -/
theorem iterateUpdates_positiveBoundaryFiniteLaw (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryProfile n B)]
    (schedule : ℕ → Vertex n) (steps : ℕ) :
    iterateUpdates (positiveBoundaryFiniteLaw n B).weight
        PositiveProfileSameOutside schedule (positiveBoundaryFiniteLaw n B).weight steps =
      (positiveBoundaryFiniteLaw n B).weight :=
  iterateUpdates_self (positiveBoundaryFiniteLaw n B)
    positiveProfileSameOutside_refl
    (fun v {_ _} h => positiveProfileSameOutside_symm (v := v) h)
    (fun v {_ _ _} h₁ h₂ => positiveProfileSameOutside_trans (v := v) h₁ h₂)
    schedule steps

/-- The expectation represented by the normalized positive finite law is
literally the weighted `2^k` average over admissible absolute profiles. -/
lemma positiveBoundaryFiniteLaw_expectation (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryProfile n B)]
    (F : PositiveBoundaryProfile n B → ℝ) :
    (∑ ξ, (positiveBoundaryFiniteLaw n B).weight ξ * F ξ) =
      (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ * F ξ) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  change (∑ ξ, (positiveBoundaryWeight ξ /
    (∑ η : PositiveBoundaryProfile n B, positiveBoundaryWeight η)) * F ξ) = _
  calc
    (∑ ξ, (positiveBoundaryWeight ξ /
        (∑ η : PositiveBoundaryProfile n B, positiveBoundaryWeight η)) * F ξ) =
        ∑ ξ, positiveBoundaryWeight ξ * F ξ /
          (∑ η : PositiveBoundaryProfile n B, positiveBoundaryWeight η) := by
      apply Finset.sum_congr rfl
      intro ξ _
      ring
    _ = (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ * F ξ) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
      rw [Finset.sum_div]

end
end SquareIce.TorusLimit
