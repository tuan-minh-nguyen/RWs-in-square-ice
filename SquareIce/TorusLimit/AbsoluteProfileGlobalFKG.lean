import SquareIce.TorusLimit.AbsoluteProfileRootedHolley
import SquareIce.TorusLimit.AbsoluteProfileSquareIceInterface

/-!
# Global FKG for the literal positive-boundary absolute-profile law

No sequential-coupling or convergence input is needed for fixed wiring: the
rooted graph calculations in `AbsoluteProfileRootedHolley` prove the exact
Holley weight condition.  The two theorems below apply the four-functions/FKG
theorem to all increasing real observables on `PositiveBoundaryProfile n B`.
The second theorem is normalized by the actual positive partition function.
-/

open scoped BigOperators ENNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

local instance absoluteProfileGlobalFKGPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Compatibility with a strict positive wiring is preserved by meets and
joins. -/
def positiveBoundaryProfileSublattice (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) : Sublattice (NonnegativeTorusHeight n) where
  carrier := {ξ | PositiveBoundaryCondition B ξ.1}
  supClosed' := by
    intro a ha b hb u hu
    rw [torusHeightAt_sup_nonneg]
    exact lt_of_lt_of_le (ha u hu) (le_max_left _ _)
  infClosed' := by
    intro a ha b hb u hu
    rw [torusHeightAt_inf_nonneg]
    exact lt_min (ha u hu) (hb u hu)

noncomputable instance positiveBoundaryProfileDistribLattice (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) : DistribLattice (PositiveBoundaryProfile n B) :=
  inferInstanceAs (DistribLattice ↥(positiveBoundaryProfileSublattice n B))

lemma positiveBoundaryProfile_sup_apply {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (ξ η : PositiveBoundaryProfile n B) (u : Vertex n) :
    torusHeightAt (ξ ⊔ η).1.1 u =
      max (torusHeightAt ξ.1.1 u) (torusHeightAt η.1.1 u) := rfl

lemma positiveBoundaryProfile_inf_apply {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (ξ η : PositiveBoundaryProfile n B) (u : Vertex n) :
    torusHeightAt (ξ ⊓ η).1.1 u =
      min (torusHeightAt ξ.1.1 u) (torusHeightAt η.1.1 u) := rfl

/-- **Exact Holley weight condition for absolute profiles.**  The weights are
literally `2^k`, and the changing free-component counts are recomputed at
both the meet and the join. -/
theorem positiveBoundaryWeight_holley {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (ξ η : PositiveBoundaryProfile n B) :
    positiveBoundaryWeight ξ * positiveBoundaryWeight η ≤
      positiveBoundaryWeight (ξ ⊓ η) * positiveBoundaryWeight (ξ ⊔ η) := by
  have hfree := card_freeComponent_add_le_inf_sup ξ.1 η.1 B
  unfold positiveBoundaryWeight
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hfree

/-- Unnormalized global FKG for the literal weighted absolute-profile law. -/
theorem positiveBoundaryProfile_weighted_fkg {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (F G : PositiveBoundaryProfile n B → ℝ)
    (hF₀ : 0 ≤ F) (hG₀ : 0 ≤ G) (hF : Monotone F) (hG : Monotone G) :
    (∑ ξ, positiveBoundaryWeight ξ * F ξ) *
        (∑ ξ, positiveBoundaryWeight ξ * G ξ) ≤
      (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ) *
        ∑ ξ, positiveBoundaryWeight ξ * (F ξ * G ξ) :=
  fkg F G positiveBoundaryWeight (fun ξ => (positiveBoundaryWeight_pos ξ).le) hF₀ hG₀ hF hG
    (positiveBoundaryWeight_holley B)

/-- **Normalized global FKG.**  This is the positively normalized `2^k` law,
not its globally unisigned subsector and not an independent-sign replacement. -/
theorem positiveBoundaryProfile_normalized_fkg {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryProfile n B)]
    (F G : PositiveBoundaryProfile n B → ℝ)
    (hF₀ : 0 ≤ F) (hG₀ : 0 ≤ G) (hF : Monotone F) (hG : Monotone G) :
    ((∑ ξ, positiveBoundaryWeight ξ * F ξ) /
        (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ)) *
      ((∑ ξ, positiveBoundaryWeight ξ * G ξ) /
        (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ)) ≤
    (∑ ξ, positiveBoundaryWeight ξ * (F ξ * G ξ)) /
      (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ) := by
  let Z : ℝ := ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ
  let A : ℝ := ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ * F ξ
  let C : ℝ := ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ * G ξ
  let D : ℝ := ∑ ξ : PositiveBoundaryProfile n B,
    positiveBoundaryWeight ξ * (F ξ * G ξ)
  have hZ : 0 < Z := positiveBoundaryWeight_sum_pos n B
  have h : A * C ≤ Z * D := positiveBoundaryProfile_weighted_fkg B F G hF₀ hG₀ hF hG
  change (A / Z) * (C / Z) ≤ D / Z
  rw [div_mul_div_comm]
  refine (div_le_div_iff₀ (mul_pos hZ hZ) hZ).2 ?_
  calc
    (A * C) * Z ≤ (Z * D) * Z := mul_le_mul_of_nonneg_right h hZ.le
    _ = D * (Z * Z) := by ring

/-- The same normalized result using the `PositiveFiniteLaw` statement. -/
theorem positiveBoundaryFiniteLaw_fkg {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryProfile n B)]
    (F G : PositiveBoundaryProfile n B → ℝ)
    (hF₀ : 0 ≤ F) (hG₀ : 0 ≤ G) (hF : Monotone F) (hG : Monotone G) :
    (∑ ξ, (positiveBoundaryFiniteLaw n B).weight ξ * F ξ) *
        (∑ ξ, (positiveBoundaryFiniteLaw n B).weight ξ * G ξ) ≤
      ∑ ξ, (positiveBoundaryFiniteLaw n B).weight ξ * (F ξ * G ξ) := by
  rw [positiveBoundaryFiniteLaw_expectation, positiveBoundaryFiniteLaw_expectation,
    positiveBoundaryFiniteLaw_expectation]
  exact positiveBoundaryProfile_normalized_fkg B F G hF₀ hG₀ hF hG

/-- **Actual square-ice integral FKG.**  The measure is the uniform law on the
actual positively wired zero-winding sector, and the observables act on its
actual nonnegative absolute height. -/
theorem positiveBoundaryZeroWinding_abs_fkg_integral {n : ℕ} [NeZero n]
    (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (F G : NonnegativeTorusHeight n → ℝ)
    (hF₀ : 0 ≤ F) (hG₀ : 0 ≤ G) (hF : Monotone F) (hG : Monotone G) :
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
  exact positiveBoundaryProfile_normalized_fkg B
    (fun ξ => F ξ.1) (fun ξ => G ξ.1) (fun ξ => hF₀ ξ.1) (fun ξ => hG₀ ξ.1)
    (fun _ _ hξη => hF hξη) (fun _ _ hξη => hG hξη)

end
end SquareIce.TorusLimit
