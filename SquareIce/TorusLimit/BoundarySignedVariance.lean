import SquareIce.TorusLimit.BoundarySignProbability
import Mathlib.Algebra.BigOperators.Expect

/-!
# Exact conditional height-difference second moments on sign fibers

On a fixed absolute-height profile, the signs of distinct free positive
components are uniform.  A component avoiding the positive boundary therefore
has mean-zero sign.  This gives an exact second-moment identity when one vertex
is free and the other is positively wired.  Wiring the first vertex as well
strictly decreases the height-difference second moment.

All averages below are the genuine uniform laws on `BoundaryHeightFiber`; no
uniformity or FKG property of the absolute-profile marginal is assumed.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

local instance boundarySignedVariancePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false

/-- The real signed height of a configuration in an exact positively wired
absolute-height fiber. -/
def boundarySignedHeight {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} {B : Set (Vertex n)}
    (h : BoundaryHeightFiber ξ B) (u : Vertex n) : ℝ :=
  (torusHeightAt h.1.1 u : ℝ)

/-- Reconstruction by component signs evaluates to the same signed height. -/
lemma boundarySignedHeight_eq_componentSign {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} {B : Set (Vertex n)}
    (h : BoundaryHeightFiber ξ B) (u : positiveSupport ξ) :
    boundarySignedHeight h u.1 =
      (componentSign (fiberSign h.1)
        ((positiveSupportGraph ξ).connectedComponentMk u) : ℝ) *
        (torusHeightAt ξ.1 u.1 : ℝ) := by
  have heq := signedTorusHeight_at_positive ξ (fiberSign h.1) u
  rw [signedTorusHeight_fiberSign h.1] at heq
  rw [boundarySignedHeight, heq]
  push_cast
  rfl

/-- A boundary-wired component has deterministic positive signed height. -/
lemma boundarySignedHeight_eq_abs_of_touches {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} {B : Set (Vertex n)}
    (h : BoundaryHeightFiber ξ B) (u : positiveSupport ξ)
    (hu : ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk u)) :
    boundarySignedHeight h u.1 = (torusHeightAt ξ.1 u.1 : ℝ) := by
  rw [boundarySignedHeight_eq_componentSign h u]
  have hs : componentSign (fiberSign h.1)
      ((positiveSupportGraph ξ).connectedComponentMk u) = 1 := by
    simp [componentSign, fiberSign_eq_true_of_touches h hu]
  rw [hs]
  norm_num

/-- Squaring a signed height removes its component sign. -/
lemma boundarySignedHeight_sq {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} {B : Set (Vertex n)}
    (h : BoundaryHeightFiber ξ B) (u : Vertex n) :
    (boundarySignedHeight h u) ^ 2 = (torusHeightAt ξ.1 u : ℝ) ^ 2 := by
  have ha := fiber_abs_at h.1 u
  have hs := congrArg (fun z : ℤ => z ^ 2) ha
  have hs' : (torusHeightAt h.1.1 u) ^ 2 = (torusHeightAt ξ.1 u) ^ 2 := by
    simpa only [sq_abs] using hs
  change ((torusHeightAt h.1.1 u : ℝ) ^ 2) = (torusHeightAt ξ.1 u : ℝ) ^ 2
  exact_mod_cast hs'

/-- A free component has conditional sign expectation zero. -/
theorem boundaryFiberAverage_componentSign_eq_zero {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    {c : PositiveComponent ξ} (hc : ¬ ComponentTouches ξ B c) :
    boundaryFiberAverage ξ B (fun h =>
      (componentSign (fiberSign h.1) c : ℝ)) = 0 := by
  letI : Nonempty (BoundaryHeightFiber ξ B) :=
    ⟨boundaryFiberOfSign ξ B hB (fun _ => false)⟩
  have hp := boundaryPositiveSingletonAverage_eq_inv_two_of_free ξ B hB hc
  have hs (h : BoundaryHeightFiber ξ B) :
      (componentSign (fiberSign h.1) c : ℝ) =
        2 * (if fiberSign h.1 c = true then (1 : ℝ) else 0) - 1 := by
    cases hs : fiberSign h.1 c <;> simp [componentSign, hs] <;> norm_num
  unfold boundaryFiberAverage at hp ⊢
  simp_rw [hs]
  rw [Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const]
  rw [hp]
  norm_num

/-- A free sign is uncorrelated with a deterministic positively wired sign. -/
theorem boundaryFiberAverage_height_mul_eq_zero {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (u v : positiveSupport ξ)
    (hu : ¬ ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk u))
    (hv : ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk v)) :
    boundaryFiberAverage ξ B (fun h =>
      boundarySignedHeight h u.1 * boundarySignedHeight h v.1) = 0 := by
  have hs := boundaryFiberAverage_componentSign_eq_zero ξ B hB hu
  unfold boundaryFiberAverage at hs ⊢
  calc
    (𝔼 h : BoundaryHeightFiber ξ B,
        boundarySignedHeight h u.1 * boundarySignedHeight h v.1) =
      𝔼 h : BoundaryHeightFiber ξ B,
        (componentSign (fiberSign h.1)
          ((positiveSupportGraph ξ).connectedComponentMk u) : ℝ) *
          ((torusHeightAt ξ.1 u.1 : ℝ) * (torusHeightAt ξ.1 v.1 : ℝ)) := by
        apply Finset.expect_congr rfl
        intro h _hmem
        rw [boundarySignedHeight_eq_componentSign h u,
          boundarySignedHeight_eq_abs_of_touches h v hv]
        ring
    _ = (𝔼 h : BoundaryHeightFiber ξ B,
        (componentSign (fiberSign h.1)
          ((positiveSupportGraph ξ).connectedComponentMk u) : ℝ)) *
          ((torusHeightAt ξ.1 u.1 : ℝ) * (torusHeightAt ξ.1 v.1 : ℝ)) := by
        rw [Finset.expect_mul]
    _ = 0 := by rw [hs]; ring


/-- Exact signed height-difference second moment when the first component is
free and the second is positively wired. -/
theorem boundaryFiberAverage_heightDifference_sq_free_wired {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (u v : positiveSupport ξ)
    (hu : ¬ ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk u))
    (hv : ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk v)) :
    boundaryFiberAverage ξ B (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) =
        (torusHeightAt ξ.1 u.1 : ℝ) ^ 2 + (torusHeightAt ξ.1 v.1 : ℝ) ^ 2 := by
  letI : Nonempty (BoundaryHeightFiber ξ B) :=
    ⟨boundaryFiberOfSign ξ B hB (fun _ => false)⟩
  have hc := boundaryFiberAverage_height_mul_eq_zero ξ B hB u v hu hv
  unfold boundaryFiberAverage at hc ⊢
  calc
    (𝔼 h : BoundaryHeightFiber ξ B,
        (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) =
      (𝔼 h : BoundaryHeightFiber ξ B,
        (((torusHeightAt ξ.1 u.1 : ℝ) ^ 2 + (torusHeightAt ξ.1 v.1 : ℝ) ^ 2) -
          2 * (boundarySignedHeight h u.1 * boundarySignedHeight h v.1))) := by
        apply Finset.expect_congr rfl
        intro h _hmem
        have husq := boundarySignedHeight_sq h u.1
        have hvsq := boundarySignedHeight_sq h v.1
        nlinarith
    _ = ((torusHeightAt ξ.1 u.1 : ℝ) ^ 2 + (torusHeightAt ξ.1 v.1 : ℝ) ^ 2) -
          2 * (𝔼 h : BoundaryHeightFiber ξ B,
            boundarySignedHeight h u.1 * boundarySignedHeight h v.1) := by
        rw [Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const]
    _ = (torusHeightAt ξ.1 u.1 : ℝ) ^ 2 + (torusHeightAt ξ.1 v.1 : ℝ) ^ 2 := by
        rw [hc]
        ring

/-- If both components are positively wired, their signed height difference has
the deterministic second moment of the absolute-height difference. -/
theorem boundaryFiberAverage_heightDifference_sq_of_touches {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (u v : positiveSupport ξ)
    (hu : ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk u))
    (hv : ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk v)) :
    boundaryFiberAverage ξ B (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) =
        ((torusHeightAt ξ.1 u.1 : ℝ) - (torusHeightAt ξ.1 v.1 : ℝ)) ^ 2 := by
  letI : Nonempty (BoundaryHeightFiber ξ B) :=
    ⟨boundaryFiberOfSign ξ B hB (fun _ => false)⟩
  unfold boundaryFiberAverage
  calc
    (𝔼 h : BoundaryHeightFiber ξ B,
        (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) =
      𝔼 _h : BoundaryHeightFiber ξ B,
        ((torusHeightAt ξ.1 u.1 : ℝ) - (torusHeightAt ξ.1 v.1 : ℝ)) ^ 2 := by
        apply Finset.expect_congr rfl
        intro h _hmem
        rw [boundarySignedHeight_eq_abs_of_touches h u hu,
          boundarySignedHeight_eq_abs_of_touches h v hv]
    _ = ((torusHeightAt ξ.1 u.1 : ℝ) - (torusHeightAt ξ.1 v.1 : ℝ)) ^ 2 :=
      Fintype.expect_const _

/-- Adding one vertex of a previously free component to the positive boundary
lowers the exact conditional height-difference second moment by twice the
product of the two absolute heights.  This is an identity for the actual signed
Bpos fiber laws, before averaging over absolute profiles. -/
theorem boundaryFiberAverage_heightDifference_sq_wiring_deficit {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (u v : positiveSupport ξ)
    (hu : ¬ ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk u))
    (hv : ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk v)) :
    boundaryFiberAverage ξ (Set.insert u.1 B) (fun h =>
        (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) +
      2 * (torusHeightAt ξ.1 u.1 : ℝ) * (torusHeightAt ξ.1 v.1 : ℝ) =
    boundaryFiberAverage ξ B (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) := by
  have hB' : ∀ w ∈ Set.insert u.1 B, 0 < torusHeightAt ξ.1 w := by
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact u.2
    · exact hB w hw
  have hu' : ComponentTouches ξ (Set.insert u.1 B)
      ((positiveSupportGraph ξ).connectedComponentMk u) :=
    ⟨u, Set.mem_insert u.1 B, rfl⟩
  have hv' : ComponentTouches ξ (Set.insert u.1 B)
      ((positiveSupportGraph ξ).connectedComponentMk v) :=
    ComponentTouches.mono (Set.subset_insert u.1 B) hv
  rw [boundaryFiberAverage_heightDifference_sq_of_touches ξ (Set.insert u.1 B)
      hB' u v hu' hv',
    boundaryFiberAverage_heightDifference_sq_free_wired ξ B hB u v hu hv]
  ring

/-- In particular, the additional positive wiring strictly decreases this
second moment, since both absolute heights are positive on their support. -/
theorem boundaryFiberAverage_heightDifference_sq_wiring_strict {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (u v : positiveSupport ξ)
    (hu : ¬ ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk u))
    (hv : ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk v)) :
    boundaryFiberAverage ξ (Set.insert u.1 B) (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) <
    boundaryFiberAverage ξ B (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) := by
  have hdef := boundaryFiberAverage_heightDifference_sq_wiring_deficit
    ξ B hB u v hu hv
  have hau : (0 : ℝ) < (torusHeightAt ξ.1 u.1 : ℝ) := by exact_mod_cast u.2
  have hav : (0 : ℝ) < (torusHeightAt ξ.1 v.1 : ℝ) := by exact_mod_cast v.2
  nlinarith [mul_pos hau hav]

end
end SquareIce.TorusLimit
