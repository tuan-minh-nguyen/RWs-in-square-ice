import SquareIce.TorusLimit.BoundarySignedVariance

/-!
# Complete conditional sign covariance and local wiring comparison

On an exact `B_pos` absolute-height fibre, distinct free positive-support
components carry independent fair signs.  This file evaluates the missing
free/free and equal-component height covariances and proves the resulting
one-site positive-wiring comparison for the signed height-difference second
moment.  The average is the actual uniform `BoundaryHeightFiber` law; no
independence, FKG or monotonicity hypothesis is added.

This is the finite sign-fibre mechanism behind DCHLRR (arXiv:1911.00092v2),
Section 2.1.  It is not a proof of absolute-height CBC/FKG or of logarithmic
height variance, and it makes no assertion about generic torus sign flips.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

local instance boundaryConditionalVariancePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false
set_option linter.style.haveILetI false

/-- Two distinct components avoiding the positive boundary contribute exactly
two points to the free-component cylinder index. -/
lemma freeComponentsIn_pair_eq_pair_of_free {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    {c d : PositiveComponent ξ}
    (hc : ¬ ComponentTouches ξ B c) (hd : ¬ ComponentTouches ξ B d) :
    freeComponentsIn ξ B {c, d} = {⟨c, hc⟩, ⟨d, hd⟩} := by
  ext e
  simp only [freeComponentsIn, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (hec | hed)
    · exact Or.inl (Subtype.ext hec)
    · exact Or.inr (Subtype.ext hed)
  · rintro (hec | hed)
    · exact Or.inl (congrArg Subtype.val hec)
    · exact Or.inr (congrArg Subtype.val hed)

/-- Two distinct free component signs are simultaneously positive with exact
conditional probability one quarter. -/
theorem boundaryPositivePairAverage_eq_inv_four_of_free {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    {c d : PositiveComponent ξ}
    (hc : ¬ ComponentTouches ξ B c) (hd : ¬ ComponentTouches ξ B d)
    (hcd : c ≠ d) :
    boundaryFiberAverage ξ B (fun h =>
      if fiberSign h.1 c = true ∧ fiberSign h.1 d = true then (1 : ℝ) else 0) =
        (4 : ℝ)⁻¹ := by
  have hp := boundaryPositiveCylinderAverage_eq ξ B hB {c, d}
  rw [freeComponentsIn_pair_eq_pair_of_free ξ B hc hd] at hp
  have hne : (⟨c, hc⟩ : FreeComponent ξ B) ≠ ⟨d, hd⟩ := by
    intro h
    exact hcd (congrArg Subtype.val h)
  have hcard : ({⟨c, hc⟩, ⟨d, hd⟩} : Finset (FreeComponent ξ B)).card = 2 :=
    Finset.card_pair hne
  rw [hcard] at hp
  norm_num at hp ⊢
  simpa only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq] using hp

/-- Distinct free component signs have zero covariance under the exact wired
sign-fibre law. -/
theorem boundaryFiberAverage_componentSign_mul_eq_zero_of_free {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    {c d : PositiveComponent ξ}
    (hc : ¬ ComponentTouches ξ B c) (hd : ¬ ComponentTouches ξ B d)
    (hcd : c ≠ d) :
    boundaryFiberAverage ξ B (fun h =>
      (componentSign (fiberSign h.1) c : ℝ) *
        (componentSign (fiberSign h.1) d : ℝ)) = 0 := by
  letI : Nonempty (BoundaryHeightFiber ξ B) :=
    ⟨boundaryFiberOfSign ξ B hB (fun _ => false)⟩
  have hpair := boundaryPositivePairAverage_eq_inv_four_of_free ξ B hB hc hd hcd
  have hcu := boundaryPositiveSingletonAverage_eq_inv_two_of_free ξ B hB hc
  have hdu := boundaryPositiveSingletonAverage_eq_inv_two_of_free ξ B hB hd
  have hpoint (h : BoundaryHeightFiber ξ B) :
      (componentSign (fiberSign h.1) c : ℝ) *
          (componentSign (fiberSign h.1) d : ℝ) =
        4 * (if fiberSign h.1 c = true ∧ fiberSign h.1 d = true
          then (1 : ℝ) else 0) -
        2 * (if fiberSign h.1 c = true then (1 : ℝ) else 0) -
        2 * (if fiberSign h.1 d = true then (1 : ℝ) else 0) + 1 := by
    cases hsc : fiberSign h.1 c <;> cases hsd : fiberSign h.1 d <;>
      simp [componentSign, hsc, hsd] <;> norm_num
  unfold boundaryFiberAverage at hpair hcu hdu ⊢
  calc
    (𝔼 h : BoundaryHeightFiber ξ B,
        (componentSign (fiberSign h.1) c : ℝ) *
          (componentSign (fiberSign h.1) d : ℝ)) =
      𝔼 h : BoundaryHeightFiber ξ B,
        (4 * (if fiberSign h.1 c = true ∧ fiberSign h.1 d = true
          then (1 : ℝ) else 0) -
        2 * (if fiberSign h.1 c = true then (1 : ℝ) else 0) -
        2 * (if fiberSign h.1 d = true then (1 : ℝ) else 0) + 1) := by
          apply Finset.expect_congr rfl
          intro h _hh
          exact hpoint h
    _ = 4 * (𝔼 h : BoundaryHeightFiber ξ B,
          (if fiberSign h.1 c = true ∧ fiberSign h.1 d = true
            then (1 : ℝ) else 0)) -
        2 * (𝔼 h : BoundaryHeightFiber ξ B,
          (if fiberSign h.1 c = true then (1 : ℝ) else 0)) -
        2 * (𝔼 h : BoundaryHeightFiber ξ B,
          (if fiberSign h.1 d = true then (1 : ℝ) else 0)) + 1 := by
          rw [Finset.expect_add_distrib, Finset.expect_sub_distrib,
            Finset.expect_sub_distrib, ← Finset.mul_expect, ← Finset.mul_expect,
            ← Finset.mul_expect, Fintype.expect_const]
    _ = 0 := by rw [hpair, hcu, hdu]; norm_num

/-- Heights on distinct free components are uncorrelated on a fixed absolute
profile and positive-boundary fibre. -/
theorem boundaryFiberAverage_height_mul_eq_zero_of_free_of_ne {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (u v : positiveSupport ξ)
    (hu : ¬ ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk u))
    (hv : ¬ ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk v))
    (huv : (positiveSupportGraph ξ).connectedComponentMk u ≠
      (positiveSupportGraph ξ).connectedComponentMk v) :
    boundaryFiberAverage ξ B (fun h =>
      boundarySignedHeight h u.1 * boundarySignedHeight h v.1) = 0 := by
  have hs := boundaryFiberAverage_componentSign_mul_eq_zero_of_free
    ξ B hB hu hv huv
  unfold boundaryFiberAverage at hs ⊢
  calc
    (𝔼 h : BoundaryHeightFiber ξ B,
        boundarySignedHeight h u.1 * boundarySignedHeight h v.1) =
      𝔼 h : BoundaryHeightFiber ξ B,
        ((componentSign (fiberSign h.1)
          ((positiveSupportGraph ξ).connectedComponentMk u) : ℝ) *
          (componentSign (fiberSign h.1)
            ((positiveSupportGraph ξ).connectedComponentMk v) : ℝ)) *
          ((torusHeightAt ξ.1 u.1 : ℝ) * (torusHeightAt ξ.1 v.1 : ℝ)) := by
        apply Finset.expect_congr rfl
        intro h _hh
        rw [boundarySignedHeight_eq_componentSign h u,
          boundarySignedHeight_eq_componentSign h v]
        ring
    _ = (𝔼 h : BoundaryHeightFiber ξ B,
        (componentSign (fiberSign h.1)
          ((positiveSupportGraph ξ).connectedComponentMk u) : ℝ) *
          (componentSign (fiberSign h.1)
            ((positiveSupportGraph ξ).connectedComponentMk v) : ℝ)) *
          ((torusHeightAt ξ.1 u.1 : ℝ) * (torusHeightAt ξ.1 v.1 : ℝ)) := by
        rw [Finset.expect_mul]
    _ = 0 := by rw [hs]; ring

/-- Exact conditional second moment for two distinct free components. -/
theorem boundaryFiberAverage_heightDifference_sq_free_free {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (u v : positiveSupport ξ)
    (hu : ¬ ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk u))
    (hv : ¬ ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk v))
    (huv : (positiveSupportGraph ξ).connectedComponentMk u ≠
      (positiveSupportGraph ξ).connectedComponentMk v) :
    boundaryFiberAverage ξ B (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) =
        (torusHeightAt ξ.1 u.1 : ℝ) ^ 2 + (torusHeightAt ξ.1 v.1 : ℝ) ^ 2 := by
  letI : Nonempty (BoundaryHeightFiber ξ B) :=
    ⟨boundaryFiberOfSign ξ B hB (fun _ => false)⟩
  have hc := boundaryFiberAverage_height_mul_eq_zero_of_free_of_ne
    ξ B hB u v hu hv huv
  unfold boundaryFiberAverage at hc ⊢
  calc
    (𝔼 h : BoundaryHeightFiber ξ B,
        (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) =
      (𝔼 h : BoundaryHeightFiber ξ B,
        (((torusHeightAt ξ.1 u.1 : ℝ) ^ 2 + (torusHeightAt ξ.1 v.1 : ℝ) ^ 2) -
          2 * (boundarySignedHeight h u.1 * boundarySignedHeight h v.1))) := by
        apply Finset.expect_congr rfl
        intro h _hh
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

/-- Two points of one positive-support component have the same random sign, so
their signed-height product is deterministic even when that sign is free. -/
theorem boundaryFiberAverage_height_mul_of_component_eq {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (u v : positiveSupport ξ)
    (huv : (positiveSupportGraph ξ).connectedComponentMk u =
      (positiveSupportGraph ξ).connectedComponentMk v) :
    boundaryFiberAverage ξ B (fun h =>
      boundarySignedHeight h u.1 * boundarySignedHeight h v.1) =
        (torusHeightAt ξ.1 u.1 : ℝ) * (torusHeightAt ξ.1 v.1 : ℝ) := by
  letI : Nonempty (BoundaryHeightFiber ξ B) :=
    ⟨boundaryFiberOfSign ξ B hB (fun _ => false)⟩
  unfold boundaryFiberAverage
  calc
    (𝔼 h : BoundaryHeightFiber ξ B,
        boundarySignedHeight h u.1 * boundarySignedHeight h v.1) =
      𝔼 _h : BoundaryHeightFiber ξ B,
        (torusHeightAt ξ.1 u.1 : ℝ) * (torusHeightAt ξ.1 v.1 : ℝ) := by
        apply Finset.expect_congr rfl
        intro h _hh
        rw [boundarySignedHeight_eq_componentSign h u,
          boundarySignedHeight_eq_componentSign h v, huv]
        have hs : ((componentSign (fiberSign h.1)
            ((positiveSupportGraph ξ).connectedComponentMk v) : ℝ) ^ 2) = 1 := by
          cases hsign : fiberSign h.1
              ((positiveSupportGraph ξ).connectedComponentMk v) <;>
            simp [componentSign, hsign]
        calc
          (componentSign (fiberSign h.1)
              ((positiveSupportGraph ξ).connectedComponentMk v) : ℝ) *
                (torusHeightAt ξ.1 u.1 : ℝ) *
              ((componentSign (fiberSign h.1)
                ((positiveSupportGraph ξ).connectedComponentMk v) : ℝ) *
                (torusHeightAt ξ.1 v.1 : ℝ)) =
              ((componentSign (fiberSign h.1)
                ((positiveSupportGraph ξ).connectedComponentMk v) : ℝ) ^ 2) *
                ((torusHeightAt ξ.1 u.1 : ℝ) * (torusHeightAt ξ.1 v.1 : ℝ)) := by
                  ring
          _ = (torusHeightAt ξ.1 u.1 : ℝ) * (torusHeightAt ξ.1 v.1 : ℝ) := by
                rw [hs]
                ring
    _ = (torusHeightAt ξ.1 u.1 : ℝ) * (torusHeightAt ξ.1 v.1 : ℝ) :=
      Fintype.expect_const _

/-- On one component, the signed height-difference second moment equals the
absolute-height difference squared, independently of boundary wiring. -/
theorem boundaryFiberAverage_heightDifference_sq_of_component_eq {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (u v : positiveSupport ξ)
    (huv : (positiveSupportGraph ξ).connectedComponentMk u =
      (positiveSupportGraph ξ).connectedComponentMk v) :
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
        intro h _hh
        rw [boundarySignedHeight_eq_componentSign h u,
          boundarySignedHeight_eq_componentSign h v, huv]
        have hs : ((componentSign (fiberSign h.1)
            ((positiveSupportGraph ξ).connectedComponentMk v) : ℝ) ^ 2) = 1 := by
          cases hsign : fiberSign h.1
              ((positiveSupportGraph ξ).connectedComponentMk v) <;>
            simp [componentSign, hsign]
        nlinarith
    _ = ((torusHeightAt ξ.1 u.1 : ℝ) - (torusHeightAt ξ.1 v.1 : ℝ)) ^ 2 :=
      Fintype.expect_const _


/-- After inserting one vertex into the positive boundary, a component is
wired exactly when it was already wired or is the inserted vertex's component. -/
lemma ComponentTouches.insert_iff {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (u : positiveSupport ξ) {c : PositiveComponent ξ} :
    ComponentTouches ξ (Set.insert u.1 B) c ↔
      ComponentTouches ξ B c ∨
        (positiveSupportGraph ξ).connectedComponentMk u = c := by
  constructor
  · rintro ⟨w, hw, hwc⟩
    rcases Set.mem_insert_iff.mp hw with hwu | hwB
    · right
      have hwu' : w = u := Subtype.ext hwu
      exact hwu' ▸ hwc
    · exact Or.inl ⟨w, hwB, hwc⟩
  · rintro (hc | huc)
    · exact ComponentTouches.mono (Set.subset_insert u.1 B) hc
    · exact ⟨u, Set.mem_insert u.1 B, huc⟩

/-- Height-difference second moments are symmetric in their two evaluation
points on every exact boundary fibre. -/
lemma boundaryFiberAverage_heightDifference_sq_comm {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (u v : positiveSupport ξ) :
    boundaryFiberAverage ξ B (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) =
    boundaryFiberAverage ξ B (fun h =>
      (boundarySignedHeight h v.1 - boundarySignedHeight h u.1) ^ 2) := by
  unfold boundaryFiberAverage
  apply Finset.expect_congr rfl
  intro h _hh
  ring

/-- If both components avoid the old positive boundary, adding a vertex of the
first component leaves their conditional height-difference second moment
unchanged.  The equal-component case uses common signs; the distinct case uses
independence of the two free signs. -/
theorem boundaryFiberAverage_heightDifference_sq_wiring_eq_of_free {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (u v : positiveSupport ξ)
    (hu : ¬ ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk u))
    (hv : ¬ ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk v)) :
    boundaryFiberAverage ξ (Set.insert u.1 B) (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) =
    boundaryFiberAverage ξ B (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) := by
  have hB' : ∀ w ∈ Set.insert u.1 B, 0 < torusHeightAt ξ.1 w := by
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact u.2
    · exact hB w hw
  have hu' : ComponentTouches ξ (Set.insert u.1 B)
      ((positiveSupportGraph ξ).connectedComponentMk u) :=
    (ComponentTouches.insert_iff ξ B u).2 (Or.inr rfl)
  by_cases huv : (positiveSupportGraph ξ).connectedComponentMk u =
      (positiveSupportGraph ξ).connectedComponentMk v
  · rw [boundaryFiberAverage_heightDifference_sq_of_component_eq
        ξ (Set.insert u.1 B) hB' u v huv,
      boundaryFiberAverage_heightDifference_sq_of_component_eq ξ B hB u v huv]
  · have hv' : ¬ ComponentTouches ξ (Set.insert u.1 B)
        ((positiveSupportGraph ξ).connectedComponentMk v) := by
      intro hv''
      rcases (ComponentTouches.insert_iff ξ B u).1 hv'' with hvB | huv'
      · exact hv hvB
      · exact huv huv'
    calc
      boundaryFiberAverage ξ (Set.insert u.1 B) (fun h =>
          (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) =
        boundaryFiberAverage ξ (Set.insert u.1 B) (fun h =>
          (boundarySignedHeight h v.1 - boundarySignedHeight h u.1) ^ 2) :=
        boundaryFiberAverage_heightDifference_sq_comm ξ (Set.insert u.1 B) u v
      _ = (torusHeightAt ξ.1 v.1 : ℝ) ^ 2 + (torusHeightAt ξ.1 u.1 : ℝ) ^ 2 :=
        boundaryFiberAverage_heightDifference_sq_free_wired
          ξ (Set.insert u.1 B) hB' v u hv' hu'
      _ = (torusHeightAt ξ.1 u.1 : ℝ) ^ 2 + (torusHeightAt ξ.1 v.1 : ℝ) ^ 2 := by
        ring
      _ = boundaryFiberAverage ξ B (fun h =>
          (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) :=
        (boundaryFiberAverage_heightDifference_sq_free_free
          ξ B hB u v hu hv huv).symm

/-- **One-site conditional variance comparison.** Adding one vertex of the
first component to `B_pos` cannot increase the exact signed height-difference
second moment.  This is an inequality between the actual uniform sign-fibre
laws at a fixed absolute profile, with no profile-marginal comparison hidden. -/
theorem boundaryFiberAverage_heightDifference_sq_wiring_le {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (u v : positiveSupport ξ)
    (hu : ¬ ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk u)) :
    boundaryFiberAverage ξ (Set.insert u.1 B) (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) ≤
    boundaryFiberAverage ξ B (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) := by
  by_cases hv : ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk v)
  · exact (boundaryFiberAverage_heightDifference_sq_wiring_strict
      ξ B hB u v hu hv).le
  · exact (boundaryFiberAverage_heightDifference_sq_wiring_eq_of_free
      ξ B hB u v hu hv).le

/-- The comparison is an exact dichotomy: when the second component was already
wired the decrease is strict (with the previously proved deficit `2 ξu ξv`);
otherwise the two second moments are equal. -/
theorem boundaryFiberAverage_heightDifference_sq_wiring_eq_or_lt {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (u v : positiveSupport ξ)
    (hu : ¬ ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk u)) :
    boundaryFiberAverage ξ (Set.insert u.1 B) (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) =
        boundaryFiberAverage ξ B (fun h =>
          (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) ∨
    boundaryFiberAverage ξ (Set.insert u.1 B) (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) <
        boundaryFiberAverage ξ B (fun h =>
          (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) := by
  by_cases hv : ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk v)
  · exact Or.inr (boundaryFiberAverage_heightDifference_sq_wiring_strict
      ξ B hB u v hu hv)
  · exact Or.inl (boundaryFiberAverage_heightDifference_sq_wiring_eq_of_free
      ξ B hB u v hu hv)

end
end SquareIce.TorusLimit
