import SquareIce.TorusLimit.BoundaryConditionalVariance

/-!
# Exact two-site positive wiring on an absolute-height sign fibre

This file extends the one-site conditional comparison to two evaluation sites
on distinct positive-support components.  The order of wiring matters in the
proof: after wiring the first site, distinctness is exactly what keeps the
second component free for the one-site deficit formula.  Once both sites are
wired, both signs are deterministic positive.

All averages remain the genuine uniform `BoundaryHeightFiber` laws at one fixed
absolute profile.  There is no average over absolute profiles here, and no
claim of absolute-profile CBC/FKG, logarithmic height variance, or a generic
sign-flip symmetry.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

local instance boundaryDoubleWiringPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false
set_option linter.style.haveILetI false

/-- After two positive-boundary insertions, a component is wired exactly when
it was already wired or contains one of the two inserted vertices. -/
lemma ComponentTouches.insert_pair_iff {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (u v : positiveSupport ξ) {c : PositiveComponent ξ} :
    ComponentTouches ξ (Set.insert v.1 (Set.insert u.1 B)) c ↔
      ComponentTouches ξ B c ∨
        (positiveSupportGraph ξ).connectedComponentMk u = c ∨
        (positiveSupportGraph ξ).connectedComponentMk v = c := by
  rw [ComponentTouches.insert_iff, ComponentTouches.insert_iff]
  tauto

/-- Wiring both evaluation sites makes their signed-height difference
deterministic on every exact positive-boundary fibre. -/
theorem boundaryFiberAverage_heightDifference_sq_double_wiring {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (u v : positiveSupport ξ) :
    boundaryFiberAverage ξ (Set.insert v.1 (Set.insert u.1 B)) (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) =
        ((torusHeightAt ξ.1 u.1 : ℝ) - (torusHeightAt ξ.1 v.1 : ℝ)) ^ 2 := by
  have hB' : ∀ w ∈ Set.insert v.1 (Set.insert u.1 B),
      0 < torusHeightAt ξ.1 w := by
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact v.2
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact u.2
    · exact hB w hw
  have hu' : ComponentTouches ξ (Set.insert v.1 (Set.insert u.1 B))
      ((positiveSupportGraph ξ).connectedComponentMk u) := by
    apply (ComponentTouches.insert_pair_iff ξ B u v).2
    exact Or.inr (Or.inl rfl)
  have hv' : ComponentTouches ξ (Set.insert v.1 (Set.insert u.1 B))
      ((positiveSupportGraph ξ).connectedComponentMk v) := by
    apply (ComponentTouches.insert_pair_iff ξ B u v).2
    exact Or.inr (Or.inr rfl)
  exact boundaryFiberAverage_heightDifference_sq_of_touches
    ξ _ hB' u v hu' hv'

/-- **Exact double-wiring deficit.**  For two distinct free components, the
initial free/free second moment exceeds the doubly wired second moment by
`2 * ξu * ξv`.  This is an equality between the actual fixed-profile fibre
laws, not just two successive inequalities. -/
theorem boundaryFiberAverage_heightDifference_sq_double_wiring_deficit
    {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (u v : positiveSupport ξ)
    (hu : ¬ ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk u))
    (hv : ¬ ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk v))
    (huv : (positiveSupportGraph ξ).connectedComponentMk u ≠
      (positiveSupportGraph ξ).connectedComponentMk v) :
    boundaryFiberAverage ξ (Set.insert v.1 (Set.insert u.1 B)) (fun h =>
        (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) +
      2 * (torusHeightAt ξ.1 u.1 : ℝ) * (torusHeightAt ξ.1 v.1 : ℝ) =
    boundaryFiberAverage ξ B (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) := by
  have hB1 : ∀ w ∈ Set.insert u.1 B, 0 < torusHeightAt ξ.1 w := by
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact u.2
    · exact hB w hw
  have hu1 : ComponentTouches ξ (Set.insert u.1 B)
      ((positiveSupportGraph ξ).connectedComponentMk u) :=
    (ComponentTouches.insert_iff ξ B u).2 (Or.inr rfl)
  have hv1 : ¬ ComponentTouches ξ (Set.insert u.1 B)
      ((positiveSupportGraph ξ).connectedComponentMk v) := by
    intro hv'
    rcases (ComponentTouches.insert_iff ξ B u).1 hv' with hvB | huv'
    · exact hv hvB
    · exact huv huv'
  have hfirst := boundaryFiberAverage_heightDifference_sq_wiring_eq_of_free
    ξ B hB u v hu hv
  have hsecond := boundaryFiberAverage_heightDifference_sq_wiring_deficit
    ξ (Set.insert u.1 B) hB1 v u hv1 hu1
  rw [boundaryFiberAverage_heightDifference_sq_comm
      ξ (Set.insert v.1 (Set.insert u.1 B)) v u,
    boundaryFiberAverage_heightDifference_sq_comm
      ξ (Set.insert u.1 B) v u] at hsecond
  calc
    boundaryFiberAverage ξ (Set.insert v.1 (Set.insert u.1 B)) (fun h =>
          (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) +
        2 * (torusHeightAt ξ.1 u.1 : ℝ) * (torusHeightAt ξ.1 v.1 : ℝ) =
      boundaryFiberAverage ξ (Set.insert v.1 (Set.insert u.1 B)) (fun h =>
          (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) +
        2 * (torusHeightAt ξ.1 v.1 : ℝ) * (torusHeightAt ξ.1 u.1 : ℝ) := by
          ring
    _ = boundaryFiberAverage ξ (Set.insert u.1 B) (fun h =>
          (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) :=
      hsecond
    _ = boundaryFiberAverage ξ B (fun h =>
          (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) :=
      hfirst

/-- The closed form of the double-wiring deficit: it compares the free/free
value `a² + b²` with the wired/wired value `(a - b)²`. -/
theorem boundaryFiberAverage_heightDifference_sq_double_wiring_eq_sub_sq
    {n : ℕ} [NeZero n]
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
    ((torusHeightAt ξ.1 u.1 : ℝ) - (torusHeightAt ξ.1 v.1 : ℝ)) ^ 2 +
      2 * (torusHeightAt ξ.1 u.1 : ℝ) * (torusHeightAt ξ.1 v.1 : ℝ) := by
  have hdef := boundaryFiberAverage_heightDifference_sq_double_wiring_deficit
    ξ B hB u v hu hv huv
  rw [boundaryFiberAverage_heightDifference_sq_double_wiring
    ξ B hB u v] at hdef
  exact hdef.symm

/-- Two-site positive wiring strictly lowers the height-difference second
moment.  Both heights are strictly positive on the positive support. -/
theorem boundaryFiberAverage_heightDifference_sq_double_wiring_lt
    {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (u v : positiveSupport ξ)
    (hu : ¬ ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk u))
    (hv : ¬ ComponentTouches ξ B
      ((positiveSupportGraph ξ).connectedComponentMk v))
    (huv : (positiveSupportGraph ξ).connectedComponentMk u ≠
      (positiveSupportGraph ξ).connectedComponentMk v) :
    boundaryFiberAverage ξ (Set.insert v.1 (Set.insert u.1 B)) (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) <
    boundaryFiberAverage ξ B (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) := by
  have hdef := boundaryFiberAverage_heightDifference_sq_double_wiring_deficit
    ξ B hB u v hu hv huv
  have hau : (0 : ℝ) < (torusHeightAt ξ.1 u.1 : ℝ) := by exact_mod_cast u.2
  have hav : (0 : ℝ) < (torusHeightAt ξ.1 v.1 : ℝ) := by exact_mod_cast v.2
  nlinarith [mul_pos hau hav]

/-- **Unconditional two-site fixed-fibre comparison.**  No initial freeness,
distinctness, or touching hypothesis is needed.  If the components coincide or
both were already wired, the two moments are equal.  Otherwise at least one
sign was free and the exact drop is `2 * ξu * ξv`. -/
theorem boundaryFiberAverage_heightDifference_sq_double_wiring_le
    {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (u v : positiveSupport ξ) :
    boundaryFiberAverage ξ (Set.insert v.1 (Set.insert u.1 B)) (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) ≤
    boundaryFiberAverage ξ B (fun h =>
      (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) := by
  have hnew := boundaryFiberAverage_heightDifference_sq_double_wiring
    ξ B hB u v
  by_cases huv : (positiveSupportGraph ξ).connectedComponentMk u =
      (positiveSupportGraph ξ).connectedComponentMk v
  · rw [hnew, boundaryFiberAverage_heightDifference_sq_of_component_eq
      ξ B hB u v huv]
  · have hau : (0 : ℝ) < (torusHeightAt ξ.1 u.1 : ℝ) := by exact_mod_cast u.2
    have hav : (0 : ℝ) < (torusHeightAt ξ.1 v.1 : ℝ) := by exact_mod_cast v.2
    by_cases hu : ComponentTouches ξ B
        ((positiveSupportGraph ξ).connectedComponentMk u)
    · by_cases hv : ComponentTouches ξ B
          ((positiveSupportGraph ξ).connectedComponentMk v)
      · rw [hnew, boundaryFiberAverage_heightDifference_sq_of_touches
          ξ B hB u v hu hv]
      · have hold :
            boundaryFiberAverage ξ B (fun h =>
              (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) =
            (torusHeightAt ξ.1 u.1 : ℝ) ^ 2 +
              (torusHeightAt ξ.1 v.1 : ℝ) ^ 2 := by
          calc
            boundaryFiberAverage ξ B (fun h =>
                (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) =
              boundaryFiberAverage ξ B (fun h =>
                (boundarySignedHeight h v.1 - boundarySignedHeight h u.1) ^ 2) :=
              boundaryFiberAverage_heightDifference_sq_comm ξ B u v
            _ = (torusHeightAt ξ.1 v.1 : ℝ) ^ 2 +
                (torusHeightAt ξ.1 u.1 : ℝ) ^ 2 :=
              boundaryFiberAverage_heightDifference_sq_free_wired
                ξ B hB v u hv hu
            _ = (torusHeightAt ξ.1 u.1 : ℝ) ^ 2 +
                (torusHeightAt ξ.1 v.1 : ℝ) ^ 2 := by ring
        rw [hnew, hold]
        nlinarith [mul_pos hau hav]
    · have hold :
          boundaryFiberAverage ξ B (fun h =>
            (boundarySignedHeight h u.1 - boundarySignedHeight h v.1) ^ 2) =
          (torusHeightAt ξ.1 u.1 : ℝ) ^ 2 +
            (torusHeightAt ξ.1 v.1 : ℝ) ^ 2 := by
        by_cases hv : ComponentTouches ξ B
            ((positiveSupportGraph ξ).connectedComponentMk v)
        · exact boundaryFiberAverage_heightDifference_sq_free_wired
            ξ B hB u v hu hv
        · exact boundaryFiberAverage_heightDifference_sq_free_free
            ξ B hB u v hu hv huv
      rw [hnew, hold]
      nlinarith [mul_pos hau hav]

end
end SquareIce.TorusLimit
