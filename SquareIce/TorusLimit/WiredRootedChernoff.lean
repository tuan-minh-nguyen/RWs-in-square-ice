import SquareIce.TorusLimit.WiredRootedSmallScaleMoment

/-!
# Exact Chernoff tails for the actual wired rooted count

For the literal `sourceSameScaleCount` on a positively wired zero-winding
square-ice law, Markov's inequality applied to `q ^ N` gives
`P (m ≤ N) ≤ q ^ (-m) * E [q ^ N]` for every real `q ≥ 1`. The right-hand
moment is kept as an exact weighted sum over absolute profiles. This uses no
independence, FKG, small-scale box bound, or volume-cardinality estimate.

The remaining large-scale task is precisely to control that generating
function (or to replace it by the source's nested alternating-crossing
interface). No uniform exponential tail is asserted here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

/-- Pointwise comparison underlying the exponential Markov step. The count
is the actual periodic-lift source count; no deterministic bound on it is
used. -/
lemma pow_mul_sourceCountIndicator_le
    {n : ℕ} [NeZero n] {B : Set (Vertex n)}
    (ω : PositiveBoundaryZeroWindingEnvironment n B)
    (x : Lattice) (t : ℝ) (m : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    q ^ m * (if m ≤ sourceSameScaleCount
        (normalizedHeight (periodicLift ω.1.1)) x t then (1 : ℝ) else 0) ≤
      q ^ sourceSameScaleCount (normalizedHeight (periodicLift ω.1.1)) x t := by
  by_cases hm : m ≤ sourceSameScaleCount
      (normalizedHeight (periodicLift ω.1.1)) x t
  · simp only [hm, if_true, mul_one]
    exact pow_le_pow_right₀ hq hm
  · simp only [hm, if_false, mul_zero]
    positivity

/-- **Exact all-scale Chernoff tail on actual wired square ice.** For every
`q ≥ 1`, the real probability of the literal event `{m ≤ N_t(x)}` is bounded
by `q ^ (-m)` times the actual `q`-tilt of the duplicate-free rooted count.
The statement is uniform in the torus, positive wiring, root and scale: it
makes no boundedness assertion about the tilt itself. -/
theorem integral_positiveBoundaryZeroWinding_sourceSameScaleCount_chernoff
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (x : Lattice) (t : ℝ) (m : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    (∫ ω, (if m ≤ sourceSameScaleCount
        (normalizedHeight (periodicLift ω.1.1)) x t then (1 : ℝ) else 0)
      ∂positiveBoundaryZeroWindingMeasure n B) ≤
    (∫ ω, q ^ sourceSameScaleCount
        (normalizedHeight (periodicLift ω.1.1)) x t
      ∂positiveBoundaryZeroWindingMeasure n B) / q ^ m := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hqpow : 0 < q ^ m := pow_pos hq0 m
  have hleft : Integrable (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
      q ^ m * (if m ≤ sourceSameScaleCount
        (normalizedHeight (periodicLift ω.1.1)) x t then (1 : ℝ) else 0))
      (positiveBoundaryZeroWindingMeasure n B) :=
    (integrable_rootedPropIndicator _).const_mul _
  have hright : Integrable (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
      q ^ sourceSameScaleCount (normalizedHeight (periodicLift ω.1.1)) x t)
      (positiveBoundaryZeroWindingMeasure n B) := Integrable.of_finite
  apply (le_div_iff₀ hqpow).2
  rw [mul_comm]
  calc
    q ^ m * (∫ ω, (if m ≤ sourceSameScaleCount
          (normalizedHeight (periodicLift ω.1.1)) x t then (1 : ℝ) else 0)
        ∂positiveBoundaryZeroWindingMeasure n B) =
        ∫ ω, q ^ m * (if m ≤ sourceSameScaleCount
          (normalizedHeight (periodicLift ω.1.1)) x t then (1 : ℝ) else 0)
        ∂positiveBoundaryZeroWindingMeasure n B := by rw [integral_const_mul]
    _ ≤ ∫ ω, q ^ sourceSameScaleCount
          (normalizedHeight (periodicLift ω.1.1)) x t
        ∂positiveBoundaryZeroWindingMeasure n B := by
      apply integral_mono_ae hleft hright
      filter_upwards [] with ω
      exact pow_mul_sourceCountIndicator_le ω x t m hq

/-- The same inequality with the actual tilt expanded as the exact
`2 ^ card FreeComponent` weighted profile numerator. In particular, the
remaining bound is not the total finite-component count or a torus-volume
bound: it is precisely the source-rooted count generating function. -/
theorem integral_positiveBoundaryZeroWinding_sourceSameScaleCount_chernoff_weighted
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (x : Lattice) (t : ℝ) (m : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    (∫ ω, (if m ≤ sourceSameScaleCount
        (normalizedHeight (periodicLift ω.1.1)) x t then (1 : ℝ) else 0)
      ∂positiveBoundaryZeroWindingMeasure n B) ≤
    ((∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ *
        q ^ sourceSameScaleCount ξ.1.1.1.1 x t) /
      ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ) / q ^ m := by
  have htilt :
      (∫ ω, q ^ sourceSameScaleCount
          (normalizedHeight (periodicLift ω.1.1)) x t
        ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ *
        q ^ sourceSameScaleCount ξ.1.1.1.1 x t) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
    unfold sourceSameScaleCount
    exact integral_positiveBoundaryZeroWinding_rootedShellCount_tilt
      n B (rootedSeedCandidates x (2 * t)) x t (2 * t) q
  rw [← htilt]
  exact integral_positiveBoundaryZeroWinding_sourceSameScaleCount_chernoff
    n B x t m hq

/-- Direct numerical checker at tilt `q = 2`, retaining the exact generating
function. No unspecified positive constant is introduced. -/
theorem integral_positiveBoundaryZeroWinding_sourceSameScaleCount_chernoff_two
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (x : Lattice) (t : ℝ) (m : ℕ) :
    (∫ ω, (if m ≤ sourceSameScaleCount
        (normalizedHeight (periodicLift ω.1.1)) x t then (1 : ℝ) else 0)
      ∂positiveBoundaryZeroWindingMeasure n B) ≤
    (∫ ω, (2 : ℝ) ^ sourceSameScaleCount
        (normalizedHeight (periodicLift ω.1.1)) x t
      ∂positiveBoundaryZeroWindingMeasure n B) / (2 : ℝ) ^ m := by
  exact integral_positiveBoundaryZeroWinding_sourceSameScaleCount_chernoff
    n B x t m (by norm_num)

end
end SquareIce.TorusLimit
