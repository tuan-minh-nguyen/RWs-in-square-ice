import SquareIce.TorusLimit.WiredRootedShellMomentInput

/-!
# Actual small-scale rooted moments on wired square ice

This file proves the deterministic finite-box part of the source same-scale
count estimate for the duplicate-free `sourceSameScaleCount`, and transports
it to the actual positively wired zero-winding square-ice law.  The constant
`127^2 = 16129` is uniform in the torus size, boundary set, root and
`1 ≤ t < 32`; all natural moments and all tilts with base at least one are
bounded by the corresponding power.

The large-scale estimate (`32 ≤ t`) is not asserted.  It still requires the
actual alternating-crossing interface and its DKKLM probability bound.  No
radius exponent or unspecified positive constant is introduced here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false

local instance rootedSmallScalePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The elementary candidate-box bound at scale `t`. -/
noncomputable def sourceBoxBound (t : ℝ) : ℕ :=
  (2 * ⌈2 * t - 1⌉₊ + 1) ^ 2

/-- The source small-scale constant, exactly `127^2 = 16129`. -/
def sourceSmallScaleBound : ℕ := 127 ^ 2

@[simp] lemma sourceSmallScaleBound_eq : sourceSmallScaleBound = 16129 := by
  norm_num [sourceSmallScaleBound]

/-- Filtering the explicit odd-face candidate box cannot increase its exact
square cardinality. -/
theorem card_rootedSeedCandidates_le (x : Lattice) (L : ℝ) :
    (rootedSeedCandidates x L).card ≤ (2 * ⌈L - 1⌉₊ + 1) ^ 2 := by
  calc
    (rootedSeedCandidates x L).card ≤ (centeredFaceBox x ⌈L - 1⌉₊).card :=
      Finset.card_filter_le _ _
    _ = (2 * ⌈L - 1⌉₊ + 1) ^ 2 := card_centeredFaceBox x _

/-- An exact deterministic bound for the actual source-rooted count, using its
quotient by equal components rather than an overcount of finite components. -/
theorem sourceSameScaleCount_le_box (h : Lattice → ℤ) (x : Lattice) (t : ℝ) :
    sourceSameScaleCount h x t ≤ sourceBoxBound t := by
  unfold sourceSameScaleCount sourceBoxBound
  exact (rootedShellCount_le_card_seeds h (rootedSeedCandidates x (2 * t)) x t
    (2 * t)).trans (card_rootedSeedCandidates_le x (2 * t))

/-- The candidate box and hence the actual rooted count are uniformly bounded
throughout the paper's small-scale regime. -/
theorem sourceBoxBound_le_small {t : ℝ} (_ht : 1 ≤ t) (hts : t < 32) :
    sourceBoxBound t ≤ sourceSmallScaleBound := by
  have hceil : ⌈2 * t - 1⌉₊ ≤ 63 := by
    apply Nat.ceil_le.mpr
    norm_num
    linarith
  unfold sourceBoxBound sourceSmallScaleBound
  exact Nat.pow_le_pow_left (by omega) 2

/-- Pointwise small-scale bound for the literal source `N_t(x)` realization. -/
theorem sourceSameScaleCount_le_small (h : Lattice → ℤ) (x : Lattice) {t : ℝ}
    (ht : 1 ≤ t) (hts : t < 32) :
    sourceSameScaleCount h x t ≤ sourceSmallScaleBound :=
  (sourceSameScaleCount_le_box h x t).trans (sourceBoxBound_le_small ht hts)

/-- Exact weighted-moment comparison for the actual same-scale count.  The
normalization is the literal sum of `2^k` absolute-profile weights. -/
theorem positiveBoundaryWeight_sourceSameScaleCount_moment_le_box
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (x : Lattice) (t : ℝ) (p : ℕ) :
    (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ *
        (sourceSameScaleCount ξ.1.1.1.1 x t : ℝ) ^ p) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ ≤
      (sourceBoxBound t : ℝ) ^ p := by
  have hZ : 0 < ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ :=
    positiveBoundaryWeight_sum_pos_of_zeroWinding n B
  apply (div_le_iff₀ hZ).2
  calc
    (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ *
        (sourceSameScaleCount ξ.1.1.1.1 x t : ℝ) ^ p) ≤
        ∑ ξ : PositiveBoundaryProfile n B,
          positiveBoundaryWeight ξ * (sourceBoxBound t : ℝ) ^ p := by
      apply Finset.sum_le_sum
      intro ξ _hξ
      apply mul_le_mul_of_nonneg_left _ (positiveBoundaryWeight_pos ξ).le
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      exact_mod_cast sourceSameScaleCount_le_box ξ.1.1.1.1 x t
    _ = (sourceBoxBound t : ℝ) ^ p *
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ξ _hξ
      ring

/-- Every natural moment of the actual source-rooted count on the wired
zero-winding square-ice sector has the exact candidate-box upper bound. -/
theorem integral_positiveBoundaryZeroWinding_sourceSameScaleCount_moment_le_box
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (x : Lattice) (t : ℝ) (p : ℕ) :
    (∫ ω, (sourceSameScaleCount (normalizedHeight (periodicLift ω.1.1))
        x t : ℝ) ^ p ∂positiveBoundaryZeroWindingMeasure n B) ≤
      (sourceBoxBound t : ℝ) ^ p := by
  rw [integral_positiveBoundaryZeroWinding_sourceSameScaleCount_moment]
  exact positiveBoundaryWeight_sourceSameScaleCount_moment_le_box n B x t p

/-- **Small-scale uniform moments.**  For `1 ≤ t < 32`, every natural moment
of the actual source count is bounded by the explicit constant `16129^p`,
independently of the finite torus, positive boundary and root. -/
theorem integral_positiveBoundaryZeroWinding_sourceSameScaleCount_small_moment
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (x : Lattice) {t : ℝ} (ht : 1 ≤ t) (hts : t < 32) (p : ℕ) :
    (∫ ω, (sourceSameScaleCount (normalizedHeight (periodicLift ω.1.1))
        x t : ℝ) ^ p ∂positiveBoundaryZeroWindingMeasure n B) ≤
      (sourceSmallScaleBound : ℝ) ^ p := by
  calc
    (∫ ω, (sourceSameScaleCount (normalizedHeight (periodicLift ω.1.1))
        x t : ℝ) ^ p ∂positiveBoundaryZeroWindingMeasure n B) ≤
        (sourceBoxBound t : ℝ) ^ p :=
      integral_positiveBoundaryZeroWinding_sourceSameScaleCount_moment_le_box
        n B x t p
    _ ≤ (sourceSmallScaleBound : ℝ) ^ p := by
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      exact_mod_cast sourceBoxBound_le_small ht hts

/-- The first actual source `N_t` moment in the small-scale regime, with the
numerical constant displayed. -/
theorem integral_positiveBoundaryZeroWinding_sourceSameScaleCount_small_first_moment
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (x : Lattice) {t : ℝ} (ht : 1 ≤ t) (hts : t < 32) :
    (∫ ω, (sourceSameScaleCount (normalizedHeight (periodicLift ω.1.1))
        x t : ℝ) ∂positiveBoundaryZeroWindingMeasure n B) ≤ 16129 := by
  simpa using
    (integral_positiveBoundaryZeroWinding_sourceSameScaleCount_small_moment
      n B x ht hts 1)

/-- Exact weighted-tilt comparison at every scale, for every tilt base at least
one. -/
theorem positiveBoundaryWeight_sourceSameScaleCount_tilt_le_box
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (x : Lattice) (t : ℝ) {q : ℝ} (hq : 1 ≤ q) :
    (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ *
        q ^ sourceSameScaleCount ξ.1.1.1.1 x t) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ ≤
      q ^ sourceBoxBound t := by
  have hZ : 0 < ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ :=
    positiveBoundaryWeight_sum_pos_of_zeroWinding n B
  apply (div_le_iff₀ hZ).2
  calc
    (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ *
        q ^ sourceSameScaleCount ξ.1.1.1.1 x t) ≤
        ∑ ξ : PositiveBoundaryProfile n B,
          positiveBoundaryWeight ξ * q ^ sourceBoxBound t := by
      apply Finset.sum_le_sum
      intro ξ _hξ
      apply mul_le_mul_of_nonneg_left _ (positiveBoundaryWeight_pos ξ).le
      exact pow_le_pow_right₀ hq (sourceSameScaleCount_le_box ξ.1.1.1.1 x t)
    _ = q ^ sourceBoxBound t *
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ξ _hξ
      ring

/-- The actual wired-rooted exponential tilt is bounded by the explicit box
bound. -/
theorem integral_positiveBoundaryZeroWinding_sourceSameScaleCount_tilt_le_box
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (x : Lattice) (t : ℝ) {q : ℝ} (hq : 1 ≤ q) :
    (∫ ω, q ^ sourceSameScaleCount (normalizedHeight (periodicLift ω.1.1))
        x t ∂positiveBoundaryZeroWindingMeasure n B) ≤ q ^ sourceBoxBound t := by
  unfold sourceSameScaleCount
  rw [integral_positiveBoundaryZeroWinding_rootedShellCount_tilt]
  exact positiveBoundaryWeight_sourceSameScaleCount_tilt_le_box n B x t hq

/-- Small-scale exponential control on the actual source-rooted count. -/
theorem integral_positiveBoundaryZeroWinding_sourceSameScaleCount_small_tilt
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (x : Lattice) {t : ℝ} (ht : 1 ≤ t) (hts : t < 32)
    {q : ℝ} (hq : 1 ≤ q) :
    (∫ ω, q ^ sourceSameScaleCount (normalizedHeight (periodicLift ω.1.1))
        x t ∂positiveBoundaryZeroWindingMeasure n B) ≤
      q ^ sourceSmallScaleBound := by
  calc
    (∫ ω, q ^ sourceSameScaleCount (normalizedHeight (periodicLift ω.1.1))
        x t ∂positiveBoundaryZeroWindingMeasure n B) ≤ q ^ sourceBoxBound t :=
      integral_positiveBoundaryZeroWinding_sourceSameScaleCount_tilt_le_box
        n B x t hq
    _ ≤ q ^ sourceSmallScaleBound :=
      pow_le_pow_right₀ hq (sourceBoxBound_le_small ht hts)

/-- Finite discrete wired indicators are integrable, with the uniform bound
one. -/
lemma integrable_rootedPropIndicator {n : ℕ} [NeZero n] {B : Set (Vertex n)}
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (P : PositiveBoundaryZeroWindingEnvironment n B → Prop) [DecidablePred P] :
    Integrable (fun ω => if P ω then (1 : ℝ) else 0)
      (positiveBoundaryZeroWindingMeasure n B) := by
  apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
  filter_upwards [] with ω
  by_cases hω : P ω <;> simp [hω]

/-- **Actual small-scale exponential tail.**  For every rate `ρ > 0`, the
literal real probability of `{m ≤ N_t(x)}` is at most
`exp (ρ * 16129) * exp (-ρ * m)` throughout `1 ≤ t < 32`.  Above `16129` the
event is empty; below it the estimate follows from probability at most one. -/
theorem integral_positiveBoundaryZeroWinding_sourceSameScaleCount_small_tail
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (x : Lattice) {t : ℝ} (ht : 1 ≤ t) (hts : t < 32)
    (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ ω, (if m ≤ sourceSameScaleCount (normalizedHeight (periodicLift ω.1.1))
        x t then (1 : ℝ) else 0) ∂positiveBoundaryZeroWindingMeasure n B) ≤
      Real.exp (ρ * (sourceSmallScaleBound : ℝ)) * Real.exp (-ρ * (m : ℝ)) := by
  let I : ℝ := ∫ ω, (if m ≤ sourceSameScaleCount
      (normalizedHeight (periodicLift ω.1.1)) x t then (1 : ℝ) else 0)
      ∂positiveBoundaryZeroWindingMeasure n B
  have hIle : I ≤ 1 := by
    dsimp only [I]
    calc
      (∫ ω, (if m ≤ sourceSameScaleCount (normalizedHeight (periodicLift ω.1.1))
          x t then (1 : ℝ) else 0) ∂positiveBoundaryZeroWindingMeasure n B) ≤
          ∫ _ω : PositiveBoundaryZeroWindingEnvironment n B, (1 : ℝ)
            ∂positiveBoundaryZeroWindingMeasure n B := by
        apply integral_mono_ae
          (integrable_rootedPropIndicator
            (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
              m ≤ sourceSameScaleCount (normalizedHeight (periodicLift ω.1.1)) x t))
          (integrable_const 1)
        filter_upwards [] with ω
        by_cases hω : m ≤ sourceSameScaleCount
          (normalizedHeight (periodicLift ω.1.1)) x t <;> simp [hω]
      _ = 1 := by simp
  change I ≤ _
  by_cases hm : m ≤ sourceSmallScaleBound
  · have hexp : (1 : ℝ) ≤ Real.exp (ρ * (sourceSmallScaleBound : ℝ)) *
        Real.exp (-ρ * (m : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have hmreal : (m : ℝ) ≤ (sourceSmallScaleBound : ℝ) := by exact_mod_cast hm
      nlinarith
    exact hIle.trans hexp
  · have hIzero : I = 0 := by
      dsimp only [I]
      apply integral_eq_zero_of_ae
      filter_upwards [] with ω
      have hcount := sourceSameScaleCount_le_small
        (normalizedHeight (periodicLift ω.1.1)) x ht hts
      have hn : ¬ m ≤ sourceSameScaleCount
          (normalizedHeight (periodicLift ω.1.1)) x t := by omega
      simp [hn]
    rw [hIzero]
    positivity

end
end SquareIce.TorusLimit
