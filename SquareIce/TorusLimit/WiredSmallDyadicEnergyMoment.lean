import SquareIce.TorusLimit.SourceInitialDyadicCell
import SquareIce.TorusLimit.WiredRootedSmallScaleMoment

/-!
# Small positive dyadic-energy moments on actual wired square ice

The positive source shells satisfy `S_j ≤ 4 * N_{2^j}` for the literal
zero-on-infinite actual component potential. Combining this with the proved
small-scale count box gives an explicit pointwise bound for every dyadic index
whose lower scale is below `32`, hence for exactly `j = 0, …, 4`. The bound
is transported to every natural moment of the actual `2^k`-weighted wired
zero-winding square-ice measure.

Only these small shells are treated. No large-scale crossing tail,
infinite-volume limit, or complete omitted-radius estimate is asserted.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false

/-- The common explicit small-dyadic bound, `4 * 127^2`. -/
def sourceSmallDyadicEnergyBound : ℕ := 4 * sourceSmallScaleBound

@[simp] theorem sourceSmallDyadicEnergyBound_eq :
    sourceSmallDyadicEnergyBound = 64516 := by
  norm_num [sourceSmallDyadicEnergyBound, sourceSmallScaleBound]

/-- The lower scale `2^j` is below the source small-scale threshold exactly
for the five indices `j ≤ 4`. -/
theorem pow_two_lt_thirtyTwo_iff_index_le_four (j : ℕ) :
    (2 : ℝ) ^ j < 32 ↔ j ≤ 4 := by
  constructor
  · intro hj
    by_contra hle
    have hfive : 5 ≤ j := by omega
    have hlarge : (2 : ℝ) ^ 5 ≤ 2 ^ j :=
      pow_le_pow_right₀ (by norm_num) hfive
    norm_num at hlarge
    linarith
  · intro hj
    interval_cases j <;> norm_num

/-- Nonnegativity of both literal source dyadic-energy branches. -/
theorem sourceDyadicEnergy_nonneg (h : Lattice → ℤ) (x : Lattice) (j : ℕ) :
    0 ≤ sourceDyadicEnergy h x j := by
  by_cases hj : j = 0
  · subst j
    rw [sourceDyadicEnergy_zero]
    exact rootedShellEnergy_nonneg _ _ _ _ _
  · rw [sourceDyadicEnergy, if_neg hj]
    exact rootedShellEnergy_nonneg _ _ _ _ _

/-- Pointwise bound for a positive small dyadic shell. The source potential
bound contributes exactly the factor four; no probability input is used. -/
theorem sourceDyadicEnergy_succ_le_small
    (h : Lattice → ℤ) (x : Lattice) (j : ℕ)
    (hj : (2 : ℝ) ^ (j + 1) < 32) :
    sourceDyadicEnergy h x (j + 1) ≤ sourceSmallDyadicEnergyBound := by
  calc
    sourceDyadicEnergy h x (j + 1) ≤
        4 * (sourceSameScaleCount h x (2 ^ (j + 1)) : ℝ) :=
      sourceDyadicEnergy_succ_le_four_mul_sourceSameScaleCount h x j
    _ ≤ 4 * (sourceSmallScaleBound : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact_mod_cast sourceSameScaleCount_le_small h x
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hj
    _ = sourceSmallDyadicEnergyBound := by
      norm_num [sourceSmallDyadicEnergyBound]

/-- All five small dyadic shells have the common explicit pointwise bound.
The initial shell uses its sharper bound `36`. -/
theorem sourceDyadicEnergy_le_small
    (h : Lattice → ℤ) (x : Lattice) {j : ℕ}
    (hj : (2 : ℝ) ^ j < 32) :
    sourceDyadicEnergy h x j ≤ sourceSmallDyadicEnergyBound := by
  cases j with
  | zero =>
      exact (sourceDyadicEnergy_zero_le_thirtySix h x).trans
        (by norm_num [sourceSmallDyadicEnergyBound, sourceSmallScaleBound])
  | succ j => exact sourceDyadicEnergy_succ_le_small h x j hj

/-- Equivalent index form of the common small-shell pointwise estimate. -/
theorem sourceDyadicEnergy_le_of_index_le_four
    (h : Lattice → ℤ) (x : Lattice) {j : ℕ} (hj : j ≤ 4) :
    sourceDyadicEnergy h x j ≤ sourceSmallDyadicEnergyBound :=
  sourceDyadicEnergy_le_small h x ((pow_two_lt_thirtyTwo_iff_index_le_four j).mpr hj)

/-- **Actual small-scale dyadic-energy moments.** On every nonempty finite
positively-wired zero-winding square-ice ensemble, every natural moment of
the literal source `S_j` realization is at most `64516^p` whenever `j ≤ 4`.
The torus size, boundary set and root are unrestricted. -/
theorem integral_positiveBoundaryZeroWinding_sourceSmallDyadicEnergy_moment_le
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (x : Lattice) {j : ℕ} (hj : j ≤ 4) (p : ℕ) :
    (∫ ω, (sourceDyadicEnergy (normalizedHeight (periodicLift ω.1.1))
        x j) ^ p ∂positiveBoundaryZeroWindingMeasure n B) ≤
      (sourceSmallDyadicEnergyBound : ℝ) ^ p := by
  calc
    (∫ ω, (sourceDyadicEnergy (normalizedHeight (periodicLift ω.1.1))
        x j) ^ p ∂positiveBoundaryZeroWindingMeasure n B) ≤
        ∫ _ω : PositiveBoundaryZeroWindingEnvironment n B,
          (sourceSmallDyadicEnergyBound : ℝ) ^ p
          ∂positiveBoundaryZeroWindingMeasure n B := by
      apply integral_mono Integrable.of_finite (integrable_const _)
      intro ω
      exact pow_le_pow_left₀
        (sourceDyadicEnergy_nonneg (normalizedHeight (periodicLift ω.1.1)) x j)
        (sourceDyadicEnergy_le_of_index_le_four
          (normalizedHeight (periodicLift ω.1.1)) x hj) p
    _ = (sourceSmallDyadicEnergyBound : ℝ) ^ p := by simp

/-- The numerical first-moment consequence on the five small shells. -/
theorem integral_positiveBoundaryZeroWinding_sourceSmallDyadicEnergy_first_moment_le
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (x : Lattice) {j : ℕ} (hj : j ≤ 4) :
    (∫ ω, sourceDyadicEnergy (normalizedHeight (periodicLift ω.1.1))
        x j ∂positiveBoundaryZeroWindingMeasure n B) ≤ 64516 := by
  simpa using
    (integral_positiveBoundaryZeroWinding_sourceSmallDyadicEnergy_moment_le
      n B x hj 1)

end
end SquareIce.TorusLimit
