import SquareIce.TorusLimit.ActualComponentPotentialValues

/-!
# The source initial dyadic shell is bounded by its rooted unit cell

This closes the exceptional left endpoint in the source dyadic-energy
estimates. At `j = 0`, the actual finite candidate family is the odd-part of
`centeredFaceBox x 1`. Every represented active component is counted only
once, every candidate is a face in that unit cell, and its squared potential
is at most four. Consequently the actual `S₀` realization is at most
`4 * |Q₁(x)| = 36`, with the current finite candidate formulation of `Q₁`.

No positive-radius moment estimate or infinite-volume finiteness claim is
asserted, and no external probabilistic hypothesis is introduced.
-/

open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

local instance initialDyadicPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The source initial candidate box has exactly the unit-cell radius. -/
theorem rootedSeedCandidates_two_eq (x : Lattice) :
    rootedSeedCandidates x 2 = (centeredFaceBox x 1).filter OddFace := by
  simp [rootedSeedCandidates]

/-- The active quotient classes inject into odd faces of the rooted unit
cell: distinct classes have distinct chosen representatives because their
actual complementary components differ. -/
theorem rootedInitialCount_le_card_oddUnitCell (h : Lattice → ℤ) (x : Lattice) :
    rootedShellCount h (rootedSeedCandidates x 2) x 0 2 ≤
      ((centeredFaceBox x 1).filter OddFace).card := by
  calc
    rootedShellCount h (rootedSeedCandidates x 2) x 0 2 ≤
        (rootedSeedCandidates x 2).card :=
      rootedShellCount_le_card_seeds h (rootedSeedCandidates x 2) x 0 2
    _ = ((centeredFaceBox x 1).filter OddFace).card := by
      rw [rootedSeedCandidates_two_eq x]

/-- The duplicate-free initial rooted count is at most the full unit-cell
cardinality. The coarser full-cell count is deliberate: it gives the source
constant `4 * |Q₁(x)|` without a parity case split. -/
theorem rootedInitialCount_le_card_unitCell (h : Lattice → ℤ) (x : Lattice) :
    rootedShellCount h (rootedSeedCandidates x 2) x 0 2 ≤
      (centeredFaceBox x 1).card := by
  calc
    rootedShellCount h (rootedSeedCandidates x 2) x 0 2 ≤
        ((centeredFaceBox x 1).filter OddFace).card :=
      rootedInitialCount_le_card_oddUnitCell h x
    _ ≤ (centeredFaceBox x 1).card := Finset.card_filter_le _ _

/-- **Initial source-scale estimate.** For the actual finite candidate
realization, `S₀(x) ≤ 4 |Q₁(x)|` with `Q₁(x) = centeredFaceBox x 1`. -/
theorem sourceDyadicEnergy_zero_le_four_mul_card_unitCell
    (h : Lattice → ℤ) (x : Lattice) :
    sourceDyadicEnergy h x 0 ≤ 4 * ((centeredFaceBox x 1).card : ℝ) := by
  rw [sourceDyadicEnergy_zero]
  calc
    rootedShellEnergy h (rootedSeedCandidates x 2) x 0 2 ≤
        4 * (rootedShellCount h (rootedSeedCandidates x 2) x 0 2 : ℝ) :=
      rootedShellEnergy_candidates_le_four_mul_count h x 2 0 2
    _ ≤ 4 * ((centeredFaceBox x 1).card : ℝ) := by
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast rootedInitialCount_le_card_unitCell h x) (by norm_num)

/-- The numerical form of the source initial estimate: the unit cell has
`3² = 9` faces, hence every initial dyadic energy is at most `36`. -/
theorem sourceDyadicEnergy_zero_le_thirtySix (h : Lattice → ℤ) (x : Lattice) :
    sourceDyadicEnergy h x 0 ≤ 36 := by
  calc
    sourceDyadicEnergy h x 0 ≤ 4 * ((centeredFaceBox x 1).card : ℝ) :=
      sourceDyadicEnergy_zero_le_four_mul_card_unitCell h x
    _ = 36 := by norm_num

/-- The left-endpoint moment is therefore uniformly bounded on every actual
finite-volume wired law. This is only the exceptional `j = 0` conclusion; no
bound for the positive-index shells or their rooted counts is implied. -/
theorem integral_positiveBoundaryZeroWinding_sourceInitialDyadicEnergy_moment_le
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (x : Lattice) (p : ℕ) :
    (∫ ω, (sourceDyadicEnergy (normalizedHeight (periodicLift ω.1.1))
        x 0) ^ p ∂positiveBoundaryZeroWindingMeasure n B) ≤ (36 : ℝ) ^ p := by
  calc
    (∫ ω, (sourceDyadicEnergy (normalizedHeight (periodicLift ω.1.1))
        x 0) ^ p ∂positiveBoundaryZeroWindingMeasure n B) ≤
        ∫ _ω, (36 : ℝ) ^ p ∂positiveBoundaryZeroWindingMeasure n B := by
      apply integral_mono Integrable.of_finite (integrable_const _)
      intro ω
      have hnonneg : 0 ≤ sourceDyadicEnergy
          (normalizedHeight (periodicLift ω.1.1)) x 0 := by
        rw [sourceDyadicEnergy_zero]
        exact rootedShellEnergy_nonneg _ _ _ _ _
      exact pow_le_pow_left₀ hnonneg
        (sourceDyadicEnergy_zero_le_thirtySix
          (normalizedHeight (periodicLift ω.1.1)) x) p
    _ = (36 : ℝ) ^ p := by simp

end
end SquareIce.TorusLimit
