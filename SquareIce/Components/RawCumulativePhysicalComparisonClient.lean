/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.RawCumulativePhysicalComparison
import SquareIce.Components.RawComponentConditionalMomentsClient

/-!
# Positive-cutoff cumulative raw/normalized client

The accepted four-mark component supplies a nonvacuous finite-environment
client. At its actual positive native level `k ≥ 2`, the cumulative field
through `k` has exactly sixteen times the normalized sign-averaged second
moment. Levels below `k` vanish by dyadic-band uniqueness, rather than by a
cutoff-zero argument. The strict excess persists after cumulation. This local
factor is not asserted for any other component or for any response matrix.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.RawCumulativePhysicalComparison.Client

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open RawComponentConditionalMoments
open RawComponentConditionalMoments.Client
open CompatibleO1
open SquareIce.TorusLimit
open SquareIce.FiniteOrbitExample
open SquareIce.Environment SquareIce.Environment.Torus
open CrossingFirstMoment.OrbitFiniteEnergy
open CrossingFirstMoment.OrbitFiniteEnergy.FourData
open InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client
open InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.Client

noncomputable section

/-- Finite-cylinder cumulative raw band, retaining coherent physical signs at
all levels. -/
noncomputable def conditionalCumulativeRawBand (N : ℕ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) (ε : physicalComponents s hgood → Bool) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), conditionalRawBand (dyadicScale n) s hgood x ε

/-- Finite-cylinder cumulative one-copy band on the same sign coordinates. -/
noncomputable def conditionalCumulativeNormalizedBand (N : ℕ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) (ε : physicalComponents s hgood → Bool) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), conditionalNormalizedBand (dyadicScale n) s hgood x ε

/-- No other dyadic level is active on a mark of the selected four-mark
component. -/
theorem not_radiusActive_defectMarks_of_ne (i : defectMarks) {n : ℕ}
    (hn : n ≠ defectPositiveLevel) :
    ¬ RadiusActiveAt (dyadicScale n) i.1 seed (sampleEnv (0 : Vertex 4)) := by
  intro hactive
  apply hn
  exact AEActualBandData.isActiveAt_dyadicBand_unique
    FiniteOrbitExample.model orbitOddFiniteField i.1 seed (sampleEnv (0 : Vertex 4))
    hactive (radiusActive_defectMarks i)

/-- Raw cumulative collapse at the actual positive level. -/
theorem conditionalCumulativeRawBand_defect (ε : physicalComponents defectMarks
    goodSeeds_defectMarks → Bool) :
    conditionalCumulativeRawBand defectPositiveLevel defectMarks goodSeeds_defectMarks
      seed ε = conditionalRawBand (dyadicScale defectPositiveLevel) defectMarks
        goodSeeds_defectMarks seed ε := by
  classical
  unfold conditionalCumulativeRawBand
  apply Finset.sum_eq_single defectPositiveLevel
  · intro n _hn hne
    unfold conditionalRawBand
    apply Finset.sum_eq_zero
    intro i _hi
    rw [if_neg (not_radiusActive_defectMarks_of_ne i hne)]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

/-- Normalized cumulative collapse on exactly the same cylinder and signs. -/
theorem conditionalCumulativeNormalizedBand_defect
    (ε : physicalComponents defectMarks goodSeeds_defectMarks → Bool) :
    conditionalCumulativeNormalizedBand defectPositiveLevel defectMarks
      goodSeeds_defectMarks seed ε = conditionalNormalizedBand
        (dyadicScale defectPositiveLevel) defectMarks goodSeeds_defectMarks seed ε := by
  classical
  unfold conditionalCumulativeNormalizedBand
  apply Finset.sum_eq_single defectPositiveLevel
  · intro n _hn hne
    unfold conditionalNormalizedBand
    apply Finset.sum_eq_zero
    intro i _hi
    rw [if_neg (not_radiusActive_defectMarks_of_ne i hne)]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

/-- Raw cumulative second moment collapses to the selected positive band. -/
theorem expect_defect_conditionalCumulativeRawBand_sq :
    (𝔼 ε : physicalComponents defectMarks goodSeeds_defectMarks → Bool,
      (conditionalCumulativeRawBand defectPositiveLevel defectMarks
        goodSeeds_defectMarks seed ε) ^ 2) =
      𝔼 ε : physicalComponents defectMarks goodSeeds_defectMarks → Bool,
        (conditionalRawBand (dyadicScale defectPositiveLevel) defectMarks
          goodSeeds_defectMarks seed ε) ^ 2 := by
  apply Finset.expect_congr rfl
  intro ε _hε
  rw [conditionalCumulativeRawBand_defect]

/-- One-copy cumulative second moment collapses to the same band. -/
theorem expect_defect_conditionalCumulativeNormalizedBand_sq :
    (𝔼 ε : physicalComponents defectMarks goodSeeds_defectMarks → Bool,
      (conditionalCumulativeNormalizedBand defectPositiveLevel defectMarks
        goodSeeds_defectMarks seed ε) ^ 2) =
      𝔼 ε : physicalComponents defectMarks goodSeeds_defectMarks → Bool,
        (conditionalNormalizedBand (dyadicScale defectPositiveLevel) defectMarks
          goodSeeds_defectMarks seed ε) ^ 2 := by
  apply Finset.expect_congr rfl
  intro ε _hε
  rw [conditionalCumulativeNormalizedBand_defect]

/-- **Positive-cutoff exact cumulative factor.** The factor is the proved
local multiplicity response of the four-mark component, not a normalization
assumption. -/
theorem expect_defect_conditionalCumulativeRawBand_sq_eq_sixteen_mul :
    (𝔼 ε : physicalComponents defectMarks goodSeeds_defectMarks → Bool,
      (conditionalCumulativeRawBand defectPositiveLevel defectMarks
        goodSeeds_defectMarks seed ε) ^ 2) =
      16 * (𝔼 ε : physicalComponents defectMarks goodSeeds_defectMarks → Bool,
        (conditionalCumulativeNormalizedBand defectPositiveLevel defectMarks
          goodSeeds_defectMarks seed ε) ^ 2) := by
  rw [expect_defect_conditionalCumulativeRawBand_sq,
    expect_defect_conditionalCumulativeNormalizedBand_sq,
    expect_defect_conditionalRawBand_sq]

/-- The cumulative excess is strictly positive, so the factor client is not
vacuous and is not a cutoff-zero singleton restatement. -/
theorem expect_defect_conditionalCumulativeNormalizedBand_sq_lt_raw :
    (𝔼 ε : physicalComponents defectMarks goodSeeds_defectMarks → Bool,
      (conditionalCumulativeNormalizedBand defectPositiveLevel defectMarks
        goodSeeds_defectMarks seed ε) ^ 2) <
      𝔼 ε : physicalComponents defectMarks goodSeeds_defectMarks → Bool,
        (conditionalCumulativeRawBand defectPositiveLevel defectMarks
          goodSeeds_defectMarks seed ε) ^ 2 := by
  rw [expect_defect_conditionalCumulativeRawBand_sq,
    expect_defect_conditionalCumulativeNormalizedBand_sq]
  simpa only [pow_two, expect_conditionalRawBand_mul,
    expect_conditionalNormalizedBand_mul] using defect_componentMoment_lt_rawComponentMoment

/-- Bundled positive-cutoff nonvacuity witness. -/
theorem defectPositiveLevel_cumulative_client :
    2 ≤ defectPositiveLevel ∧ defectMarks.card = 4 ∧
      (𝔼 ε : physicalComponents defectMarks goodSeeds_defectMarks → Bool,
        (conditionalCumulativeNormalizedBand defectPositiveLevel defectMarks
          goodSeeds_defectMarks seed ε) ^ 2) <
        𝔼 ε : physicalComponents defectMarks goodSeeds_defectMarks → Bool,
          (conditionalCumulativeRawBand defectPositiveLevel defectMarks
            goodSeeds_defectMarks seed ε) ^ 2 := by
  exact ⟨two_le_defectPositiveLevel, defectMarks_card,
    expect_defect_conditionalCumulativeNormalizedBand_sq_lt_raw⟩

end

end SquareIce.ComponentBandBridge.RawCumulativePhysicalComparison.Client
