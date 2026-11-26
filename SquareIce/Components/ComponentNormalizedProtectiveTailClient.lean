import SquareIce.Components.ComponentNormalizedProtectiveTail
import SquareIce.Components.ActualSingletonBandSignClient

/-!
# A nonconstant client of the normalized protective-tail interface

The existing sixteen-environment four-torus translation orbit has twelve
samples whose marked component is a singleton.  On each of them the one-copy
normalisation is exactly one, the value at the origin vanishes, and the
normalized increment from the origin to the marked seed has square one.  The
same sample family is used with the protective bound at that nonzero
separation.

This is a local non-vacuity check on an actual square-ice model, not a Gibbs,
full-plane component-law, circuit-tail, or global sign-law assertion.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

namespace SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTailClient

open SquareIce Components InfiniteVolume ComponentBandBridge
open SquareIce.FiniteOrbitExample
open SquareIce.Environment.Torus
open ProtectiveTail

noncomputable section

private lemma origin_ne_seed : (0 : Lattice) ≠ seed := by
  intro h
  have h1 := congrArg Prod.fst h
  norm_num [seed] at h1

private lemma component_singleton {z : Vertex 4} (hz : ¬ nonSingleton z) :
    complementComponent (normalizedHeight (sampleEnv z)) seed = {seed} := by
  rw [normalizedHeight_sampleEnv]
  exact component_eq_singleton_of_not_nonSingleton hz

private lemma active_components_singleton {z : Vertex 4} (hz : ¬ nonSingleton z) :
    actualBand.components seed (sampleEnv z) = {()} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨actualBand.mem_components.mpr
    ((isActiveAt_seed_iff_not_nonSingleton z).mpr hz), ?_⟩
  intro i _hi
  exact Subsingleton.elim i ()

/-- On every singleton sample the one-copy normalized value at the marked seed
is exactly the original physical signed band value. -/
theorem normalizedValue_sample_singleton {z : Vertex 4} (hz : ¬ nonSingleton z) :
    AEActualBandData.normalizedValue actualBand seed (sampleEnv z) =
      actualBand.value seed (sampleEnv z) := by
  have hcomp := component_singleton hz
  have hcomponents := active_components_singleton hz
  have hmult : componentMultiplicity (normalizedHeight (sampleEnv z)) seed = 1 := by
    unfold componentMultiplicity
    rw [hcomp]
    simp
  rw [AEActualBandData.normalizedValue, hcomponents]
  simp only [Finset.sum_singleton]
  unfold normalizedSummand AEActualBandData.saturatedSummand
  simp only [actualBand_seed]
  rw [hmult]
  norm_num [AEActualBandData.value, hcomponents]

/-- The singleton support is disjoint from the origin, so there is no active
component in the normalized value at zero. -/
theorem normalizedValue_sample_origin {z : Vertex 4} (hz : ¬ nonSingleton z) :
    AEActualBandData.normalizedValue actualBand (0 : Lattice) (sampleEnv z) = 0 := by
  have hcomp := component_singleton hz
  have hcomponents : actualBand.components (0 : Lattice) (sampleEnv z) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hC, hp, _hl, _hu⟩ := actualBand.mem_components.mp hi
    have hi0 : i = () := Subsingleton.elim i ()
    subst i
    simp only [actualBand_seed] at hC hp
    have hzero := ComponentBandBridge.componentPotential_eq_zero_of_ne_of_singleton
      odd_seed hC hcomp origin_ne_seed
    exact hp hzero
  rw [AEActualBandData.normalizedValue, hcomponents]
  simp

/-- Every singleton sample gives a genuinely nonzero normalized increment:
its square is exactly one. -/
theorem normalizedIncrement_sample_sq {z : Vertex 4} (hz : ¬ nonSingleton z) :
    normalizedIncrement actualBand seed (sampleEnv z) ^ 2 = 1 := by
  unfold normalizedIncrement
  rw [normalizedValue_sample_singleton hz, normalizedValue_sample_origin hz,
    sub_zero]
  exact value_sq_of_not_nonSingleton hz

/-- An explicit charged sample whose normalized increment at separation
`seed ≠ 0` does not vanish. -/
theorem normalizedIncrement_explicitSample_ne_zero :
    normalizedIncrement actualBand seed (sampleEnv (0, 1)) ≠ 0 := by
  have hz : ¬ nonSingleton (0, 1) := by decide +kernel
  intro hzero
  have hs := normalizedIncrement_sample_sq hz
  rw [hzero] at hs
  norm_num at hs

/-- The marked face is a nonzero separation from the origin. -/
theorem marked_seed_ne_zero : seed ≠ (0 : Lattice) :=
  Ne.symm origin_ne_seed

/-- Direct model-level use of the protective bound with the full native
protective event on the same actual orbit law. -/
theorem integral_orbit_normalizedIncrement_sq_le :
    (∫ ω, normalizedIncrement actualBand seed ω ^ 2 ∂model.π) ≤
      Real.sqrt (∫ ω, normalizedIncrement actualBand seed ω ^ 4 ∂model.π) *
        Real.sqrt (model.π.real {ω | ShellConstantAt actualBand seed ω}ᶜ) := by
  exact integral_normalizedIncrement_sq_le actualBand seed
    (measurableSet_shellConstantAt actualBand seed) (fun _ h => h)

end
end SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTailClient
