import SquareIce.TorusLimit.CanonicalSeedIndexedNestingObstruction
import SquareIce.Components.NonSingletonActualComponentSignsClient
import SquareIce.InfiniteVolume.NativeCumulativePhaseBlindnessClient

/-!
# Charged countermodel to canonical seed-indexed full nesting

The actual stationary four-torus translation orbit has a positive-measure
clopen cylinder on which the marked odd component is the same four-point set.
It also has the standard all-odd-component finiteness field.  The generic
forced-singleton theorem therefore refutes `DKKLMFullPlaneInterface` at every
dyadic scale, for every external-boundary record and in particular for the
canonical exhaustive exterior-circuit construction.

The countermodel is bounded and law-specific.  It says nothing against the
corrected physical-component interface already supplied by
`ae_exists_physicalGeometry_dkklm`, and proves no statement about the intended
balanced plane limit or about full O1.
-/

set_option warningAsError true

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Classical
open SquareIce Environment Environment.Torus

namespace SquareIce.ComponentBandBridge.AEActualBandData.SeedIndexedObstructionClient

open Components ComponentBandBridge ComponentTranslation InfiniteVolume TorusLimit
open SquareIce.FiniteOrbitExample
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client
open SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries

noncomputable section

/-- The actual saturated dyadic bands on the charged finite-orbit model. -/
noncomputable def orbitDyadicBand (n : ℕ) : AEActualBandData FiniteOrbitExample.model
    OddFaceIndex :=
  AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField n

/-- Their genuine seed-completeness proof. -/
theorem orbitDyadicBand_seedComplete (n : ℕ) : (orbitDyadicBand n).SeedComplete := by
  apply seedComplete_of_isSeedSaturated
  intro i
  rfl

/-- The canonical exhaustive exterior boundaries on the same orbit bands. -/
noncomputable def orbitCanonicalExternalBoundaries (n : ℕ) :
    ActualExternalBoundaries (B := orbitDyadicBand n) :=
  canonicalActualExternalBoundaries (orbitDyadicBand n) (orbitDyadicBand_seedComplete n)

/-- The marked component has its prescribed second point throughout the
positive-mass finite-height defect cylinder. -/
theorem outer_mem_component_of_mem_defectCylinder {ω : Environment}
    (hω : ω ∈ defectCylinder) :
    (3, 0) ∈ complementComponent (normalizedHeight ω) FiniteOrbitExample.seed := by
  rw [complementComponent_eq_envelope_of_mem_defectCylinder hω]
  simp +decide

/-- No seed-complete external-boundary record at any orbit dyadic scale can
satisfy the old full-plane nesting interface. -/
theorem no_orbit_DKKLMFullPlaneInterface (n : ℕ)
    (X : ActualExternalBoundaries (B := orbitDyadicBand n)) :
    ¬ DKKLMFullPlaneInterface X := by
  apply not_DKKLMFullPlaneInterface_of_positive_secondPoint X
    (v := FiniteOrbitExample.seed) (w := (3, 0)) (S := defectCylinder) odd_seed
    (by norm_num [FiniteOrbitExample.seed] : ((3, 0) : Lattice) ≠ FiniteOrbitExample.seed)
  · intro ω hω
    exact outer_mem_component_of_mem_defectCylinder hω
  · exact measureReal_orbit_defectCylinder_pos

/-- In particular the actual canonical construction requested by the common
plane statistics module cannot realize its seed-indexed `hX` on this model. -/
theorem no_orbit_canonical_DKKLMFullPlaneInterface (n : ℕ) :
    ¬ DKKLMFullPlaneInterface (orbitCanonicalExternalBoundaries n) :=
  no_orbit_DKKLMFullPlaneInterface n (orbitCanonicalExternalBoundaries n)

/-- The same argument applies at every scale simultaneously: no assignment of
external-boundary records can supply the full family of old premises. -/
theorem no_orbit_DKKLMFullPlaneInterface_family
    (X : ∀ n : ℕ, ActualExternalBoundaries (B := orbitDyadicBand n)) :
    ¬ ∀ n : ℕ, DKKLMFullPlaneInterface (X n) := by
  intro hX
  exact no_orbit_DKKLMFullPlaneInterface 0 (X 0) (hX 0)

end

end SquareIce.ComponentBandBridge.AEActualBandData.SeedIndexedObstructionClient
