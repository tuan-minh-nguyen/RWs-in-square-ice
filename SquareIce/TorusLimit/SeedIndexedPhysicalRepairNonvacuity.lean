import SquareIce.TorusLimit.O1CoherentCommonPlaneStatistics

/-!
# Non-vacuity of the physical repair to seed-indexed nesting

This is the regression interface accompanying the duplicate-seed obstruction.
It works on an arbitrary stationary model with almost-sure finite odd
components. One physical-component geometry gives strict nesting and planar
support; every dyadic physical image band has exact duplicate-free source
cardinality and consecutive sign reversal. Any supplied actual external-
boundary family retains its planar support and signed circuits, alongside the
native selected-circuit/interface certificates and exact ordered crossings.

No common-limit law, probability tail, source-law input or protected dynamics
is constructed. The probability theorem is only conullity of actual geometry.
-/

set_option warningAsError true
set_option autoImplicit false

open scoped BigOperators ENNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory Filter Set Classical
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.AEActualBandData
open SquareIce.TorusLimit SquareIce.TorusLimit.O1PhysicalNesting
open SquareIce.OrderedRectangleCrossings
open SquareIce.Analysis.O2NativeCelwideTwoCircuit

namespace SquareIce.ComponentBandBridge.AEActualBandData

open Components ComponentTranslation InfiniteVolume TorusLimit

noncomputable section

variable {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)

/-- Consecutive sign reversal on the innermost-to-outermost enumeration of the
actual deduplicated physical band. Duplicate marks need not have equal indices. -/
def PhysicalSameScaleAlternationAt {ω : Environment}
    (hf : B.AllFiniteAt ω) (hcomplete : B.SeedComplete)
    (F : ∀ C : Comp (normalizedHeight ω), NativeExteriorEnclosure C)
    (N : Components.DKKLMInput (physicalGeometry F)) (x : Lattice) : Prop :=
  let G := physicalGeometry F
  let s := B.physicalBand hf x
  let hs := B.physicalBand_finiteActive hf hcomplete F x
  letI := G.intervalLinearOrder N x s hs
  ∀ (i : ℕ) (hi : i + 1 < Fintype.card s),
    G.boundarySign (G.intervalEnumeration N x s hs ⟨i + 1, hi⟩).1 =
      -G.boundarySign (G.intervalEnumeration N x s hs ⟨i, by omega⟩).1

/-- Physical nesting and radius monotonicity give same-scale alternation on
the physical image band. -/
theorem physicalSameScale_boundarySign_succ {ω : Environment}
    (hf : B.AllFiniteAt ω) (hcomplete : B.SeedComplete)
    (F : ∀ C : Comp (normalizedHeight ω), NativeExteriorEnclosure C)
    (N : Components.DKKLMInput (physicalGeometry F)) (x : Lattice) :
    B.PhysicalSameScaleAlternationAt hf hcomplete F N x := by
  unfold PhysicalSameScaleAlternationAt
  let G := physicalGeometry F
  let s := B.physicalBand hf x
  let hs := B.physicalBand_finiteActive hf hcomplete F x
  let _ := G.intervalLinearOrder N x s hs
  exact G.intervalEnumeration_boundarySign_succ N x s hs
    (B.physicalBand_intervalClosed hf hcomplete F N x)

/-- The repaired local clause retains the exact duplicate-free source count
as well as ordered physical sign alternation. -/
def PhysicalSameScaleNormalizedAt {ω : Environment}
    (hf : B.AllFiniteAt ω) (hcomplete : B.SeedComplete)
    (F : ∀ C : Comp (normalizedHeight ω), NativeExteriorEnclosure C)
    (N : Components.DKKLMInput (physicalGeometry F)) (x : Lattice) : Prop :=
  (B.physicalBand hf x).card = sourceSameScaleCount (normalizedHeight ω) x B.scale ∧
    B.PhysicalSameScaleAlternationAt hf hcomplete F N x

/-- The normalized physical local clause is determined by native geometry. -/
theorem physicalSameScaleNormalizedAt {ω : Environment}
    (hf : B.AllFiniteAt ω) (hcomplete : B.SeedComplete)
    (F : ∀ C : Comp (normalizedHeight ω), NativeExteriorEnclosure C)
    (N : Components.DKKLMInput (physicalGeometry F)) (x : Lattice) :
    B.PhysicalSameScaleNormalizedAt hf hcomplete F N x :=
  ⟨B.physicalBand_card_eq_source hf hcomplete x,
    B.physicalSameScale_boundarySign_succ hf hcomplete F N x⟩

end
end SquareIce.ComponentBandBridge.AEActualBandData

namespace SquareIce.TorusLimit.SeedIndexedPhysicalRepairNonvacuity

open SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries

noncomputable section

/-- One physical geometry is coherent at every dyadic scale. Seed completeness
only identifies saturated image bands; nesting is indexed by components. -/
def PhysicalDyadicOrderEvent
    (D : StationaryModel)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (ω : Environment) : Prop :=
  ∃ F : ∀ C : Comp (normalizedHeight ω), NativeExteriorEnclosure C,
    ∃ N : Components.DKKLMInput (physicalGeometry F),
      Components.PlanarSupportInput (physicalGeometry F) ∧
      ∀ n : ℕ, ∃ hf : (AEActualBandData.dyadicBand D hfinite n).AllFiniteAt ω,
        ∃ hc : (AEActualBandData.dyadicBand D hfinite n).SeedComplete,
          ∀ x : Lattice, PhysicalSameScaleNormalizedAt
            (AEActualBandData.dyadicBand D hfinite n) hf hc F N x

/-- Actual odd-component finiteness gives almost-sure physical nesting, planar
support, exact source cardinality and dyadic sign alternation. -/
theorem ae_physicalDyadicOrderEvent
    (D : StationaryModel)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) :
    ∀ᵐ ω ∂D.π, PhysicalDyadicOrderEvent D hfinite ω := by
  have hall : ∀ᵐ ω ∂D.π, ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω :=
    ae_all_iff.mpr hfinite
  filter_upwards [hall, ae_exists_physicalGeometry_dkklm D hfinite]
    with ω hfin hgeometry
  obtain ⟨F, N, hplanar⟩ := hgeometry
  refine ⟨F, N, hplanar, ?_⟩
  intro n
  let B := AEActualBandData.dyadicBand D hfinite n
  have hf : B.AllFiniteAt ω := hfin
  have hc : B.SeedComplete := B.seedComplete_of_isSeedSaturated
    (AEActualBandData.saturated_isSeedSaturated D (dyadicScale n) hfinite)
  exact ⟨hf, hc, fun x => physicalSameScaleNormalizedAt B hf hc F N x⟩

/-- The physical order coexists with the signed circuits and planar support of
any supplied actual external-boundary family, and with all native selected
circuit/interface certificates. No nesting premise on that seed family occurs. -/
def PhysicalCanonicalDyadicEvent
    (D : StationaryModel)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (X : ∀ n : ℕ, ActualExternalBoundaries
      (B := AEActualBandData.dyadicBand D hfinite n))
    (ω : Environment) : Prop :=
  PhysicalDyadicOrderEvent D hfinite ω ∧
  (∀ n : ℕ, ∃ hf : (AEActualBandData.dyadicBand D hfinite n).AllFiniteAt ω,
    Components.PlanarSupportInput ((X n).geometry hf) ∧
    (∀ i : OddFaceIndex, SignedAgreementCircuit (normalizedHeight ω)
      ((X n).boundarySign ω i) ((X n).circuit ω i))) ∧
  (∀ (n : ℕ) (i : OddFaceIndex),
    NativeExteriorCircuitCertificate
      (AEActualBandData.dyadicBand D hfinite n) ω i) ∧
  (∀ (n : ℕ) (i : OddFaceIndex),
    NativeExteriorInterfaceCertificate
      (AEActualBandData.dyadicBand D hfinite n) ω i)

/-- Add exact physical ordered crossings at every root and real scale `t ≥ 32`. -/
def PhysicalCommonPlaneRegressionEvent
    (D : StationaryModel)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (X : ∀ n : ℕ, ActualExternalBoundaries
      (B := AEActualBandData.dyadicBand D hfinite n))
    (ω : Environment) : Prop :=
  PhysicalCanonicalDyadicEvent D hfinite X ω ∧
    ∀ (x : Lattice) (t : ℝ), 32 ≤ t →
      ∃ (d : Fin 4) (sign : ℤ), (sign = 1 ∨ sign = -1) ∧
        HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d sign
          (sourceSameScaleCount (normalizedHeight ω) x t)

/-- The full regression event follows from actual odd-component finiteness for
any external-boundary record. Its proof never uses `DKKLMFullPlaneInterface X`. -/
theorem ae_physicalCommonPlaneRegressionEvent
    (D : StationaryModel)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (X : ∀ n : ℕ, ActualExternalBoundaries
      (B := AEActualBandData.dyadicBand D hfinite n)) :
    ∀ᵐ ω ∂D.π, PhysicalCommonPlaneRegressionEvent D hfinite X ω := by
  have hphysical := ae_physicalDyadicOrderEvent D hfinite
  have hcanonical : ∀ᵐ ω ∂D.π, ∀ n : ℕ,
      ∃ hf : (AEActualBandData.dyadicBand D hfinite n).AllFiniteAt ω,
        Components.PlanarSupportInput ((X n).geometry hf) ∧
        (∀ i : OddFaceIndex, SignedAgreementCircuit (normalizedHeight ω)
          ((X n).boundarySign ω i) ((X n).circuit ω i)) := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [(AEActualBandData.dyadicBand D hfinite n).ae_allFiniteAt]
      with ω hf
    exact ⟨hf, (X n).geometry_planarSupport hf, (X n).signedCircuit ω hf⟩
  have hinterfaces : ∀ᵐ ω ∂D.π, ∀ (n : ℕ) (i : OddFaceIndex),
      NativeExteriorInterfaceCertificate
        (AEActualBandData.dyadicBand D hfinite n) ω i := by
    apply ae_all_iff.mpr
    intro n
    exact ae_all_nativeExteriorInterfaceCertificates
      (AEActualBandData.dyadicBand D hfinite n)
  have hcycles : ∀ᵐ ω ∂D.π, ∀ (n : ℕ) (i : OddFaceIndex),
      NativeExteriorCircuitCertificate
        (AEActualBandData.dyadicBand D hfinite n) ω i := by
    apply ae_all_iff.mpr
    intro n
    exact ae_all_nativeExteriorCircuitCertificates
      (AEActualBandData.dyadicBand D hfinite n)
  have hae : ∀ᵐ ω ∂D.π, PhysicalCanonicalDyadicEvent D hfinite X ω := by
    filter_upwards [hphysical, hcanonical, hcycles, hinterfaces]
      with ω hp hc hcycle hseeds
    exact ⟨hp, hc, hcycle, hseeds⟩
  filter_upwards [hae,
    O1PhysicalNesting.CommonPlane.ae_exact_orderedCrossingFamily D hfinite]
    with ω hnative hfamilies
  exact ⟨hnative, hfamilies⟩

end
end SquareIce.TorusLimit.SeedIndexedPhysicalRepairNonvacuity
