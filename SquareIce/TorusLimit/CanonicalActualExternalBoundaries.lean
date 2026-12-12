import SquareIce.TorusLimit.MeasurablePlanarExteriorSelection
import SquareIce.TorusLimit.PlanarBoundary.Enclosure

/-!
# Canonical exhaustive external boundaries of native component bands

For every actual band with complete odd-face marks, the finite-record
rightmost-face selector and the proved exterior noncrossing theorem give an
ordered simple circuit exhausting the literal planar external boundary.  The
circuit's Jordan bounded side contains the complete support of the native
component potential.  These data are assembled into the existing
`ActualExternalBoundaries` carrier, without postulating its circuit or
active-interior fields.

The circuit is selected classically from an existence theorem.  It is an
actual exhaustive exterior circuit, not an arbitrary dual cycle or a cycle
around a hole.  Full same-sign nesting and consecutive-parent sign
alternation are not constructed here.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open scoped BigOperators ENNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory Filter Classical Set
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection
open SquareIce.TorusLimit
open SquareIce.TorusLimit.PlanarExternalNoncrossing
open SquareIce.TorusLimit.PlanarExternalEnclosure

namespace SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries

open AEActualBandData

noncomputable section

variable {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)

/-- The literal bounded odd component at one mark. -/
def nativeComponent (ω : Environment) (i : ι)
    (hC : FiniteComponentAt (B.seed i) ω) : BoundedOddComponent (normalizedHeight ω) :=
  BoundedOddComponent.ofSeed (B.seed i) (B.oddSeed i) hC

/-- The component-indexed potential is exactly the native seeded potential. -/
theorem nativeComponent_potential (ω : Environment) (i : ι)
    (hC : FiniteComponentAt (B.seed i) ω) (x : Lattice) :
    (nativeComponent B ω i hC).potential x =
      componentPotential (normalizedHeight ω) (B.seed i) hC x := by
  exact BoundedOddComponent.potential_ofSeed (B.seed i) (B.oddSeed i) hC x

/-- The measurably selected rightmost planar exterior interface. -/
noncomputable def nativeExteriorSeed (ω : Environment) (i : ι)
    (hC : FiniteComponentAt (B.seed i) ω) : ExteriorInterfaceSeed (nativeComponent B ω i hC) :=
  selectedPlanarExteriorInterfaceSeed (B.seed i) (B.oddSeed i) ⟨ω, hC⟩

/-- The selected interface is an edge of the literal planar external boundary. -/
theorem nativeExteriorSeed_external (ω : Environment) (i : ι)
    (hC : FiniteComponentAt (B.seed i) ω) :
    ((nativeExteriorSeed B ω i hC).u, (nativeExteriorSeed B ω i hC).z) ∈
      planarExternalBoundaryEdges (normalizedHeight ω)
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
          (Pick.toReal (nativeComponent B ω i hC).representative)) := by
  exact (selectedPlanarExteriorInterfaceSeed_external (B.seed i) (B.oddSeed i) ⟨ω, hC⟩).2

/-- The selected outside face is genuinely in the unbounded planar exterior,
not merely outside the finite component carrier. -/
theorem nativeExteriorSeed_w_mem_filledComplement (ω : Environment) (i : ι)
    (hC : FiniteComponentAt (B.seed i) ω) :
    Pick.toReal (nativeExteriorSeed B ω i hC).w ∈
      (filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
          (Pick.toReal (nativeComponent B ω i hC).representative)))ᶜ := by
  exact (selectedPlanarExteriorInterfaceSeed_external (B.seed i) (B.oddSeed i) ⟨ω, hC⟩).1

/-- The inside selected face is in the actual seeded component. -/
theorem nativeExteriorSeed_v_mem (ω : Environment) (i : ι)
    (hC : FiniteComponentAt (B.seed i) ω) :
    (nativeExteriorSeed B ω i hC).v ∈ (nativeComponent B ω i hC).1 := by
  exact (nativeExteriorSeed B ω i hC).inside

/-- All four finite-record-selected interface vertices are measurable on the
literal finite-component subtype.  This does not assert measurability of the
classically selected whole exterior cycle. -/
theorem measurable_nativeExteriorSeed_vertices (i : ι) :
    Measurable (fun ω : FiniteComponentEnvironment (B.seed i) =>
      (nativeExteriorSeed B ω.1 i ω.2).v) ∧
    Measurable (fun ω : FiniteComponentEnvironment (B.seed i) =>
      (nativeExteriorSeed B ω.1 i ω.2).u) ∧
    Measurable (fun ω : FiniteComponentEnvironment (B.seed i) =>
      (nativeExteriorSeed B ω.1 i ω.2).z) ∧
    Measurable (fun ω : FiniteComponentEnvironment (B.seed i) =>
      (nativeExteriorSeed B ω.1 i ω.2).w) := by
  exact measurable_selectedPlanarExteriorInterfaceSeed_vertices (B.seed i) (B.oddSeed i)

/-- The native selected interface has zero exterior potential and its exact
nonzero inside potential, with no independently assigned sign. -/
theorem nativeExteriorSeed_potential (ω : Environment) (i : ι)
    (hC : FiniteComponentAt (B.seed i) ω) :
    (dualBoundaryGraph (nativeComponent B ω i hC).1).Adj
      (nativeExteriorSeed B ω i hC).u (nativeExteriorSeed B ω i hC).z ∧
    (nativeComponent B ω i hC).potential (nativeExteriorSeed B ω i hC).u = 0 ∧
    (nativeComponent B ω i hC).potential (nativeExteriorSeed B ω i hC).z = 0 ∧
    (nativeExteriorSeed B ω i hC).v ∈ (nativeComponent B ω i hC).1 ∧
    (nativeComponent B ω i hC).potential (nativeExteriorSeed B ω i hC).v =
      evenSpin (normalizedHeight ω) (nativeExteriorSeed B ω i hC).u ∧
    (nativeComponent B ω i hC).potential (nativeExteriorSeed B ω i hC).v ≠ 0 := by
  exact selectedPlanarExteriorInterfaceSeed_potential (B.seed i) (B.oddSeed i) ⟨ω, hC⟩

/-- A genuine selected-seed certificate at one marked component.  This keeps
actual membership, planar exteriority, the exact external edge and native
potentials together rather than recovering them from a list constructor. -/
def NativeExteriorInterfaceCertificate (ω : Environment) (i : ι) : Prop :=
  ∃ hC : FiniteComponentAt (B.seed i) ω,
    (nativeExteriorSeed B ω i hC).v ∈ (nativeComponent B ω i hC).1 ∧
    Pick.toReal (nativeExteriorSeed B ω i hC).w ∈
      (filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
          (Pick.toReal (nativeComponent B ω i hC).representative)))ᶜ ∧
    ((nativeExteriorSeed B ω i hC).u, (nativeExteriorSeed B ω i hC).z) ∈
      planarExternalBoundaryEdges (normalizedHeight ω)
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
          (Pick.toReal (nativeComponent B ω i hC).representative)) ∧
    (nativeComponent B ω i hC).potential (nativeExteriorSeed B ω i hC).u = 0 ∧
    (nativeComponent B ω i hC).potential (nativeExteriorSeed B ω i hC).z = 0 ∧
    (nativeComponent B ω i hC).potential (nativeExteriorSeed B ω i hC).v ≠ 0

/-- Every finite marked component has its genuine selected-seed certificate. -/
theorem nativeExteriorInterfaceCertificate_of_finite (ω : Environment) (i : ι)
    (hC : FiniteComponentAt (B.seed i) ω) : NativeExteriorInterfaceCertificate B ω i := by
  refine ⟨hC, nativeExteriorSeed_v_mem B ω i hC,
    nativeExteriorSeed_w_mem_filledComplement B ω i hC,
    nativeExteriorSeed_external B ω i hC, ?_, ?_, ?_⟩
  · exact (nativeExteriorSeed_potential B ω i hC).2.1
  · exact (nativeExteriorSeed_potential B ω i hC).2.2.1
  · exact (nativeExteriorSeed_potential B ω i hC).2.2.2.2.2

/-- One common probability-one event carries the genuine selected native
interface at every mark of a countable band. -/
theorem ae_all_nativeExteriorInterfaceCertificates [Countable ι] :
    ∀ᵐ ω ∂D.π, ∀ i : ι, NativeExteriorInterfaceCertificate B ω i := by
  have hall : ∀ᵐ ω ∂D.π, ∀ i : ι, FiniteComponentAt (B.seed i) ω :=
    ae_all_iff.mpr B.finiteComponent_ae
  filter_upwards [hall] with ω hω
  exact fun i => nativeExteriorInterfaceCertificate_of_finite B ω i (hω i)

/-- An ordered simple cycle exhausting the literal external boundary. -/
noncomputable def nativeExteriorCycle (ω : Environment) (i : ι)
    (hC : FiniteComponentAt (B.seed i) ω) :
    (dualBoundaryGraph (nativeComponent B ω i hC).1).Walk
      (nativeExteriorSeed B ω i hC).u (nativeExteriorSeed B ω i hC).u :=
  Classical.choose (exists_ordered_planarExternalBoundary
    (nativeComponent B ω i hC) (nativeExteriorSeed B ω i hC)
    (nativeExteriorSeed_external B ω i hC))

/-- The selected exterior walk is genuinely simple. -/
theorem nativeExteriorCycle_isCycle (ω : Environment) (i : ι)
    (hC : FiniteComponentAt (B.seed i) ω) :
    (nativeExteriorCycle B ω i hC).IsCycle := by
  exact (Classical.choose_spec (exists_ordered_planarExternalBoundary
    (nativeComponent B ω i hC) (nativeExteriorSeed B ω i hC)
    (nativeExteriorSeed_external B ω i hC))).1

/-- No edge of a hole-enclosing or internal dual cycle was selected: the
cycle edges are exactly the literal planar external-boundary edges. -/
theorem nativeExteriorCycle_edges (ω : Environment) (i : ι)
    (hC : FiniteComponentAt (B.seed i) ω) {u z : Lattice} :
    s(u, z) ∈ (nativeExteriorCycle B ω i hC).edges ↔
      (u, z) ∈ planarExternalBoundaryEdges (normalizedHeight ω)
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
          (Pick.toReal (nativeComponent B ω i hC).representative)) := by
  exact (Classical.choose_spec (exists_ordered_planarExternalBoundary
    (nativeComponent B ω i hC) (nativeExteriorSeed B ω i hC)
    (nativeExteriorSeed_external B ω i hC))).2.1

/-- The ordered support is a native signed agreement circuit at the exact
component-potential sign. -/
theorem nativeExteriorCycle_signed (ω : Environment) (i : ι)
    (hC : FiniteComponentAt (B.seed i) ω) :
    SignedAgreementCircuit (normalizedHeight ω)
      ((nativeComponent B ω i hC).potential (nativeComponent B ω i hC).representative)
      (nativeExteriorCycle B ω i hC).support := by
  exact (Classical.choose_spec (exists_ordered_planarExternalBoundary
    (nativeComponent B ω i hC) (nativeExteriorSeed B ω i hC)
    (nativeExteriorSeed_external B ω i hC))).2.2

/-- A finite native component with its ordered, exhaustive, correctly signed
exterior circuit. -/
def NativeExteriorCircuitCertificate (ω : Environment) (i : ι) : Prop :=
  ∃ hC : FiniteComponentAt (B.seed i) ω,
    (nativeExteriorCycle B ω i hC).IsCycle ∧
    (∀ {u z : Lattice}, s(u, z) ∈ (nativeExteriorCycle B ω i hC).edges ↔
      (u, z) ∈ planarExternalBoundaryEdges (normalizedHeight ω)
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
          (Pick.toReal (nativeComponent B ω i hC).representative))) ∧
    SignedAgreementCircuit (normalizedHeight ω)
      ((nativeComponent B ω i hC).potential (nativeComponent B ω i hC).representative)
      (nativeExteriorCycle B ω i hC).support

/-- The certificate exists at every finite marked component. -/
theorem nativeExteriorCircuitCertificate_of_finite (ω : Environment) (i : ι)
    (hC : FiniteComponentAt (B.seed i) ω) : NativeExteriorCircuitCertificate B ω i := by
  exact ⟨hC, nativeExteriorCycle_isCycle B ω i hC,
    (fun {_ _} => nativeExteriorCycle_edges B ω i hC),
    nativeExteriorCycle_signed B ω i hC⟩

/-- One common probability-one event carries an exhaustive exterior circuit at
every mark of a countable native band. -/
theorem ae_all_nativeExteriorCircuitCertificates [Countable ι] :
    ∀ᵐ ω ∂D.π, ∀ i : ι, NativeExteriorCircuitCertificate B ω i := by
  have hall : ∀ᵐ ω ∂D.π, ∀ i : ι, FiniteComponentAt (B.seed i) ω :=
    ae_all_iff.mpr B.finiteComponent_ae
  filter_upwards [hall] with ω hω
  exact fun i => nativeExteriorCircuitCertificate_of_finite B ω i (hω i)

/-- The Jordan bounded side of the selected exterior circuit. -/
noncomputable def nativeExteriorInterior (ω : Environment) (i : ι)
    (hC : FiniteComponentAt (B.seed i) ω) : Set (ℝ × ℝ) :=
  boundedComplementInterior
    (agreementCircuitPolygon (nativeExteriorCycle_signed B ω i hC))

/-- Every face of the actual selected component, including its seed, lies in
the Jordan bounded side of its exhaustive exterior circuit. -/
theorem mem_nativeExteriorInterior_of_mem_nativeComponent
    (ω : Environment) (i : ι) (hC : FiniteComponentAt (B.seed i) ω)
    {x : Lattice} (hx : x ∈ (nativeComponent B ω i hC).1) :
    Pick.toReal x ∈ nativeExteriorInterior B ω i hC := by
  exact mem_interior_of_mem_component (nativeComponent B ω i hC)
    (nativeExteriorCycle_isCycle B ω i hC)
    (fun {_ _} => nativeExteriorCycle_edges B ω i hC)
    (nativeExteriorCycle_signed B ω i hC) hx

/-- Every nonzero native component potential is inside the selected exterior
circuit, including points representing filled holes. -/
theorem mem_nativeExteriorInterior_of_componentPotential_ne_zero
    (ω : Environment) (i : ι) (hC : FiniteComponentAt (B.seed i) ω)
    {x : Lattice}
    (hx : componentPotential (normalizedHeight ω) (B.seed i) hC x ≠ 0) :
    Pick.toReal x ∈ nativeExteriorInterior B ω i hC := by
  apply mem_interior_of_componentPotential_ne_zero (nativeComponent B ω i hC)
    (nativeExteriorCycle_isCycle B ω i hC)
    (fun {_ _} => nativeExteriorCycle_edges B ω i hC)
    (nativeExteriorCycle_signed B ω i hC)
  rw [nativeComponent_potential]
  exact hx

/-- Total Jordan-interior field, with an empty default off the finite event. -/
noncomputable def canonicalInterior (ω : Environment) (i : ι) : Set (ℝ × ℝ) :=
  if hC : FiniteComponentAt (B.seed i) ω then nativeExteriorInterior B ω i hC else ∅

/-- Total component-sign field, with a transparent `+1` default off the finite
component event.  The default carries no geometric assertion. -/
noncomputable def canonicalBoundarySign (ω : Environment) (i : ι) : ℤ :=
  if hC : FiniteComponentAt (B.seed i) ω then
    (nativeComponent B ω i hC).potential (nativeComponent B ω i hC).representative
  else 1

/-- Total circuit field; the signed-circuit theorem below is used only on the
finite event. -/
noncomputable def canonicalCircuit (ω : Environment) (i : ι) : List Lattice :=
  if hC : FiniteComponentAt (B.seed i) ω then
    (nativeExteriorCycle B ω i hC).support
  else []

@[simp] theorem canonicalInterior_of_finite (ω : Environment) (i : ι)
    (hC : FiniteComponentAt (B.seed i) ω) :
    canonicalInterior B ω i = nativeExteriorInterior B ω i hC := by
  simp [canonicalInterior, hC]

@[simp] theorem canonicalBoundarySign_of_finite (ω : Environment) (i : ι)
    (hC : FiniteComponentAt (B.seed i) ω) :
    canonicalBoundarySign B ω i =
      (nativeComponent B ω i hC).potential (nativeComponent B ω i hC).representative := by
  simp [canonicalBoundarySign, hC]

@[simp] theorem canonicalCircuit_of_finite (ω : Environment) (i : ι)
    (hC : FiniteComponentAt (B.seed i) ω) :
    canonicalCircuit B ω i = (nativeExteriorCycle B ω i hC).support := by
  simp [canonicalCircuit, hC]

/-- The total boundary sign is always `±1`; on finite components it is the
actual sign, not an independent Rademacher input. -/
theorem canonicalBoundarySign_values (ω : Environment) (i : ι) :
    canonicalBoundarySign B ω i = 1 ∨ canonicalBoundarySign B ω i = -1 := by
  classical
  by_cases hC : FiniteComponentAt (B.seed i) ω
  · rw [canonicalBoundarySign_of_finite B ω i hC]
    exact componentPotential_seed_eq_one_or_neg_one (normalizedHeight ω)
      (nativeComponent B ω i hC).2.2.choose_spec.1
      (nativeComponent B ω i hC).finite_complementComponent_representative
  · simp [canonicalBoundarySign, hC]

/-- The total circuit is a native signed agreement circuit whenever every
marked component is finite. -/
theorem signedCanonicalCircuit (ω : Environment) (hfinite : B.AllFiniteAt ω) (i : ι) :
    SignedAgreementCircuit (normalizedHeight ω) (canonicalBoundarySign B ω i)
      (canonicalCircuit B ω i) := by
  rw [canonicalBoundarySign_of_finite B ω i (hfinite i),
    canonicalCircuit_of_finite B ω i (hfinite i)]
  exact nativeExteriorCycle_signed B ω i (hfinite i)

/-- **Canonical actual external-boundary data.**  Only seed completeness is
needed.  Circuits, signs and Jordan interiors are constructed, not supplied. -/
noncomputable def canonicalActualExternalBoundaries (hcomplete : SeedComplete B) :
    ActualExternalBoundaries (B := B) where
  seed_complete := hcomplete
  interior := canonicalInterior B
  boundarySign := canonicalBoundarySign B
  boundarySign_values := canonicalBoundarySign_values B
  circuit := canonicalCircuit B
  signedCircuit := signedCanonicalCircuit B
  active_mem_interior ω hfinite i x hx := by
    rw [show canonicalInterior B ω i = nativeExteriorInterior B ω i (hfinite i) from
      canonicalInterior_of_finite B ω i (hfinite i)]
    exact mem_nativeExteriorInterior_of_componentPotential_ne_zero B ω i (hfinite i) hx

/-- Strict active nesting is proved in the opposite-sign case directly from
the two exhaustive exterior circuits.  No same-sign assertion is made. -/
theorem canonicalInterior_ssubset_of_opposite_sign
    (ω : Environment) (i j : ι)
    (hi : FiniteComponentAt (B.seed i) ω) (hj : FiniteComponentAt (B.seed j) ω)
    {x : Lattice}
    (hxi : componentPotential (normalizedHeight ω) (B.seed i) hi x ≠ 0)
    (hxj : componentPotential (normalizedHeight ω) (B.seed j) hj x ≠ 0)
    (hsign : canonicalBoundarySign B ω i ≠ canonicalBoundarySign B ω j) :
    canonicalInterior B ω i ⊂ canonicalInterior B ω j ∨
      canonicalInterior B ω j ⊂ canonicalInterior B ω i := by
  rw [canonicalInterior_of_finite B ω i hi, canonicalInterior_of_finite B ω j hj]
  apply interiors_ssubset_of_active_of_opposite_sign (x := x)
    (nativeComponent B ω i hi) (nativeComponent B ω j hj)
    (nativeExteriorCycle_isCycle B ω i hi) (nativeExteriorCycle_isCycle B ω j hj)
    (fun {_ _} => nativeExteriorCycle_edges B ω i hi)
    (fun {_ _} => nativeExteriorCycle_edges B ω j hj)
    (nativeExteriorCycle_signed B ω i hi) (nativeExteriorCycle_signed B ω j hj)
  · rwa [nativeComponent_potential]
  · rwa [nativeComponent_potential]
  · rw [canonicalBoundarySign_of_finite B ω i hi,
      canonicalBoundarySign_of_finite B ω j hj] at hsign
    exact hsign

/-- Canonical external data for the `n`-th saturated native dyadic band. -/
noncomputable def canonicalDyadicExternalBoundaries
    (E : SquareIce.TorusLimit.E1.BalancedPlaneLimit)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω)
    (n : ℕ) : ActualExternalBoundaries
      (B := AEActualBandData.dyadicBand E.model hfinite n) :=
  canonicalActualExternalBoundaries (AEActualBandData.dyadicBand E.model hfinite n)
    (AEActualBandData.seedComplete_of_isSeedSaturated _
      (AEActualBandData.saturated_isSeedSaturated E.model (dyadicScale n) hfinite))

/-- Countably intersecting the native certificates gives exhaustive exterior
geometry simultaneously at every dyadic scale and every odd-face mark. -/
theorem ae_all_canonicalDyadicExteriorCircuits
    (E : SquareIce.TorusLimit.E1.BalancedPlaneLimit)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω) :
    ∀ᵐ ω ∂E.model.π, ∀ (n : ℕ) (i : OddFaceIndex),
      NativeExteriorCircuitCertificate (AEActualBandData.dyadicBand E.model hfinite n) ω i := by
  apply ae_all_iff.mpr
  intro n
  exact ae_all_nativeExteriorCircuitCertificates
    (AEActualBandData.dyadicBand E.model hfinite n)

end

end SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries
