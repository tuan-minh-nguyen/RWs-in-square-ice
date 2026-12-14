/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.TorusLimit.PlanarExteriorSeedIdentificationClient
import SquareIce.TorusLimit.CommonLimit.PlanarComponents.CommonLawDyadicExterior

/-!
# Finite-record measurable selection of planar exterior interfaces

On the literal finite-component event, a least-coded rightmost face is selected
measurably. Its northeast square is an actual planar exterior interface. The
selection is then intersected with an existing common dyadic realization; no
new exterior, crossing or protective input is introduced.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.TorusLimit

namespace SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection

open SquareIce SquareIce.Environment
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLimitInvariantAEPackage
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior

noncomputable section

/-- A rightmost lattice face of the actual agreement component, together with
finiteness of that component. -/
def RightmostComponentFace (h : Lattice → ℤ) (seed v : Lattice) : Prop :=
  (complementComponent h seed).Finite ∧
    v ∈ complementComponent h seed ∧
      ∀ q ∈ complementComponent h seed, q.1 ≤ v.1

/-- Finiteness, membership and the countable rightmost-face conditions are all
arrow-cylinder measurable. -/
theorem measurable_rightmostComponentFace (seed v : Lattice) :
    Measurable (fun ω : Environment =>
      RightmostComponentFace (normalizedHeight ω) seed v) := by
  apply Measurable.and
  · exact measurableSet_setOfPred.mp (measurableSet_finiteComponentAt seed)
  apply Measurable.and
  · exact measurableSet_setOfPred.mp (measurableSet_mem_complementComponent seed v)
  apply Measurable.forall
  intro q
  apply Measurable.imp
  · exact measurableSet_setOfPred.mp (measurableSet_mem_complementComponent seed q)
  · exact measurableSet_setOfPred.mp (MeasurableSet.const _)

/-- Every finite actual component has a rightmost face. -/
theorem exists_rightmostComponentFace {h : Lattice → ℤ} {seed : Lattice}
    (hC : (complementComponent h seed).Finite) :
    ∃ v, RightmostComponentFace h seed v := by
  classical
  have hseed : seed ∈ complementComponent h seed :=
    seed_mem_complementComponent h seed
  obtain ⟨v, hv, hmax⟩ := hC.toFinset.exists_max_image (fun q : Lattice => q.1)
    ⟨seed, hC.mem_toFinset.mpr hseed⟩
  refine ⟨v, hC, hC.mem_toFinset.mp hv, ?_⟩
  intro q hq
  exact hmax q (hC.mem_toFinset.mpr hq)

/-- The environment restricted to one literal finite-component event. -/
abbrev FiniteComponentEnvironment (seed : Lattice) :=
  {ω : Environment // FiniteComponentAt seed ω}

/-- The coded selection relation, using a total enumeration of the lattice. -/
def rightmostCodePredicate (seed : Lattice) (n : ℕ)
    (ω : FiniteComponentEnvironment seed) : Prop :=
  RightmostComponentFace (normalizedHeight ω.1) seed (Denumerable.ofNat Lattice n)

/-- Every finite-component environment has a valid code. -/
theorem exists_rightmostCode (seed : Lattice)
    (ω : FiniteComponentEnvironment seed) :
    ∃ n, rightmostCodePredicate seed n ω := by
  obtain ⟨v, hv⟩ := exists_rightmostComponentFace
    (h := normalizedHeight ω.1) (seed := seed) ω.2
  refine ⟨Encodable.encode v, ?_⟩
  change RightmostComponentFace (normalizedHeight ω.1) seed
    (Denumerable.ofNat Lattice (Encodable.encode v))
  rw [Denumerable.ofNat_encode]
  exact hv

/-- The least code of a rightmost face. -/
noncomputable def rightmostComponentFaceCode (seed : Lattice)
    (ω : FiniteComponentEnvironment seed) : ℕ :=
  Nat.find (exists_rightmostCode seed ω)

/-- The selected rightmost face. -/
noncomputable def selectedRightmostComponentFace (seed : Lattice)
    (ω : FiniteComponentEnvironment seed) : Lattice :=
  Denumerable.ofNat Lattice (rightmostComponentFaceCode seed ω)

/-- The selected face is a genuine rightmost face of the same component. -/
theorem selectedRightmostComponentFace_spec (seed : Lattice)
    (ω : FiniteComponentEnvironment seed) :
    RightmostComponentFace (normalizedHeight ω.1) seed
      (selectedRightmostComponentFace seed ω) := by
  simpa only [selectedRightmostComponentFace, rightmostComponentFaceCode,
    rightmostCodePredicate] using Nat.find_spec (exists_rightmostCode seed ω)

/-- Each coded relation is measurable on the finite-component subtype. -/
theorem measurableSet_rightmostCodePredicate (seed : Lattice) (n : ℕ) :
    MeasurableSet {ω : FiniteComponentEnvironment seed |
      rightmostCodePredicate seed n ω} :=
  ((measurable_rightmostComponentFace seed (Denumerable.ofNat Lattice n)).comp
    measurable_subtype_coe).setOf

/-- Least-coded selection is measurable, not merely a classical choice. -/
theorem measurable_selectedRightmostComponentFace (seed : Lattice) :
    Measurable (selectedRightmostComponentFace seed) := by
  unfold selectedRightmostComponentFace rightmostComponentFaceCode
  exact Measurable.find (fun _ => measurable_const)
    (measurableSet_rightmostCodePredicate seed) (exists_rightmostCode seed)

/-- The canonical northeast exterior square at the measurably selected
rightmost face. -/
noncomputable def selectedPlanarExteriorInterfaceSeed
    (seed : Lattice) (hs : OddFace seed) (ω : FiniteComponentEnvironment seed) :
    ExteriorInterfaceSeed (BoundedOddComponent.ofSeed seed hs ω.2) := by
  let h := normalizedHeight ω.1
  let C := BoundedOddComponent.ofSeed seed hs ω.2
  let v := selectedRightmostComponentFace seed ω
  have hvspec := selectedRightmostComponentFace_spec seed ω
  have hv : v ∈ C.1 := hvspec.2.1
  have hmax : ∀ q ∈ C.1, q.1 ≤ v.1 := hvspec.2.2
  have hcomp : complementComponent h C.representative = C.1 :=
    C.complementComponent_representative
  have hvrep : v ∈ complementComponent h C.representative := by
    rw [hcomp]
    exact hv
  have hmaxrep : ∀ q ∈ complementComponent h C.representative, q.1 ≤ v.1 := by
    rw [hcomp]
    exact hmax
  have hvOdd : OddFace v := oddFace_of_mem_complementComponent hs hvspec.2.1
  have hw : v + (1, 1) ∉ C.1 := by
    intro hm
    have hb := hmax (v + (1, 1)) hm
    change v.1 + 1 ≤ v.1 at hb
    omega
  let u : Lattice := v + (1, 0)
  let z : Lattice := v + (0, 1)
  let w : Lattice := v + (1, 1)
  have hu : EvenFace u := evenFace_east_of_oddFace hvOdd
  have hz : EvenFace z := evenFace_north_of_oddFace hvOdd
  have hwOdd : OddFace w := oddFace_northeast_of_oddFace hvOdd
  have hne : u ≠ z := by
    intro he
    have hx := congrArg Prod.fst he
    dsimp [u, z] at hx
    omega
  exact {
    u := u
    z := z
    v := v
    w := w
    even_u := hu
    even_z := hz
    odd_v := hvOdd
    odd_w := hwOdd
    diagonal := Or.inl rfl
    adj_uv := Or.inr (Or.inl rfl)
    adj_uw := Or.inr (Or.inr (Or.inl (by dsimp [u, w]; abel)))
    adj_zv := Or.inr (Or.inr (Or.inr rfl))
    adj_zw := Or.inl (by dsimp [z, w]; abel)
    ne_uz := hne
    inside := hv
    outside := hw
    escape := escape_northeast_of_rightmost C.2.2.choose_spec.1
      C.finite_complementComponent_representative hvrep hmaxrep }

/-- The measurable selector extended by a transparent default off the literal
finite-component event.  The default has no geometric meaning there. -/
noncomputable def selectedRightmostComponentFaceOrZero (seed : Lattice)
    (ω : Environment) : Lattice :=
  if h : FiniteComponentAt seed ω then
    selectedRightmostComponentFace seed ⟨ω, h⟩ else 0

@[simp] theorem selectedRightmostComponentFaceOrZero_of_finite
    (seed : Lattice) (ω : Environment) (h : FiniteComponentAt seed ω) :
    selectedRightmostComponentFaceOrZero seed ω =
      selectedRightmostComponentFace seed ⟨ω, h⟩ := by
  simp [selectedRightmostComponentFaceOrZero, h]

/-- The global extension is measurable, using the same finite-component event
as the geometric selector rather than an arbitrary ambient choice. -/
theorem measurable_selectedRightmostComponentFaceOrZero (seed : Lattice) :
    Measurable (selectedRightmostComponentFaceOrZero seed) := by
  unfold selectedRightmostComponentFaceOrZero
  exact Measurable.dite (measurable_selectedRightmostComponentFace seed)
    measurable_const (measurableSet_finiteComponentAt seed)

@[simp] theorem selectedPlanarExteriorInterfaceSeed_v
    (seed : Lattice) (hs : OddFace seed) (ω : FiniteComponentEnvironment seed) :
    (selectedPlanarExteriorInterfaceSeed seed hs ω).v =
      selectedRightmostComponentFace seed ω := rfl

@[simp] theorem selectedPlanarExteriorInterfaceSeed_u
    (seed : Lattice) (hs : OddFace seed) (ω : FiniteComponentEnvironment seed) :
    (selectedPlanarExteriorInterfaceSeed seed hs ω).u =
      selectedRightmostComponentFace seed ω + (1, 0) := rfl

@[simp] theorem selectedPlanarExteriorInterfaceSeed_z
    (seed : Lattice) (hs : OddFace seed) (ω : FiniteComponentEnvironment seed) :
    (selectedPlanarExteriorInterfaceSeed seed hs ω).z =
      selectedRightmostComponentFace seed ω + (0, 1) := rfl

@[simp] theorem selectedPlanarExteriorInterfaceSeed_w
    (seed : Lattice) (hs : OddFace seed) (ω : FiniteComponentEnvironment seed) :
    (selectedPlanarExteriorInterfaceSeed seed hs ω).w =
      selectedRightmostComponentFace seed ω + (1, 1) := rfl

/-- All four interface vertices are measurable on the finite-component event. -/
theorem measurable_selectedPlanarExteriorInterfaceSeed_vertices
    (seed : Lattice) (hs : OddFace seed) :
    Measurable (fun ω : FiniteComponentEnvironment seed =>
      (selectedPlanarExteriorInterfaceSeed seed hs ω).v) ∧
    Measurable (fun ω : FiniteComponentEnvironment seed =>
      (selectedPlanarExteriorInterfaceSeed seed hs ω).u) ∧
    Measurable (fun ω : FiniteComponentEnvironment seed =>
      (selectedPlanarExteriorInterfaceSeed seed hs ω).z) ∧
    Measurable (fun ω : FiniteComponentEnvironment seed =>
      (selectedPlanarExteriorInterfaceSeed seed hs ω).w) := by
  refine ⟨measurable_selectedRightmostComponentFace seed, ?_, ?_, ?_⟩ <;>
    simp only [selectedPlanarExteriorInterfaceSeed_u,
      selectedPlanarExteriorInterfaceSeed_z, selectedPlanarExteriorInterfaceSeed_w] <;>
    exact (measurable_selectedRightmostComponentFace seed).add measurable_const

/-- The selected outside face is genuinely in the unbounded planar exterior,
and its even edge belongs to the literal planar external boundary. -/
theorem selectedPlanarExteriorInterfaceSeed_external
    (seed : Lattice) (hs : OddFace seed) (ω : FiniteComponentEnvironment seed) :
    let C := BoundedOddComponent.ofSeed seed hs ω.2
    let S := selectedPlanarExteriorInterfaceSeed seed hs ω
    Pick.toReal S.w ∈ (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω.1))ᶜ
        (Pick.toReal C.representative)))ᶜ ∧
    (S.u, S.z) ∈ planarExternalBoundaryEdges (normalizedHeight ω.1)
      (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω.1))ᶜ
        (Pick.toReal C.representative)) := by
  let h := normalizedHeight ω.1
  let C := BoundedOddComponent.ofSeed seed hs ω.2
  let S := selectedPlanarExteriorInterfaceSeed seed hs ω
  have hvspec := selectedRightmostComponentFace_spec seed ω
  have hcomp : complementComponent h C.representative = C.1 :=
    C.complementComponent_representative
  have hvrep : S.v ∈ complementComponent h C.representative := by
    rw [hcomp]
    exact hvspec.2.1
  have hmaxrep : ∀ q ∈ complementComponent h C.representative, q.1 ≤ S.v.1 := by
    rw [hcomp]
    exact hvspec.2.2
  have hwU : Pick.toReal S.w ∈ (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative)))ᶜ := by
    exact rightmost_northeast_mem_filledComplement C.2.2.choose_spec.1
      C.finite_complementComponent_representative hvrep hmaxrep
  exact ⟨hwU, mem_planarExternalBoundary_of_exteriorInterfaceSeed C S hwU⟩

/-- Exact component identifiers, actual dual adjacency and component
potentials accompany the selected planar external edge. -/
theorem selectedPlanarExteriorInterfaceSeed_potential
    (seed : Lattice) (hs : OddFace seed) (ω : FiniteComponentEnvironment seed) :
    let C := BoundedOddComponent.ofSeed seed hs ω.2
    let S := selectedPlanarExteriorInterfaceSeed seed hs ω
    (dualBoundaryGraph C.1).Adj S.u S.z ∧
      C.potential S.u = 0 ∧ C.potential S.z = 0 ∧
      S.v ∈ C.1 ∧ C.potential S.v = evenSpin (normalizedHeight ω.1) S.u ∧
      C.potential S.v ≠ 0 := by
  let S := selectedPlanarExteriorInterfaceSeed seed hs ω
  exact ⟨S.graphAdj, S.potential_u, S.potential_z, S.inside,
    S.potential_v, S.potential_v_ne_zero⟩

/-- On one probability-one event every marked odd face has its finite-record
selected actual planar exterior interface. -/
theorem ae_all_selectedPlanarExteriorInterface
    (D : StationaryModel)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) :
    ∀ᵐ ω ∂D.π, ∀ i : OddFaceIndex, ∃ hC : FiniteComponentAt i.1 ω,
      let ωf : FiniteComponentEnvironment i.1 := ⟨ω, hC⟩
      let C := BoundedOddComponent.ofSeed i.1 i.2 hC
      let S := selectedPlanarExteriorInterfaceSeed i.1 i.2 ωf
      Pick.toReal S.w ∈ (filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
          (Pick.toReal C.representative)))ᶜ ∧
      (S.u, S.z) ∈ planarExternalBoundaryEdges (normalizedHeight ω)
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
          (Pick.toReal C.representative)) ∧
      (dualBoundaryGraph C.1).Adj S.u S.z ∧
      C.potential S.u = 0 ∧ C.potential S.z = 0 ∧
      S.v ∈ C.1 ∧ C.potential S.v = evenSpin (normalizedHeight ω) S.u ∧
      C.potential S.v ≠ 0 := by
  have hall : ∀ᵐ ω ∂D.π, ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω :=
    ae_all_iff.mpr hfinite
  filter_upwards [hall] with ω hω
  intro i
  let ωf : FiniteComponentEnvironment i.1 := ⟨ω, hω i⟩
  refine ⟨hω i, (selectedPlanarExteriorInterfaceSeed_external i.1 i.2 ωf).1,
    (selectedPlanarExteriorInterfaceSeed_external i.1 i.2 ωf).2, ?_⟩
  exact selectedPlanarExteriorInterfaceSeed_potential i.1 i.2 ωf

/-- Strengthen an existing common dyadic realization on exactly the same AE
event. No `X`, `DKKLMFullPlaneInterface`, crossing or protective premise is
added: they occur only inside the already constructed realization `R`. -/
theorem commonDyadicExterior_ae_all_selectedPlanarExteriorInterface
    (E : E1.BalancedPlaneLimit)
    (A : CrossingArmTails Environment Lattice Lattice E.model.π)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω)
    (hcross : ActualSameScaleCrossingInterface E.model A)
    (P : ActualUniformPositiveCircuitInput E.model)
    (X : ∀ n : ℕ, AEActualBandData.ActualExternalBoundaries
      (B := AEActualBandData.dyadicBand E.model hfinite n))
    (R : CommonDyadicExteriorRealization E A hfinite hcross P X) :
    ∀ᵐ ω ∂E.model.π, CommonDyadicExteriorEvent E hfinite X ω ∧
      ∀ i : OddFaceIndex, ∃ hC : FiniteComponentAt i.1 ω,
        let ωf : FiniteComponentEnvironment i.1 := ⟨ω, hC⟩
        let C := BoundedOddComponent.ofSeed i.1 i.2 hC
        let S := selectedPlanarExteriorInterfaceSeed i.1 i.2 ωf
        Pick.toReal S.w ∈ (filledPlanarRegion
          (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
            (Pick.toReal C.representative)))ᶜ ∧
        (S.u, S.z) ∈ planarExternalBoundaryEdges (normalizedHeight ω)
          (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
            (Pick.toReal C.representative)) ∧
        (dualBoundaryGraph C.1).Adj S.u S.z ∧
        C.potential S.u = 0 ∧ C.potential S.z = 0 ∧
        S.v ∈ C.1 ∧ C.potential S.v = evenSpin (normalizedHeight ω) S.u ∧
        C.potential S.v ≠ 0 := by
  have hall : ∀ᵐ ω ∂E.model.π, ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω :=
    R.ae_event.mono (fun _ω hω => hω.1.2.1)
  filter_upwards [R.ae_event, hall] with ω hcommon hω
  refine ⟨hcommon, ?_⟩
  intro i
  let ωf : FiniteComponentEnvironment i.1 := ⟨ω, hω i⟩
  refine ⟨hω i, (selectedPlanarExteriorInterfaceSeed_external i.1 i.2 ωf).1,
    (selectedPlanarExteriorInterfaceSeed_external i.1 i.2 ωf).2, ?_⟩
  exact selectedPlanarExteriorInterfaceSeed_potential i.1 i.2 ωf

end

end SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection
