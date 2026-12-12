import SquareIce.TorusLimit.O1ExteriorComponentInvariance
import SquareIce.TorusLimit.O1PhysicalNesting
import SquareIce.Analysis.O2NativeCelwideTwoCircuitLocalization
import SquareIce.TorusLimit.MeasurableFiniteCircuitParent
import SquareIce.TorusLimit.MeasurablePlanarExteriorSelection

/-!
Unelaborated source draft. A valid ordered exterior list is a finite-height
persistent event. Select its least natural code, not an arbitrary classical
choice of a walk depending on the whole environment.
-/

open Set Classical Filter MeasureTheory
open SquareIce SquareIce.InfiniteVolume SquareIce.Components SquareIce.TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.FiniteParentExternalBoundary
open SquareIce.Analysis.O2NativeCelwideTwoCircuit
open SquareIce.TorusLimit.O1PhysicalNesting
open SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection

namespace SquareIce.TorusLimit.O1MeasurableExteriorCircuit

noncomputable section

/-- The unordered edges of a fixed closed list. -/
def ListEdge (γ : List Lattice) (u z : Lattice) : Prop :=
  ∃ k : ℕ, ∃ hk : k + 1 < γ.length,
    s(u,z) = s(γ[k]'(by omega), γ[k+1])

lemma walk_edges_iff_ListEdge {G : SimpleGraph Lattice} {r : Lattice}
    (p : G.Walk r r) (u z : Lattice) : s(u,z) ∈ p.edges ↔ ListEdge p.support u z := by
  rw [SimpleGraph.Walk.mk_mem_edges_iff_exists]
  constructor
  · rintro ⟨k,hk,he⟩
    have hk' : k+1 < p.support.length := by
      rw [SimpleGraph.Walk.length_support]
      omega
    refine ⟨k,hk',?_⟩
    simpa only [p.getVert_eq_support_getElem hk.le,
      p.getVert_eq_support_getElem (by omega : k+1 ≤ p.length)] using he
  · rintro ⟨k,hk,he⟩
    have hk' : k < p.length := by
      rw [SimpleGraph.Walk.length_support] at hk
      omega
    refine ⟨k,hk',?_⟩
    rw [p.getVert_eq_support_getElem hk'.le,
      p.getVert_eq_support_getElem (by omega : k+1 ≤ p.length)]
    exact he

/-- A fixed signed list with exactly the actual exterior edges. -/
def ExteriorRecordAt (seed : Lattice) (γ : List Lattice) (ω : Environment) : Prop :=
  ∃ hC : FiniteComponentAt seed ω,
    SignedAgreementCircuit (normalizedHeight ω)
      (componentPotential (normalizedHeight ω) seed hC seed) γ ∧
    ∀ u z : Lattice, ListEdge γ u z ↔
      (u,z) ∈ planarExternalBoundaryEdges (normalizedHeight ω)
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ (Pick.toReal seed))

/-- Every finite odd component has at least one admissible list. -/
lemma exists_exteriorRecordAt (seed : Lattice) (hs : OddFace seed)
    (ω : Environment) (hf : FiniteComponentAt seed ω) : ∃ γ, ExteriorRecordAt seed γ ω := by
  let h := normalizedHeight ω
  let C := BoundedOddComponent.ofSeed seed hs hf
  let E := Classical.choice (nonempty_nativeExteriorEnclosure C)
  have hseed : seed ∈ C.1 := seed_mem_complementComponent h seed
  have hsign : C.potential C.representative = componentPotential h seed hf seed :=
    (cross_const C C hseed).symm.trans (BoundedOddComponent.potential_ofSeed seed hs hf seed)
  have hsame : complementComponent h C.representative = complementComponent h seed :=
    C.complementComponent_representative
  have hedges := planarExternalBoundaryEdges_eq_of_same_finite_component
    C.2.2.choose_spec.1 hs C.finite_complementComponent_representative hf hsame
  refine ⟨E.walk.support, hf, ?_, ?_⟩
  · rw [← hsign]
    exact E.signedCircuit
  · intro u z
    rw [← walk_edges_iff_ListEdge E.walk u z, ← hedges]
    exact E.externalEdges

/-- Both validity and exhaustive exteriority persist under a finite-height
observation. The latter is not inferred merely from circuit validity. -/
lemma heightLocallyPersistent_exteriorRecordAt (seed : Lattice) (hs : OddFace seed)
    (γ : List Lattice) : HeightLocallyPersistent (ExteriorRecordAt seed γ) := by
  rintro ω ⟨hf,hγ,hEdges⟩
  let R := finiteCoordinateBound hf
  obtain ⟨s,hpersist⟩ := heightLocallyPersistent_fixedAgreementCircuit
    (componentPotential (normalizedHeight ω) seed hf seed) γ ω hγ
  refine ⟨boxFaces (R+1) ∪ s, ?_⟩
  intro η hη
  have hagree : ∀ z ∈ boxFaces (R+1), normalizedHeight ω z = normalizedHeight η z :=
    fun z hz => (hη z (Finset.mem_union_left _ hz)).symm
  have hcomp := complementComponent_eq_of_agree_on_box hf hagree
    (containedInBox_finiteCoordinateBound hf)
  have hfη : FiniteComponentAt seed η := by
    change (complementComponent (normalizedHeight η) seed).Finite
    rw [hcomp]
    exact hf
  have hd := componentData_eq_of_agree_on_box hf hfη hagree
    (containedInBox_finiteCoordinateBound hf) seed
  have hγ' := hpersist η (fun z hz => hη z (Finset.mem_union_right _ hz))
  have hExt := planarExternalBoundaryEdges_eq_of_same_finite_component hs hs hf hfη hcomp.symm
  refine ⟨hfη, ?_, ?_⟩
  · rw [← hd.2.1]
    exact hγ'
  · intro u z
    rw [← hExt]
    exact hEdges u z

lemma measurableSet_exteriorRecordAt (seed : Lattice) (hs : OddFace seed) (γ : List Lattice) :
    MeasurableSet {ω | ExteriorRecordAt seed γ ω} :=
  measurableSet_of_heightLocallyPersistent (heightLocallyPersistent_exteriorRecordAt seed hs γ)

/-- Total decoding; the empty-list default is never a valid exterior record. -/
def decodeCircuit (n : ℕ) : List Lattice := (Encodable.decode n).getD []

lemma exists_circuitCode (seed : Lattice) (hs : OddFace seed)
    (ω : FiniteComponentEnvironment seed) :
    ∃ n, ExteriorRecordAt seed (decodeCircuit n) ω.1 := by
  obtain ⟨γ,hγ⟩ := exists_exteriorRecordAt seed hs ω.1 ω.2
  refine ⟨Encodable.encode γ, ?_⟩
  simpa [decodeCircuit] using hγ

def exteriorCode (seed : Lattice) (hs : OddFace seed) (ω : FiniteComponentEnvironment seed) : ℕ :=
  Nat.find (exists_circuitCode seed hs ω)

lemma exteriorCode_spec (seed : Lattice) (hs : OddFace seed) (ω : FiniteComponentEnvironment seed) :
    ExteriorRecordAt seed (decodeCircuit (exteriorCode seed hs ω)) ω.1 :=
  Nat.find_spec (exists_circuitCode seed hs ω)

lemma measurable_exteriorCode (seed : Lattice) (hs : OddFace seed) :
    Measurable (exteriorCode seed hs) := by
  unfold exteriorCode
  apply Measurable.find (fun _ => measurable_const) _ (exists_circuitCode seed hs)
  intro n
  exact measurable_subtype_coe (measurableSet_exteriorRecordAt seed hs (decodeCircuit n))

/-- Total measurable natural code, with a default off the finite event. -/
def exteriorCodeOrZero (seed : Lattice) (hs : OddFace seed) (ω : Environment) : ℕ :=
  if hf : FiniteComponentAt seed ω then exteriorCode seed hs ⟨ω,hf⟩ else 0

lemma measurable_exteriorCodeOrZero (seed : Lattice) (hs : OddFace seed) :
    Measurable (exteriorCodeOrZero seed hs) := by
  unfold exteriorCodeOrZero
  exact Measurable.dite (measurable_exteriorCode seed hs) measurable_const
    (measurableSet_finiteComponentAt seed)

/-- The Jordan interior determined by the code alone. -/
def interiorOfCode (n : ℕ) : Set (ℝ × ℝ) :=
  if hp : 0 < (decodeCircuit n).dropLast.length then
    boundedComplementInterior (closedListPolygon (decodeCircuit n).dropLast hp)
  else ∅

/-- The canonical representative of a physical component is its least
natural lattice code. This is a predicate on ordinary odd seeds. -/
def IsCanonicalRepresentative (seed : Lattice) (ω : Environment) : Prop :=
  ∀ v ∈ complementComponent (normalizedHeight ω) seed,
    Encodable.encode seed ≤ Encodable.encode v

lemma measurable_isCanonicalRepresentative (seed : Lattice) :
    Measurable (IsCanonicalRepresentative seed) := by
  unfold IsCanonicalRepresentative
  apply Measurable.forall
  intro v
  apply Measurable.imp
  · exact measurableSet_setOfPred.mp (measurableSet_mem_complementComponent seed v)
  · exact measurable_const

/-- The order relation is measurable since its two arguments are natural
codes. No measurability of a map into a space of arbitrary planar sets is
required. -/
def codePrec (i j : OddFaceIndex) (ω : Environment) : Prop :=
  interiorOfCode (exteriorCodeOrZero i.1 i.2 ω) ⊂
    interiorOfCode (exteriorCodeOrZero j.1 j.2 ω)

lemma measurable_codePrec (i j : OddFaceIndex) : Measurable (codePrec i j) := by
  let f : ℕ × ℕ → Prop := fun a => interiorOfCode a.1 ⊂ interiorOfCode a.2
  exact (measurable_of_countable f).comp
    ((measurable_exteriorCodeOrZero i.1 i.2).prodMk (measurable_exteriorCodeOrZero j.1 j.2))

/-- The actual potential activity of a canonical odd seed. -/
def activeRep (i : OddFaceIndex) (x : Lattice) (ω : Environment) : Prop :=
  IsCanonicalRepresentative i.1 ω ∧ componentPotentialOrZero (normalizedHeight ω) i.1 x ≠ 0

lemma measurable_activeRep (i : OddFaceIndex) (x : Lattice) : Measurable (activeRep i x) := by
  apply Measurable.and (measurable_isCanonicalRepresentative i.1)
  rw [← measurableSet_setOfPred]
  exact (measurableSet_eq_fun (measurable_componentPotentialOrZero i.1 x) measurable_const).compl

/-- The global consecutive relation over all canonical physical representatives.
The equivalence of code interiors with the chosen NativeExteriorEnclosure
interiors must be proved before using this as the geometric parent relation. -/
def codeConsecutiveAt (x : Lattice) (i j : OddFaceIndex) (ω : Environment) : Prop :=
  activeRep i x ω ∧ activeRep j x ω ∧ codePrec i j ω ∧
    ∀ k : OddFaceIndex, activeRep k x ω → ¬(codePrec i k ω ∧ codePrec k j ω)

lemma measurable_codeConsecutiveAt (x : Lattice) (i j : OddFaceIndex) :
    Measurable (codeConsecutiveAt x i j) := by
  apply Measurable.and (measurable_activeRep i x)
  apply Measurable.and (measurable_activeRep j x)
  apply Measurable.and (measurable_codePrec i j)
  apply Measurable.forall
  intro k
  apply Measurable.imp (measurable_activeRep k x)
  rw [← measurableSet_setOfPred]
  exact (Measurable.and (measurable_codePrec i k) (measurable_codePrec k j)).setOf.compl

end
end SquareIce.TorusLimit.O1MeasurableExteriorCircuit
