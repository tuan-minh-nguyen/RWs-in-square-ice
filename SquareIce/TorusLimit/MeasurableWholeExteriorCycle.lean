/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.TorusLimit.CanonicalActualExternalBoundaries
import SquareIce.TorusLimit.PlanarExternalBoundaryLocality

/-!
# Measurable selection of the whole exterior cycle

The existing exterior interface selector determines only four vertices. Here
we select the entire ordered circuit by a least code among all closed,
self-avoiding signed lists which exhaust the literal planar external boundary.
The coded predicates are finite-record measurable by
`PlanarExternalBoundaryLocality`. The selected list is then used in an actual
`ActualExternalBoundaries` structure, not merely in an isolated measurability
statement.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open scoped BigOperators ENNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory Filter Classical Set
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.AEActualBandData
open SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection
open SquareIce.TorusLimit
open SquareIce.TorusLimit.PlanarExternalNoncrossing
open SquareIce.TorusLimit.PlanarExternalEnclosure

namespace SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle

noncomputable section

local instance : MeasurableSpace (List Lattice) := ⊤

/-- The consecutive unordered edges of a closed vertex list. -/
def circuitEdgeList (γ : List Lattice) : List (Sym2 Lattice) :=
  List.zipWith (s(·, ·)) γ γ.tail

/-- The same edges as an oriented-pair set. Both orientations of an external
boundary edge are retained by the planar definition. -/
def circuitEdgeSet (γ : List Lattice) : Set (Lattice × Lattice) :=
  {e | s(e.1, e.2) ∈ circuitEdgeList γ}

/-- Every pair of consecutive entries is in the consecutive-edge list. The
list in the proposition is the original list, so this keeps the positional
information needed when a signed chain is converted to a graph walk. -/
theorem isChain_mem_circuitEdgeList (γ : List Lattice) :
    γ.IsChain (fun a b => s(a, b) ∈ circuitEdgeList γ) := by
  induction γ using List.twoStepInduction with
  | nil => exact .nil
  | singleton a => exact .singleton a
  | cons_cons a b l ih ihs =>
      apply List.IsChain.cons_cons
      · simp [circuitEdgeList]
      · apply (ihs b).imp
        intro c d hcd
        simp only [circuitEdgeList, List.tail_cons, List.zipWith_cons_cons]
        exact List.mem_cons_of_mem _ hcd

/-- Concatenate adjacency evidence and zipped-edge evidence without losing
which occurrences of two vertices are adjacent. -/
theorem List.IsChain.and {α : Type*} {R S : α → α → Prop} {l : List α}
    (hR : l.IsChain R) (hS : l.IsChain S) :
    l.IsChain (fun a b => R a b ∧ S a b) := by
  induction hR with
  | nil => exact .nil
  | singleton a => exact .singleton a
  | cons_cons hr hR ih =>
      cases hS with
      | cons_cons hs hS => exact .cons_cons ⟨hr, hs⟩ (ih hS)

/-- A nonempty adjacency chain is the support of an actual graph walk. -/
theorem exists_walk_support_of_nonempty_isChain {V : Type*} {G : SimpleGraph V}
    {l : List V} (hne : l ≠ []) (hc : l.IsChain G.Adj) :
    ∃ (u v : V) (p : G.Walk u v), p.support = l := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons a l ih =>
      cases l with
      | nil => exact ⟨a, a, .nil, rfl⟩
      | cons b l =>
          have htail : (b :: l).IsChain G.Adj := (List.isChain_cons_cons.mp hc).2
          obtain ⟨v, w, p, hp⟩ := ih (List.cons_ne_nil _ _) htail
          have hv : v = b := by
            have hh : p.support.head? = some v := by
              rw [List.head?_eq_some_head p.support_ne_nil, p.head_support]
            rw [hp] at hh
            simpa using hh.symm
          subst v
          refine ⟨a, w, p.cons (List.isChain_cons_cons.mp hc).1, ?_⟩
          simp [hp]

/-- A closed, self-avoiding adjacency list of length at least four is the
support of a simple graph cycle. -/
theorem exists_isCycle_support_of_isChain {V : Type*} {G : SimpleGraph V}
    {l : List V} (hne : l ≠ []) (hc : l.IsChain G.Adj)
    (hclosed : l.head? = l.getLast?) (hnodup : l.dropLast.Nodup)
    (hlen : 4 ≤ l.length) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.support = l := by
  obtain ⟨u, v, p, hp⟩ := exists_walk_support_of_nonempty_isChain hne hc
  have hh : l.head? = some u := by
    rw [← hp, List.head?_eq_some_head p.support_ne_nil, p.head_support]
  have hg : l.getLast? = some v := by
    rw [← hp, List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
  have huv : u = v := Option.some.inj (hh.symm.trans (hclosed.trans hg))
  subst v
  have hplen : 3 ≤ p.length := by
    have hl := congrArg List.length hp
    rw [SimpleGraph.Walk.length_support] at hl
    omega
  have hnonnil : ¬p.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  have htail : p.support.tail.Nodup :=
    p.tail_support_perm_dropLast_support.nodup_iff.mpr (hp ▸ hnodup)
  refine ⟨u, p, ?_, hp⟩
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, hplen⟩
  rw [SimpleGraph.Walk.isPath_def, p.support_tail_of_not_nil hnonnil]
  exact htail

/-- A centred box radius large enough for every entry of a finite list. -/
def circuitRadius (seed : Lattice) (γ : List Lattice) : ℕ :=
  γ.toFinset.sup fun z => (z.1 - seed.1).natAbs ⊔ (z.2 - seed.2).natAbs

theorem mem_centeredFaceBox_circuitRadius {seed z : Lattice} {γ : List Lattice}
    (hz : z ∈ γ) : z ∈ centeredFaceBox seed (circuitRadius seed γ) := by
  have hle := Finset.le_sup
    (f := fun z : Lattice => (z.1 - seed.1).natAbs ⊔ (z.2 - seed.2).natAbs)
    (List.mem_toFinset.mpr hz)
  have hxN : (z.1 - seed.1).natAbs ≤ circuitRadius seed γ :=
    (le_sup_left.trans hle)
  have hyN : (z.2 - seed.2).natAbs ≤ circuitRadius seed γ :=
    (le_sup_right.trans hle)
  have hx : |z.1 - seed.1| ≤ (circuitRadius seed γ : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hxN
  have hy : |z.2 - seed.2| ≤ (circuitRadius seed γ : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hyN
  rw [mem_centeredFaceBox]
  exact ⟨⟨(abs_le.mp hx).1, (abs_le.mp hx).2⟩,
    ⟨(abs_le.mp hy).1, (abs_le.mp hy).2⟩⟩

theorem circuitInAnnulus_circuitRadius (seed : Lattice) (γ : List Lattice) :
    CircuitInAnnulus seed 0 (circuitRadius seed γ) γ :=
  List.forall_iff_forall_mem.mpr fun _z hz =>
    ⟨mem_centeredFaceBox_circuitRadius hz, Nat.zero_le _⟩

/-- An ordered simple dual-interface cycle, carrying a native signed-circuit
proof and exhausting exactly the external boundary of the seeded planar
component. -/
def OrderedWholeExteriorCycle (h : Lattice → ℤ) (seed : Lattice)
    (κ : ℤ) (γ : List Lattice) : Prop :=
  ∃ (u : Lattice) (p : (dualBoundaryGraph (complementComponent h seed)).Walk u u),
    p.IsCycle ∧ p.support = γ ∧ SignedAgreementCircuit h κ γ ∧
    ∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
      (u, z) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed))

/-- The fixed finite-record event used for measurable coded selection. -/
def CertifiedWholeExteriorCycle (h : Lattice → ℤ) (seed : Lattice)
    (κ : ℤ) (γ : List Lattice) : Prop :=
  CertifiedPlanarExternalBoundary h seed κ γ 0 (circuitRadius seed γ) (circuitEdgeSet γ)

/-- At the actual native component sign, the ordered-cycle predicate is
exactly the finite-record certified-boundary event. -/
theorem orderedWholeExteriorCycle_iff_certified
    {h : Lattice → ℤ} {seed : Lattice} (hs : OddFace seed)
    (hC : (complementComponent h seed).Finite) {κ : ℤ} {γ : List Lattice}
    (hκ : κ = (BoundedOddComponent.ofSeed seed hs hC).potential
      (BoundedOddComponent.ofSeed seed hs hC).representative) :
    OrderedWholeExteriorCycle h seed κ γ ↔ CertifiedWholeExteriorCycle h seed κ γ := by
  let C := BoundedOddComponent.ofSeed seed hs hC
  have hcomp : connectedComponentIn (embeddedAgreementEdges h)ᶜ
      (Pick.toReal C.representative) =
      connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) :=
    planarComponent_eq_of_complementComponent_eq C.2.2.choose_spec.1 hs
      C.complementComponent_representative
  subst κ
  constructor
  · rintro ⟨u, p, hpc, hps, hsigned, hedges⟩
    subst γ
    have hexternal : ∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
        (u, z) ∈ planarExternalBoundaryEdges h
          (connectedComponentIn (embeddedAgreementEdges h)ᶜ
            (Pick.toReal C.representative)) := by
      intro u z
      rw [hcomp]
      exact hedges
    refine ⟨hsigned, circuitInAnnulus_circuitRadius _ _, ?_, ?_⟩
    · exact mem_interior_of_mem_component C hpc hexternal hsigned
        (seed_mem_complementComponent h seed)
    · ext e
      change (e ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed))) ↔
        s(e.1, e.2) ∈ List.zipWith (s(·, ·)) p.support p.support.tail
      rw [← SimpleGraph.Walk.edges_eq_zipWith_support]
      exact hedges.symm
  · rintro ⟨hsigned, _hann, _hin, hext⟩
    have hchain : γ.IsChain (dualBoundaryGraph (complementComponent h seed)).Adj := by
      refine (List.IsChain.and hsigned.path.2 (isChain_mem_circuitEdgeList γ)).imp ?_
      intro a b hab
      have he : (a, b) ∈ planarExternalBoundaryEdges h
          (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)) := by
        have hmem : (a, b) ∈ circuitEdgeSet γ := hab.2
        rw [← hext] at hmem
        exact hmem
      have he' : (a, b) ∈ planarExternalBoundaryEdges h
          (connectedComponentIn (embeddedAgreementEdges h)ᶜ
            (Pick.toReal C.representative)) := by
        rw [hcomp]
        exact he
      exact planarExternalBoundaryGraph_adj_dual C he'
    have hne : γ ≠ [] := List.ne_nil_of_length_pos (by
      have := hsigned.2.2.2
      omega)
    obtain ⟨u, p, hpc, hps⟩ := exists_isCycle_support_of_isChain hne hchain
      hsigned.2.1 hsigned.2.2.1 (by have := hsigned.2.2.2; omega)
    refine ⟨u, p, hpc, hps, hsigned, ?_⟩
    intro a b
    have hpedge : s(a, b) ∈ p.edges ↔ (a, b) ∈ circuitEdgeSet γ := by
      rw [SimpleGraph.Walk.edges_eq_zipWith_support, hps]
      rfl
    exact hpedge.trans (Set.ext_iff.mp hext (a, b)).symm

/-- The component-indexed representative has the same potential as the odd
seed used to define the component. -/
theorem componentPotential_representative_eq_seed
    {h : Lattice → ℤ} {seed : Lattice} (hs : OddFace seed)
    (hC : (complementComponent h seed).Finite) :
    (BoundedOddComponent.ofSeed seed hs hC).potential
        (BoundedOddComponent.ofSeed seed hs hC).representative =
      componentPotential h seed hC seed := by
  let C := BoundedOddComponent.ofSeed seed hs hC
  have hconst : C.potential seed = C.potential C.representative := by
    unfold BoundedOddComponent.potential
    apply componentPotential_eq_seed_of_mem_actual
      (componentPotential_gradient h C.representative
        C.finite_complementComponent_representative)
    rw [C.complementComponent_representative]
    exact seed_mem_complementComponent h seed
  exact hconst.symm.trans (BoundedOddComponent.potential_ofSeed seed hs hC seed)

/-- A natural number codes both a sign and a complete proposed circuit. -/
def wholeExteriorCodePredicate (seed : Lattice) (_hs : OddFace seed) (n : ℕ)
    (ω : FiniteComponentEnvironment seed) : Prop :=
  let c : ℤ × List Lattice := Denumerable.ofNat (ℤ × List Lattice) n
  c.1 = componentPotentialOrZero (normalizedHeight ω.1) seed seed ∧
    CertifiedWholeExteriorCycle (normalizedHeight ω.1) seed c.1 c.2

/-- Every finite component has a code for a genuine ordered exterior cycle. -/
theorem exists_wholeExteriorCode (seed : Lattice) (hs : OddFace seed)
    (ω : FiniteComponentEnvironment seed) :
    ∃ n, wholeExteriorCodePredicate seed hs n ω := by
  let C := BoundedOddComponent.ofSeed seed hs ω.2
  let S := selectedPlanarExteriorInterfaceSeed seed hs ω
  obtain ⟨p, hpc, hedges, hsigned⟩ := exists_ordered_planarExternalBoundary C S
    (selectedPlanarExteriorInterfaceSeed_external seed hs ω).2
  have hcomp : connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω.1))ᶜ
      (Pick.toReal C.representative) =
      connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω.1))ᶜ
        (Pick.toReal seed) :=
    planarComponent_eq_of_complementComponent_eq C.2.2.choose_spec.1 hs
      C.complementComponent_representative
  have ho : OrderedWholeExteriorCycle (normalizedHeight ω.1) seed
      (C.potential C.representative) p.support := by
    refine ⟨S.u, p, hpc, rfl, hsigned, ?_⟩
    intro u z
    rw [← hcomp]
    exact hedges
  have hcert : CertifiedWholeExteriorCycle (normalizedHeight ω.1) seed
      (C.potential C.representative) p.support :=
    (orderedWholeExteriorCycle_iff_certified hs ω.2 rfl).mp ho
  refine ⟨Encodable.encode (C.potential C.representative, p.support), ?_⟩
  simp only [wholeExteriorCodePredicate, Denumerable.ofNat_encode]
  refine ⟨?_, hcert⟩
  rw [componentPotential_representative_eq_seed hs ω.2,
    componentPotentialOrZero_of_finite ω.2]

/-- Every coded certificate is arrow-cylinder measurable on the actual finite
component subtype. -/
theorem measurableSet_wholeExteriorCodePredicate (seed : Lattice) (hs : OddFace seed)
    (n : ℕ) : MeasurableSet {ω : FiniteComponentEnvironment seed |
      wholeExteriorCodePredicate seed hs n ω} := by
  let c : ℤ × List Lattice := Denumerable.ofNat (ℤ × List Lattice) n
  have hsign : MeasurableSet {ω : FiniteComponentEnvironment seed |
      c.1 = componentPotentialOrZero (normalizedHeight ω.1) seed seed} := by
    exact measurableSet_eq_fun measurable_const
      ((measurable_componentPotentialOrZero seed seed).comp measurable_subtype_coe)
  have hcert : MeasurableSet {ω : FiniteComponentEnvironment seed |
      CertifiedWholeExteriorCycle (normalizedHeight ω.1) seed c.1 c.2} := by
    exact (measurableSet_certifiedPlanarExternalBoundary seed hs c.1 c.2 0
      (circuitRadius seed c.2) (circuitEdgeSet c.2)).preimage measurable_subtype_coe
  exact hsign.inter hcert

/-- Least code of a sign/whole-cycle pair on a finite-component environment. -/
noncomputable def wholeExteriorCycleCode (seed : Lattice) (hs : OddFace seed)
    (ω : FiniteComponentEnvironment seed) : ℕ :=
  Nat.find (exists_wholeExteriorCode seed hs ω)

/-- The sign returned by the least-code pair. -/
noncomputable def selectedWholeExteriorSign (seed : Lattice) (hs : OddFace seed)
    (ω : FiniteComponentEnvironment seed) : ℤ :=
  (Denumerable.ofNat (ℤ × List Lattice) (wholeExteriorCycleCode seed hs ω)).1

/-- The entire ordered circuit returned by the least-code pair. -/
noncomputable def selectedWholeExteriorCircuit (seed : Lattice) (hs : OddFace seed)
    (ω : FiniteComponentEnvironment seed) : List Lattice :=
  (Denumerable.ofNat (ℤ × List Lattice) (wholeExteriorCycleCode seed hs ω)).2

theorem selected_wholeExteriorCode_spec (seed : Lattice) (hs : OddFace seed)
    (ω : FiniteComponentEnvironment seed) :
    selectedWholeExteriorSign seed hs ω =
        componentPotentialOrZero (normalizedHeight ω.1) seed seed ∧
      CertifiedWholeExteriorCycle (normalizedHeight ω.1) seed
        (selectedWholeExteriorSign seed hs ω)
        (selectedWholeExteriorCircuit seed hs ω) := by
  simpa only [selectedWholeExteriorSign, selectedWholeExteriorCircuit,
    wholeExteriorCycleCode, wholeExteriorCodePredicate] using
    Nat.find_spec (exists_wholeExteriorCode seed hs ω)

/-- Least-code selection of the sign is measurable. -/
theorem measurable_selectedWholeExteriorSign (seed : Lattice) (hs : OddFace seed) :
    Measurable (selectedWholeExteriorSign seed hs) := by
  unfold selectedWholeExteriorSign wholeExteriorCycleCode
  exact Measurable.find
    (f := fun n (_ω : FiniteComponentEnvironment seed) =>
      (Denumerable.ofNat (ℤ × List Lattice) n).1)
    (p := fun n ω => wholeExteriorCodePredicate seed hs n ω)
    (fun _ => measurable_const)
    (measurableSet_wholeExteriorCodePredicate seed hs) (exists_wholeExteriorCode seed hs)

/-- Least-code selection of the whole circuit is measurable. -/
theorem measurable_selectedWholeExteriorCircuit (seed : Lattice) (hs : OddFace seed) :
    Measurable (selectedWholeExteriorCircuit seed hs) := by
  unfold selectedWholeExteriorCircuit wholeExteriorCycleCode
  exact Measurable.find
    (f := fun n (_ω : FiniteComponentEnvironment seed) =>
      (Denumerable.ofNat (ℤ × List Lattice) n).2)
    (p := fun n ω => wholeExteriorCodePredicate seed hs n ω)
    (fun _ => measurable_const)
    (measurableSet_wholeExteriorCodePredicate seed hs) (exists_wholeExteriorCode seed hs)

/-- The selected pair is an actual ordered, exhaustive exterior cycle. -/
theorem selected_orderedWholeExteriorCycle (seed : Lattice) (hs : OddFace seed)
    (ω : FiniteComponentEnvironment seed) :
    OrderedWholeExteriorCycle (normalizedHeight ω.1) seed
      (selectedWholeExteriorSign seed hs ω)
      (selectedWholeExteriorCircuit seed hs ω) := by
  apply (orderedWholeExteriorCycle_iff_certified hs ω.2 ?_).mpr
  · exact (selected_wholeExteriorCode_spec seed hs ω).2
  · have hsig := (selected_wholeExteriorCode_spec seed hs ω).1
    rw [componentPotentialOrZero_of_finite ω.2] at hsig
    exact hsig.trans (componentPotential_representative_eq_seed hs ω.2).symm

theorem selectedWholeExteriorSign_eq_componentPotential
    (seed : Lattice) (hs : OddFace seed) (ω : FiniteComponentEnvironment seed) :
    selectedWholeExteriorSign seed hs ω =
      (BoundedOddComponent.ofSeed seed hs ω.2).potential
        (BoundedOddComponent.ofSeed seed hs ω.2).representative := by
  have hsig := (selected_wholeExteriorCode_spec seed hs ω).1
  rw [componentPotentialOrZero_of_finite ω.2] at hsig
  exact hsig.trans (componentPotential_representative_eq_seed hs ω.2).symm

theorem selected_signedWholeExteriorCircuit (seed : Lattice) (hs : OddFace seed)
    (ω : FiniteComponentEnvironment seed) :
    SignedAgreementCircuit (normalizedHeight ω.1)
      (selectedWholeExteriorSign seed hs ω)
      (selectedWholeExteriorCircuit seed hs ω) := by
  obtain ⟨_u, _p, _hpc, _hps, hsigned, _hedges⟩ :=
    selected_orderedWholeExteriorCycle seed hs ω
  exact hsigned

/-- Total sign field, defaulting to `+1` away from its finite-component
event. -/
noncomputable def selectedWholeExteriorSignOrOne (seed : Lattice) (hs : OddFace seed)
    (ω : Environment) : ℤ :=
  if hC : FiniteComponentAt seed ω then selectedWholeExteriorSign seed hs ⟨ω, hC⟩ else 1

/-- Total circuit field, defaulting to the empty list away from its
finite-component event. -/
noncomputable def selectedWholeExteriorCircuitOrEmpty (seed : Lattice) (hs : OddFace seed)
    (ω : Environment) : List Lattice :=
  if hC : FiniteComponentAt seed ω then selectedWholeExteriorCircuit seed hs ⟨ω, hC⟩ else []

@[simp] theorem selectedWholeExteriorSignOrOne_of_finite
    (seed : Lattice) (hs : OddFace seed) (ω : Environment) (hC : FiniteComponentAt seed ω) :
    selectedWholeExteriorSignOrOne seed hs ω = selectedWholeExteriorSign seed hs ⟨ω, hC⟩ := by
  simp [selectedWholeExteriorSignOrOne, hC]

@[simp] theorem selectedWholeExteriorCircuitOrEmpty_of_finite
    (seed : Lattice) (hs : OddFace seed) (ω : Environment) (hC : FiniteComponentAt seed ω) :
    selectedWholeExteriorCircuitOrEmpty seed hs ω =
      selectedWholeExteriorCircuit seed hs ⟨ω, hC⟩ := by
  simp [selectedWholeExteriorCircuitOrEmpty, hC]

theorem measurable_selectedWholeExteriorSignOrOne (seed : Lattice) (hs : OddFace seed) :
    Measurable (selectedWholeExteriorSignOrOne seed hs) := by
  unfold selectedWholeExteriorSignOrOne
  exact Measurable.dite (measurable_selectedWholeExteriorSign seed hs)
    measurable_const (measurableSet_finiteComponentAt seed)

theorem measurable_selectedWholeExteriorCircuitOrEmpty (seed : Lattice) (hs : OddFace seed) :
    Measurable (selectedWholeExteriorCircuitOrEmpty seed hs) := by
  unfold selectedWholeExteriorCircuitOrEmpty
  exact Measurable.dite (measurable_selectedWholeExteriorCircuit seed hs)
    measurable_const (measurableSet_finiteComponentAt seed)

theorem selectedWholeExteriorSignOrOne_values (seed : Lattice) (hs : OddFace seed)
    (ω : Environment) : selectedWholeExteriorSignOrOne seed hs ω = 1 ∨
      selectedWholeExteriorSignOrOne seed hs ω = -1 := by
  classical
  by_cases hC : FiniteComponentAt seed ω
  · rw [selectedWholeExteriorSignOrOne_of_finite seed hs ω hC,
      (selected_wholeExteriorCode_spec seed hs ⟨ω, hC⟩).1,
      componentPotentialOrZero_of_finite hC]
    exact componentPotential_seed_eq_one_or_neg_one (normalizedHeight ω) hs hC
  · simp [selectedWholeExteriorSignOrOne, hC]

/-- The Jordan interior of the same selected signed circuit. -/
noncomputable def selectedWholeExteriorInterior (seed : Lattice) (hs : OddFace seed)
    (ω : Environment) (hC : FiniteComponentAt seed ω) : Set (ℝ × ℝ) :=
  boundedComplementInterior (agreementCircuitPolygon
    (selected_signedWholeExteriorCircuit seed hs ⟨ω, hC⟩))

private theorem agreementCircuitPolygon_eq_of_support_eq
    {h : Lattice → ℤ} {κ κ' : ℤ} {γ δ : List Lattice} (hγ : γ = δ)
    (C : SignedAgreementCircuit h κ γ) (D : SignedAgreementCircuit h κ' δ) :
    agreementCircuitPolygon C = agreementCircuitPolygon D := by
  subst δ
  rfl

/-- Every nonzero native potential lies on the bounded Jordan side of the
same selected whole circuit. -/
theorem mem_selectedWholeExteriorInterior_of_componentPotential_ne_zero
    (seed : Lattice) (hs : OddFace seed) (ω : Environment)
    (hC : FiniteComponentAt seed ω) {x : Lattice}
    (hx : componentPotential (normalizedHeight ω) seed hC x ≠ 0) :
    Pick.toReal x ∈ selectedWholeExteriorInterior seed hs ω hC := by
  change (complementComponent (normalizedHeight ω) seed).Finite at hC
  let C := BoundedOddComponent.ofSeed seed hs hC
  obtain ⟨u, p, hpc, hps, hsigned, hedges⟩ :=
    selected_orderedWholeExteriorCycle seed hs ⟨ω, hC⟩
  have hcomp : connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
      (Pick.toReal C.representative) =
      connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
        (Pick.toReal seed) :=
    planarComponent_eq_of_complementComponent_eq C.2.2.choose_spec.1 hs
      C.complementComponent_representative
  have hexternal : ∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
      (u, z) ∈ planarExternalBoundaryEdges (normalizedHeight ω)
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
          (Pick.toReal C.representative)) := by
    intro u z
    rw [hcomp]
    exact hedges
  have hκ := selectedWholeExteriorSign_eq_componentPotential seed hs ⟨ω, hC⟩
  have hsignedC : SignedAgreementCircuit (normalizedHeight ω)
      (C.potential C.representative) p.support := by
    rw [hps, ← hκ]
    exact hsigned
  have hxC : C.potential x ≠ 0 := by
    change (BoundedOddComponent.ofSeed seed hs hC).potential x ≠ 0
    rwa [BoundedOddComponent.potential_ofSeed]
  have hin := mem_interior_of_componentPotential_ne_zero C hpc hexternal hsignedC hxC
  have hpoly : agreementCircuitPolygon
      (selected_signedWholeExteriorCircuit seed hs ⟨ω, hC⟩) =
      agreementCircuitPolygon hsignedC :=
    agreementCircuitPolygon_eq_of_support_eq hps.symm _ _
  unfold selectedWholeExteriorInterior
  rw [hpoly]
  exact hin

/-- Actual external-boundary data whose circuit is the new measurable whole
exterior selector. -/
noncomputable def measurableCanonicalActualExternalBoundaries
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (hcomplete : SeedComplete B) : ActualExternalBoundaries (B := B) where
  seed_complete := hcomplete
  interior ω i := if hC : FiniteComponentAt (B.seed i) ω then
    selectedWholeExteriorInterior (B.seed i) (B.oddSeed i) ω hC else ∅
  boundarySign ω i := selectedWholeExteriorSignOrOne (B.seed i) (B.oddSeed i) ω
  boundarySign_values ω i := selectedWholeExteriorSignOrOne_values (B.seed i) (B.oddSeed i) ω
  circuit ω i := selectedWholeExteriorCircuitOrEmpty (B.seed i) (B.oddSeed i) ω
  signedCircuit ω hfinite i := by
    rw [selectedWholeExteriorSignOrOne_of_finite (B.seed i) (B.oddSeed i) ω (hfinite i),
      selectedWholeExteriorCircuitOrEmpty_of_finite (B.seed i) (B.oddSeed i) ω (hfinite i)]
    exact selected_signedWholeExteriorCircuit (B.seed i) (B.oddSeed i) ⟨ω, hfinite i⟩
  active_mem_interior ω hfinite i x hx := by
    rw [show (if hC : FiniteComponentAt (B.seed i) ω then
      selectedWholeExteriorInterior (B.seed i) (B.oddSeed i) ω hC else ∅) =
      selectedWholeExteriorInterior (B.seed i) (B.oddSeed i) ω (hfinite i) from
      dif_pos (hfinite i)]
    exact mem_selectedWholeExteriorInterior_of_componentPotential_ne_zero
      (B.seed i) (B.oddSeed i) ω (hfinite i) hx

/-- The circuit field of the intended external-boundary object is measurable
at every mark, on the whole environment rather than only up to a null set. -/
theorem measurable_measurableCanonicalActualExternalBoundaries_circuit
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (hcomplete : SeedComplete B) (i : ι) :
    Measurable (fun ω => (measurableCanonicalActualExternalBoundaries B hcomplete).circuit ω i) :=
  measurable_selectedWholeExteriorCircuitOrEmpty (B.seed i) (B.oddSeed i)

/-- The native sign field is measurable as well. -/
theorem measurable_measurableCanonicalActualExternalBoundaries_sign
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (hcomplete : SeedComplete B) (i : ι) :
    Measurable (fun ω =>
      (measurableCanonicalActualExternalBoundaries B hcomplete).boundarySign ω i) :=
  measurable_selectedWholeExteriorSignOrOne (B.seed i) (B.oddSeed i)

/-- Canonical external data with measurable whole circuits for the `n`-th
saturated native dyadic band. -/
noncomputable def measurableCanonicalDyadicExternalBoundaries
    (E : SquareIce.TorusLimit.E1.BalancedPlaneLimit)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω)
    (n : ℕ) : ActualExternalBoundaries
      (B := AEActualBandData.dyadicBand E.model hfinite n) :=
  measurableCanonicalActualExternalBoundaries (AEActualBandData.dyadicBand E.model hfinite n)
    (AEActualBandData.seedComplete_of_isSeedSaturated _
      (AEActualBandData.saturated_isSeedSaturated E.model (dyadicScale n) hfinite))

/-- Countably many marked components have their selected ordered exterior
cycles on one common probability-one event. -/
theorem ae_all_selectedWholeExteriorCycles
    {D : StationaryModel} {ι : Type*} [Countable ι] (B : AEActualBandData D ι) :
    ∀ᵐ ω ∂D.π, ∀ i : ι,
      OrderedWholeExteriorCycle (normalizedHeight ω) (B.seed i)
        (selectedWholeExteriorSignOrOne (B.seed i) (B.oddSeed i) ω)
        (selectedWholeExteriorCircuitOrEmpty (B.seed i) (B.oddSeed i) ω) := by
  have hall : ∀ᵐ ω ∂D.π, ∀ i : ι, FiniteComponentAt (B.seed i) ω :=
    ae_all_iff.mpr B.finiteComponent_ae
  filter_upwards [hall] with ω hω
  intro i
  rw [selectedWholeExteriorSignOrOne_of_finite (B.seed i) (B.oddSeed i) ω (hω i),
    selectedWholeExteriorCircuitOrEmpty_of_finite (B.seed i) (B.oddSeed i) ω (hω i)]
  exact selected_orderedWholeExteriorCycle (B.seed i) (B.oddSeed i) ⟨ω, hω i⟩

end
end SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle
