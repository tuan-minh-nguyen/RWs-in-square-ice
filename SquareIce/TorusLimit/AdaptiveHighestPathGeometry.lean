import SquareIce.TorusLimit.AdaptiveGeometricConditioning
import SquareIce.TorusLimit.GeometricHighestPathInterface

set_option warningAsError true

/-!
# Fibre-stable previous paths and interior next-path avoidance

This module isolates the deterministic part of the adaptive highest-path
observation which does not freeze the next crossing. A finite history of
actual signed paths, with all vertices and edge squares in the exterior, is an
exterior event. Consequently its conjunction with a full exterior fibre is
exactly that fibre whenever the reference state satisfies the history.

A later path strictly contained in the polar interior avoids the endpoints of
all canonically prescribed exterior edges. It is vertex-disjoint from every
nontrivial previous path in such a history. No highest-path selector, global
bad-event fibre inclusion, circuit probability, or adaptive decrement is
constructed here.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory Set

namespace SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry

open InfiniteVolume DKKLMPolarExplored ProjectedSignedLaw
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.ProtectiveDisjointness
open SquareIce.OrderedRectangleCrossings

noncomputable section

variable {L : ℕ} [NeZero L]

/-- A finite geometric history records actual signed paths and their auxiliary
open edges. It deliberately contains no start-index history and no assertion
about any later path. -/
def FixedSignedPathHistory (P : List (Bool × List Lattice))
    (a : ZeroWindingState L) : Prop :=
  ∀ p : Bool × List Lattice, p ∈ P → OpenSignedAgreementPath a p.1 p.2

/-- The event that a prescribed finite geometric path history is present. -/
def fixedSignedPathHistoryEvent (P : List (Bool × List Lattice)) :
    Set (ZeroWindingState L) :=
  {a | FixedSignedPathHistory P a}

/-- Every vertex and every edge square of every path in the history is read by
the polar exterior observation. -/
def ExteriorSignedPathHistorySupport (D : PolarDomain L)
    (P : List (Bool × List Lattice)) : Prop :=
  ∀ p : Bool × List Lattice, p ∈ P → ExteriorObservationCircuitSupport D p.2

/-- Exterior-supported geometric histories are genuine exterior events. -/
theorem isPolarExteriorEvent_fixedSignedPathHistoryEvent
    (D : PolarDomain L) (P : List (Bool × List Lattice))
    (hP : ExteriorSignedPathHistorySupport D P) :
    IsPolarExteriorEvent D (fixedSignedPathHistoryEvent P) := by
  intro a b hh he
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  exact openSignedAgreementPath_congr_of_sameExterior hh he (hP p hp)

/-- Membership in an exterior-supported history is constant on a full exterior
fibre. -/
theorem fixedSignedPathHistory_congr_of_mem_fibre {D : PolarDomain L}
    {P : List (Bool × List Lattice)} (hP : ExteriorSignedPathHistorySupport D P)
    {a : ZeroWindingState L} {b : ZeroWindingState L}
    (hb : b ∈ polarExteriorFibre D a) :
    a ∈ fixedSignedPathHistoryEvent P ↔ b ∈ fixedSignedPathHistoryEvent P :=
  isPolarExteriorEvent_fixedSignedPathHistoryEvent D P hP
    (fun x hx => (hb.1 x hx).symm) (fun q hq => (hb.2 q hq).symm)

/-- Adding a satisfied exterior-supported history to its full exterior fibre
does not shrink the fibre. -/
theorem fixedSignedPathHistoryEvent_inter_fibre_eq_fibre {D : PolarDomain L}
    {P : List (Bool × List Lattice)} (hP : ExteriorSignedPathHistorySupport D P)
    {a : ZeroWindingState L} (ha : a ∈ fixedSignedPathHistoryEvent P) :
    fixedSignedPathHistoryEvent P ∩ polarExteriorFibre D a =
      polarExteriorFibre D a := by
  apply Set.inter_eq_right.mpr
  exact polarExteriorFibre_subset_of_isPolarExteriorEvent
    (isPolarExteriorEvent_fixedSignedPathHistoryEvent D P hP) ha

/-- The combined positive contour, negative crossing scars, and fixed previous
path history are an exact description of the full exterior fibre. -/
theorem contour_scars_history_conditioning_eq_fibre (hL : Even L)
    {D : PolarDomain L} {γ : List Lattice} {S : Set (Vertex L)}
    {P : List (Bool × List Lattice)}
    (hγ : ExteriorObservationCircuitSupport D γ) (hS : CrossingBoundaryScars D S)
    (hP : ExteriorSignedPathHistorySupport D P) {a : ZeroWindingState L}
    (haγ : a ∈ positiveBoundaryPreimage γ)
    (haS : a ∈ negativeBoundaryPreimage S)
    (haP : a ∈ fixedSignedPathHistoryEvent P) :
    positiveBoundaryPreimage γ ∩
      (negativeBoundaryPreimage S ∩
        (fixedSignedPathHistoryEvent P ∩ polarExteriorFibre D a)) =
      polarExteriorFibre D a := by
  apply Set.Subset.antisymm
  · exact fun _ h => h.2.2.2
  · intro b hb
    have hγ' := polarExteriorFibre_subset_of_isPolarExteriorEvent
      (isPolarExteriorEvent_positiveBoundaryPreimage hL D γ hγ) haγ hb
    have hS' := polarExteriorFibre_subset_of_isPolarExteriorEvent
      (isPolarExteriorEvent_negativeBoundaryPreimage hL D S hS.exteriorSupport) haS hb
    have hP' := polarExteriorFibre_subset_of_isPolarExteriorEvent
      (isPolarExteriorEvent_fixedSignedPathHistoryEvent D P hP) haP hb
    exact ⟨hγ', hS', hP', hb⟩

/-- The lattice vertices whose use by a later path guarantees avoidance of all
canonically prescribed exterior edges. -/
def interiorEndpointAvoidanceRegion (D : PolarDomain L) : Set Lattice :=
  {z | D.Inside z}

omit [NeZero L] in
/-- An interior vertex is a concrete certificate of a nonempty avoidance
region. -/
theorem nonempty_interiorEndpointAvoidanceRegion {D : PolarDomain L} {z : Lattice}
    (hz : D.Inside z) : (interiorEndpointAvoidanceRegion D).Nonempty :=
  ⟨z, hz⟩

/-- A later path in the interior avoidance region avoids all exterior edge
endpoints. -/
theorem avoids_exteriorObservationSquares_of_mem_avoidanceRegion
    {D : PolarDomain L} {δ : List Lattice}
    (hδ : ∀ z ∈ δ, z ∈ interiorEndpointAvoidanceRegion D) :
    AvoidsPrescribedEdgeEndpoints (exteriorObservationSquares D) δ :=
  avoidsPrescribedEdgeEndpoints_exteriorObservationSquares_of_inside hδ

/-- Every square indexing a previous path with exterior observation support
belongs to the canonical exterior prescription. -/
theorem circuitSquares_subset_exteriorObservationSquares {D : PolarDomain L}
    {γ : List Lattice} (hγ : ExteriorObservationCircuitSupport D γ) :
    ∀ q ∈ circuitSquares γ, q ∈ exteriorObservationSquares D := by
  rintro q ⟨u, v, hpair, hq⟩
  exact hγ.2 u v q hpair hq

/-- A nontrivial previous signed path and any later path strictly inside the
unexplored polar interior are vertex-disjoint. -/
theorem disjoint_previousPath_nextPath_of_inside (hL : Even L)
    {D : PolarDomain L} {γ δ : List Lattice} {a : ZeroWindingState L} {s : ℤ}
    (hγ : SignedAgreementPath (twoGaugeHeight a.1) s γ)
    (hsupp : ExteriorObservationCircuitSupport D γ)
    (hlen : 1 < γ.length) (hδ : ∀ z ∈ δ, D.Inside z) : γ.Disjoint δ := by
  apply disjoint_of_avoids_circuitSquares_of_one_lt_length hL
    (hγ.2.imp fun _ _ h => h.1) (hγ.1.imp fun _ h => h.1) hlen
  intro q hq
  exact avoidsPrescribedEdgeEndpoints_exteriorObservationSquares_of_inside hδ q
    (circuitSquares_subset_exteriorObservationSquares hsupp q hq)

/-- Actual crossing form of previous/next path disjointness at positive
width. -/
theorem disjoint_pathCrossing_nextPath_of_inside (hL : Even L)
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} (hn : 0 < n) {d : Fin 4}
    {sign : ℤ} {i : ℕ} {D : PolarDomain L} {γ δ : List Lattice}
    (hp : HasPathCrossingAtStartIndex h x n d sign i γ)
    (hsupp : ExteriorObservationCircuitSupport D γ)
    (hδ : ∀ z ∈ δ, D.Inside z) : γ.Disjoint δ := by
  apply disjoint_of_avoids_circuitSquares_of_hasPathCrossingAtStartIndex hL hn hp
  intro q hq
  exact avoidsPrescribedEdgeEndpoints_exteriorObservationSquares_of_inside hδ q
    (circuitSquares_subset_exteriorObservationSquares hsupp q hq)

/-- In a realised exterior-supported history, each previous path of length at
least two is vertex-disjoint from the still-random interior next path. -/
theorem disjoint_of_mem_fixedSignedPathHistory_of_inside (hL : Even L)
    {D : PolarDomain L} {P : List (Bool × List Lattice)} {a : ZeroWindingState L}
    (ha : a ∈ fixedSignedPathHistoryEvent P)
    (hP : ExteriorSignedPathHistorySupport D P)
    (hlen : ∀ p : Bool × List Lattice, p ∈ P → 1 < p.2.length)
    {δ : List Lattice} (hδ : ∀ z ∈ δ, D.Inside z)
    {p : Bool × List Lattice} (hp : p ∈ P) : p.2.Disjoint δ := by
  exact disjoint_previousPath_nextPath_of_inside hL (ha p hp).1 (hP p hp)
    (hlen p hp) hδ

end

end SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry
