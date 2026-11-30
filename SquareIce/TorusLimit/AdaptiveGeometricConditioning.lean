import SquareIce.TorusLimit.PartialCircuitProtectiveDisjointness
import SquareIce.TorusLimit.E8PlanarHeightFibre

set_option warningAsError true

/-!
# Exterior geometry for adaptive DKKLM conditioning

This module proves the deterministic exterior observations used by the
partial-circuit protective estimate.  Crossing boundary scars are genuine
exterior signed observations.  If the reference state satisfies an exterior
positive contour and exterior negative scars, its full exterior fibre is
*exactly* the corresponding conditioning event.  The geometric bad-path
inclusion `hNC` and positivity of the square-ice conditioning fibre then
follow, rather than being assumed separately.

The remaining inputs to the final consumer are the actual homogeneous circuit
bound, support of unread annulus edges, and inclusion of the geometrically
separated bad event in the revealed exterior fibre.  No highest-path selector
or positive probabilistic constant is constructed here.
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

/-- The E8 gauge height of an included both-zero state is its two-gauge
height.  This is the local bridge needed when an exterior height is used to
compare the literal torus spins. -/
theorem gaugeHeight_includeZeroWinding_eq_twoGaugeHeight (a : ZeroWindingState L) :
    gaugeHeight (includeZeroWinding a).1 = twoGaugeHeight a.1 := by
  funext x
  change normalizedHeight (periodicLift a.1.1.1) x + twoGaugeOffset a.1.2 =
    (zeroWindingHeight a.1.1).1.1 x + twoGaugeOffset a.1.2
  rw [ProtectiveDisjointness.zeroWindingHeight_eq_normalizedHeight_periodicLift]

/-- Equality of two-gauge heights at one lifted face determines the actual
Boolean torus spin at that face. -/
theorem torusSpin_eq_of_twoGaugeHeight_eq (hL : Even L) {a b : ZeroWindingState L}
    {x : Lattice} (h : twoGaugeHeight a.1 x = twoGaugeHeight b.1 x) :
    torusSpin (includeZeroWinding a).1 (vertexMod L x) =
      torusSpin (includeZeroWinding b).1 (vertexMod L x) := by
  have ha := torusSpin_vertexMod hL (includeZeroWinding a).1 x
  have hb := torusSpin_vertexMod hL (includeZeroWinding b).1 x
  rw [gaugeHeight_includeZeroWinding_eq_twoGaugeHeight] at ha hb
  have hf : faceSpin (twoGaugeHeight a.1) x = faceSpin (twoGaugeHeight b.1) x := by
    by_cases hx : EvenFace x
    · simp only [faceSpin, if_pos hx, evenSpin, h]
    · simp only [faceSpin, if_neg hx, oddSpin, h]
  rw [hf] at ha
  have hinj : Function.Injective (fun c : Bool => if c then (1 : ℤ) else -1) := by
    intro c d hcd
    cases c <;> cases d <;> simp at hcd ⊢
  apply hinj
  exact ha.trans hb.symm

omit [NeZero L] in
/-- A square which is not interior has both even endpoints outside the polar
interior.  This is the exterior-height part of signed boundary support. -/
theorem not_inside_evenDiagonal_of_not_insideSquare {D : PolarDomain L} {q : Vertex L}
    (hq : ¬ D.InsideSquare q) :
    ¬ D.Inside (evenDiagonal (vertexRep L q)).1 ∧
      ¬ D.Inside (evenDiagonal (vertexRep L q)).2 := by
  have hodd := oddFace_oddDiagonal (vertexRep L q)
  have hadj := oddDiagonal_adjacent_evenDiagonal (vertexRep L q)
  rw [PolarDomain.InsideSquare, not_and_or] at hq
  rcases hq with h | h
  · exact ⟨outside_of_adjacent_odd hadj.1.1 hodd.1 h,
      outside_of_adjacent_odd hadj.1.2 hodd.1 h⟩
  · exact ⟨outside_of_adjacent_odd hadj.2.1 hodd.2 h,
      outside_of_adjacent_odd hadj.2.2 hodd.2 h⟩

/-- Negative boundary squares whose signed values and open status can be read
from the full exterior observation. -/
def ExteriorNegativeBoundarySupport (D : PolarDomain L) (S : Set (Vertex L)) : Prop :=
  ∀ q ∈ S,
    ¬ D.Inside (evenDiagonal (vertexRep L q)).1 ∧
      ¬ D.Inside (evenDiagonal (vertexRep L q)).2 ∧ ¬ D.InsideSquare q

/-- Negative boundary scars with exterior support form an actual polar
exterior event on the literal both-zero state space. -/
theorem isPolarExteriorEvent_negativeBoundaryPreimage (hL : Even L)
    (D : PolarDomain L) (S : Set (Vertex L))
    (hS : ExteriorNegativeBoundarySupport D S) :
    IsPolarExteriorEvent D (negativeBoundaryPreimage S) := by
  intro a b hh he
  rw [mem_negativeBoundaryPreimage, mem_negativeBoundaryPreimage]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  obtain ⟨h₁, h₂, hsquare⟩ := hS q hq
  have hspin₁ : torusSpin (includeZeroWinding a).1 (spinEvenEndpoints L q).1 =
      torusSpin (includeZeroWinding b).1 (spinEvenEndpoints L q).1 :=
    torusSpin_eq_of_twoGaugeHeight_eq hL (hh _ h₁)
  have hspin₂ : torusSpin (includeZeroWinding a).1 (spinEvenEndpoints L q).2 =
      torusSpin (includeZeroWinding b).1 (spinEvenEndpoints L q).2 :=
    torusSpin_eq_of_twoGaugeHeight_eq hL (hh _ h₂)
  rw [he q hsquare, hspin₁, hspin₂]

/-- Any exterior event containing the reference state contains its entire
full exterior fibre. -/
theorem polarExteriorFibre_subset_of_isPolarExteriorEvent {D : PolarDomain L}
    {V : Set (ZeroWindingState L)} (hV : IsPolarExteriorEvent D V)
    {a : ZeroWindingState L} (ha : a ∈ V) : polarExteriorFibre D a ⊆ V := by
  intro b hb
  exact (hV (fun x hx => (hb.1 x hx).symm) (fun q hq => (hb.2 q hq).symm)).mp ha

/-- A finite collection of exterior events is inherited by the full exterior
fibre of any reference state in their intersection. -/
theorem polarExteriorFibre_subset_inter_of_isPolarExteriorEvent {D : PolarDomain L}
    {U V : Set (ZeroWindingState L)}
    (hU : IsPolarExteriorEvent D U) (hV : IsPolarExteriorEvent D V)
    {a : ZeroWindingState L} (haU : a ∈ U) (haV : a ∈ V) :
    polarExteriorFibre D a ⊆ U ∩ V := by
  intro b hb
  exact ⟨polarExteriorFibre_subset_of_isPolarExteriorEvent hU haU hb,
    polarExteriorFibre_subset_of_isPolarExteriorEvent hV haV hb⟩

/-- Under the stated exterior supports and reference memberships, the DKKLM
conditioning event is exactly the full exterior fibre, including off-support
states.  No measure-zero or support-only identification is used. -/
theorem positiveBoundary_negativeBoundary_conditioning_eq_fibre (hL : Even L)
    {D : PolarDomain L} {γ : List Lattice} {S : Set (Vertex L)}
    (hγ : ExteriorObservationCircuitSupport D γ)
    (hS : ExteriorNegativeBoundarySupport D S) {a : ZeroWindingState L}
    (haγ : a ∈ positiveBoundaryPreimage γ) (haS : a ∈ negativeBoundaryPreimage S) :
    positiveBoundaryPreimage γ ∩
      (negativeBoundaryPreimage S ∩ polarExteriorFibre D a) = polarExteriorFibre D a := by
  have hsub := polarExteriorFibre_subset_inter_of_isPolarExteriorEvent
    (isPolarExteriorEvent_positiveBoundaryPreimage hL D γ hγ)
    (isPolarExteriorEvent_negativeBoundaryPreimage hL D S hS) haγ haS
  apply Set.Subset.antisymm
  · exact fun _ h => h.2.2
  · intro b hb
    exact ⟨(hsub hb).1, (hsub hb).2, hb⟩

/-- Every auxiliary square whose status is fixed by a full exterior
observation.  Using this set as `J` makes the partial circuit event readable
from the same exterior; no unexplained set of prescribed edges is needed. -/
def exteriorObservationSquares (D : PolarDomain L) : Set (Vertex L) :=
  {q | ¬ D.InsideSquare q}

/-- A square with both odd faces outside is fully exterior: it is neither an
interior square nor a crossing square. -/
def FullyExteriorSquare (D : PolarDomain L) (q : Vertex L) : Prop :=
  ¬ D.InsideSquare q ∧ ¬ D.CrossingSquare q

/-- Geometric prescription rule for unread annulus edges: every fully
exterior square which can index an edge with endpoints in the outer box is
already prescribed. -/
def PrescribedFullyExteriorAnnulusEdges (D : PolarDomain L) (seed : Lattice) (R : ℕ)
    (J : Set (Vertex L)) : Prop :=
  ∀ (q : Vertex L) (u v : Lattice), u ∈ centeredFaceBox seed R →
    v ∈ centeredFaceBox seed R → ObservationEdge q u v → FullyExteriorSquare D q → q ∈ J

/-- The prescription rule above is exactly sufficient for the support premise
of the partial-circuit comparison. -/
theorem inside_or_crossing_of_prescribedFullyExteriorAnnulusEdges
    {D : PolarDomain L} {seed : Lattice} {R : ℕ} {J : Set (Vertex L)}
    (hJ : PrescribedFullyExteriorAnnulusEdges D seed R J) :
    ∀ (q : Vertex L) (u v : Lattice), u ∈ centeredFaceBox seed R →
      v ∈ centeredFaceBox seed R → ObservationEdge q u v → q ∉ J →
        D.InsideSquare q ∨ D.CrossingSquare q := by
  intro q u v hu hv hq hj
  by_contra h
  rw [not_or] at h
  exact hj (hJ q u v hu hv hq h)

/-- The canonical exterior prescription satisfies the unread-annulus premise
for every centre and radius. -/
theorem prescribedFullyExteriorAnnulusEdges_exteriorObservationSquares
    (D : PolarDomain L) (seed : Lattice) (R : ℕ) :
    PrescribedFullyExteriorAnnulusEdges D seed R (exteriorObservationSquares D) := by
  intro q _ _ _ _ _ hq
  exact hq.1

/-- The canonical exterior prescription discharges the partial-circuit
support premise in every annulus. -/
theorem inside_or_crossing_of_not_mem_exteriorObservationSquares
    {D : PolarDomain L} {seed : Lattice} {R : ℕ} :
    ∀ (q : Vertex L) (u v : Lattice), u ∈ centeredFaceBox seed R →
      v ∈ centeredFaceBox seed R → ObservationEdge q u v →
        q ∉ exteriorObservationSquares D → D.InsideSquare q ∨ D.CrossingSquare q :=
  inside_or_crossing_of_prescribedFullyExteriorAnnulusEdges
    (prescribedFullyExteriorAnnulusEdges_exteriorObservationSquares D seed R)

/-- A path strictly inside the polar domain avoids both endpoints of every
square prescribed by the full exterior observation. -/
theorem avoidsPrescribedEdgeEndpoints_exteriorObservationSquares_of_inside
    {D : PolarDomain L} {δ : List Lattice} (hδ : ∀ z ∈ δ, D.Inside z) :
    AvoidsPrescribedEdgeEndpoints (exteriorObservationSquares D) δ := by
  intro q hq z hz
  have he := not_inside_evenDiagonal_of_not_insideSquare hq
  constructor
  · intro heq
    apply he.1
    change vertexMod L z = vertexMod L (evenDiagonal (vertexRep L q)).1 at heq
    change vertexMod L (evenDiagonal (vertexRep L q)).1 ∈ D.interior
    rw [← heq]
    exact hδ z hz
  · intro heq
    apply he.2
    change vertexMod L z = vertexMod L (evenDiagonal (vertexRep L q)).2 at heq
    change vertexMod L (evenDiagonal (vertexRep L q)).2 ∈ D.interior
    rw [← heq]
    exact hδ z hz

/-- The negative scars used by DKKLM lie on crossing squares of the parent
polar domain. -/
def CrossingBoundaryScars (D : PolarDomain L) (S : Set (Vertex L)) : Prop :=
  ∀ q ∈ S, D.CrossingSquare q

omit [NeZero L] in
/-- Crossing scars satisfy the support premise of the signed FKG comparison. -/
theorem CrossingBoundaryScars.inside_or_crossing {D : PolarDomain L} {S : Set (Vertex L)}
    (hS : CrossingBoundaryScars D S) :
    ∀ q ∈ S, D.InsideSquare q ∨ D.CrossingSquare q := by
  exact fun q hq => Or.inr (hS q hq)

omit [NeZero L] in
/-- Crossing scars have full exterior signed support. -/
theorem CrossingBoundaryScars.exteriorSupport {D : PolarDomain L} {S : Set (Vertex L)}
    (hS : CrossingBoundaryScars D S) : ExteriorNegativeBoundarySupport D S := by
  intro q hq
  have hc := hS q hq
  have hn : ¬ D.InsideSquare q := fun hi => (hc.mp hi.1) hi.2
  have he := not_inside_evenDiagonal_of_not_insideSquare hn
  exact ⟨he.1, he.2, hn⟩

/-- If every fully exterior candidate edge is prescribed, and the scars are
crossing scars, both local support hypotheses of the partial-circuit estimate
are proved. -/
theorem crossingScars_and_unread_support {D : PolarDomain L} {seed : Lattice} {R : ℕ}
    {S J : Set (Vertex L)} (hS : CrossingBoundaryScars D S)
    (hJ : PrescribedFullyExteriorAnnulusEdges D seed R J) :
    (∀ q ∈ S, D.InsideSquare q ∨ D.CrossingSquare q) ∧
      (∀ (q : Vertex L) (u v : Lattice), u ∈ centeredFaceBox seed R →
        v ∈ centeredFaceBox seed R → ObservationEdge q u v → q ∉ J →
          D.InsideSquare q ∨ D.CrossingSquare q) :=
  ⟨hS.inside_or_crossing, inside_or_crossing_of_prescribedFullyExteriorAnnulusEdges hJ⟩

/-- The bad-path inclusion `hNC` reduces to its literal inclusion in the full
exterior fibre when the contour and scars are exterior observations. -/
theorem badPath_subset_conditioning_of_subset_fibre (hL : Even L)
    {D : PolarDomain L} {γ : List Lattice} {S : Set (Vertex L)}
    (hγ : ExteriorObservationCircuitSupport D γ) (hS : CrossingBoundaryScars D S)
    {a : ZeroWindingState L} (haγ : a ∈ positiveBoundaryPreimage γ)
    (haS : a ∈ negativeBoundaryPreimage S) {N : Set (ZeroWindingState L)}
    (hN : N ⊆ polarExteriorFibre D a) :
    N ⊆ positiveBoundaryPreimage γ ∩
      (negativeBoundaryPreimage S ∩ polarExteriorFibre D a) := by
  rw [positiveBoundary_negativeBoundary_conditioning_eq_fibre hL hγ hS.exteriorSupport haγ haS]
  exact hN

/-- At square ice, exterior contour/scar support makes the conditioning fibre
positive as soon as the canonical reference state satisfies those two
reveals. -/
theorem conditioning_pos_of_squareIce_reference (hL : Even L)
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L}
    {γ : List Lattice} {S : Set (Vertex L)}
    (hγ : ExteriorObservationCircuitSupport D γ) (hS : CrossingBoundaryScars D S)
    (a : ZeroWindingEnvironment L × Bool)
    (haγ : squareIceAuxiliaryState a ∈ positiveBoundaryPreimage γ)
    (haS : squareIceAuxiliaryState a ∈ negativeBoundaryPreimage S) :
    0 < (zeroWindingPMF L 1 le_rfl).toOuterMeasure
      (positiveBoundaryPreimage γ ∩
        (negativeBoundaryPreimage S ∩ polarExteriorFibre D (squareIceAuxiliaryState a))) := by
  have hL' : Even L := hL
  rw [positiveBoundary_negativeBoundary_conditioning_eq_fibre hL' hγ hS.exteriorSupport haγ haS]
  exact zeroWindingPMF_one_exteriorFibre_pos D a

/-- Protective decrement consumer with the exterior geometric obligations
proved.  The only local geometric input left is the actual highest-path
inclusion in the full exterior fibre, plus the genuine (331) bound and the
unread-edge prescription rule. -/
theorem zeroWindingPMF_one_uniformlySeparated_le_of_supported_conditioning
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L} {γ : List Lattice}
    (hL : Even L) (hD : InteriorInFundamentalSquare D) (G : CircuitBoundaryGeometry D γ)
    (seed : Lattice) (r R : ℕ) (S J : Set (Vertex L))
    (hγ : ExteriorObservationCircuitSupport D γ) (hS : CrossingBoundaryScars D S)
    (hJ : PrescribedFullyExteriorAnnulusEdges D seed R J)
    (a : ZeroWindingEnvironment L × Bool)
    (haγ : squareIceAuxiliaryState a ∈ positiveBoundaryPreimage γ)
    (haS : squareIceAuxiliaryState a ∈ negativeBoundaryPreimage S) (δ : ℝ)
    (hN : uniformlyWindingSeparatedPositivePathEvent (L := L) seed r R J ⊆
      polarExteriorFibre D (squareIceAuxiliaryState a))
    (hcircuit : δ ≤ (zeroWindingPMF L 1 le_rfl).toMeasure.real
        (positiveBoundaryPreimage γ ∩ negativeCircuitPreimage D seed r R) /
      (zeroWindingPMF L 1 le_rfl).toMeasure.real (positiveBoundaryPreimage γ)) :
    (zeroWindingPMF L 1 le_rfl).toMeasure.real
        (uniformlyWindingSeparatedPositivePathEvent seed r R J) ≤
      (1 - δ) * (zeroWindingPMF L 1 le_rfl).toMeasure.real
        (positiveBoundaryPreimage γ ∩
          (negativeBoundaryPreimage S ∩ polarExteriorFibre D (squareIceAuxiliaryState a))) := by
  have hsupport := crossingScars_and_unread_support hS hJ
  exact zeroWindingPMF_uniformlySeparated_le_of_homogeneous_circuit_bound
    hL hD G 1 le_rfl seed r R S J hsupport.1 hsupport.2
      (squareIceAuxiliaryState a) δ
      (conditioning_pos_of_squareIce_reference hL hγ hS a haγ haS)
      (badPath_subset_conditioning_of_subset_fibre hL hγ hS haγ haS hN)
      hcircuit

/-- Canonical full-exterior form of the protective consumer.  Here `J` is
exactly the set of auxiliary squares fixed by the exterior, so its support
premise is proved rather than assumed.  A highest-path construction still
has to identify the bad event with the chosen full exterior fibre and prove
the genuine homogeneous circuit bound. -/
theorem zeroWindingPMF_one_uniformlySeparated_le_of_fullExterior_conditioning
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L} {γ : List Lattice}
    (hL : Even L) (hD : InteriorInFundamentalSquare D) (G : CircuitBoundaryGeometry D γ)
    (seed : Lattice) (r R : ℕ) (S : Set (Vertex L))
    (hγ : ExteriorObservationCircuitSupport D γ) (hS : CrossingBoundaryScars D S)
    (a : ZeroWindingEnvironment L × Bool)
    (haγ : squareIceAuxiliaryState a ∈ positiveBoundaryPreimage γ)
    (haS : squareIceAuxiliaryState a ∈ negativeBoundaryPreimage S) (δ : ℝ)
    (hN : uniformlyWindingSeparatedPositivePathEvent (L := L) seed r R
        (exteriorObservationSquares D) ⊆
      polarExteriorFibre D (squareIceAuxiliaryState a))
    (hcircuit : δ ≤ (zeroWindingPMF L 1 le_rfl).toMeasure.real
        (positiveBoundaryPreimage γ ∩ negativeCircuitPreimage D seed r R) /
      (zeroWindingPMF L 1 le_rfl).toMeasure.real (positiveBoundaryPreimage γ)) :
    (zeroWindingPMF L 1 le_rfl).toMeasure.real
        (uniformlyWindingSeparatedPositivePathEvent seed r R
          (exteriorObservationSquares D)) ≤
      (1 - δ) * (zeroWindingPMF L 1 le_rfl).toMeasure.real
        (positiveBoundaryPreimage γ ∩
          (negativeBoundaryPreimage S ∩ polarExteriorFibre D (squareIceAuxiliaryState a))) := by
  exact zeroWindingPMF_one_uniformlySeparated_le_of_supported_conditioning
    hL hD G seed r R S (exteriorObservationSquares D) hγ hS
      (prescribedFullyExteriorAnnulusEdges_exteriorObservationSquares D seed R)
      a haγ haS δ hN hcircuit

end

end SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry
