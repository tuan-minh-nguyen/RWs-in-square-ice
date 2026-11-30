import SquareIce.TorusLimit.AdaptiveHighestPathGeometryClient
import SquareIce.TorusLimit.AdaptivePolarFibre

set_option warningAsError true

/-!
# Support boundary in square-ice polar-fibre event identities

A full polar exterior fibre fixes exterior heights and exterior auxiliary
edges, not auxiliary edges on interior squares. At square ice the canonical
square-ice lift consists only of supported states. Consequently a raw identity
between a full fibre and its intersection with such a lift is not valid.

The flip construction below gives an explicit off-support member of the
period-32 finite protective fibre. The final general theorem combines this
support distinction with the exact contour/scars/history fibre identity: after
that conditioning identity is established, its left side cannot also be
rewritten as `F ∩ lift g A`. The support-aware cardinal/probability transport
in `AdaptivePolarFibre` must therefore be used rather than an unsupported raw
set substitution.
-/

open scoped ENNReal
open SquareIce Environment.Torus MeasureTheory Set

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportBoundary

open InfiniteVolume ProjectedSignedLaw
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Change exactly one auxiliary edge membership without changing the height
or the Boolean gauge. -/
def flipAuxiliaryEdge (a : ZeroWindingState L) (q : Vertex L) : ZeroWindingState L :=
  (a.1, if q ∈ a.2 then a.2.erase q else insert q a.2)

/-- The flipped square changes membership, with no computation of the original
auxiliary set required. -/
theorem mem_flipAuxiliaryEdge_self (a : ZeroWindingState L) (q : Vertex L) :
    q ∈ (flipAuxiliaryEdge a q).2 ↔ q ∉ a.2 := by
  classical
  by_cases hq : q ∈ a.2 <;> simp [flipAuxiliaryEdge, hq]

/-- Membership at every other square is unchanged. -/
theorem mem_flipAuxiliaryEdge_of_ne (a : ZeroWindingState L) {q q' : Vertex L}
    (hne : q' ≠ q) : q' ∈ (flipAuxiliaryEdge a q).2 ↔ q' ∈ a.2 := by
  classical
  by_cases hq : q ∈ a.2 <;> simp [flipAuxiliaryEdge, hq, hne]

/-- The auxiliary flip is not the identity. -/
theorem flipAuxiliaryEdge_ne (a : ZeroWindingState L) (q : Vertex L) :
    flipAuxiliaryEdge a q ≠ a := by
  intro h
  have hm := mem_flipAuxiliaryEdge_self a q
  rw [h] at hm
  by_cases hq : q ∈ a.2
  · exact (hm.mp hq) hq
  · exact hq (hm.mpr hq)

/-- Flipping an interior-square auxiliary edge preserves membership in every
full exterior fibre containing the original state. -/
theorem flipAuxiliaryEdge_mem_polarExteriorFibre {D : PolarDomain L}
    {a : ZeroWindingState L} {q : Vertex L} (hq : D.InsideSquare q)
    (ha : a ∈ polarExteriorFibre D a) :
    flipAuxiliaryEdge a q ∈ polarExteriorFibre D a := by
  refine ⟨fun x hx => ha.1 x hx, ?_⟩
  intro q' hq'
  by_cases hne : q' = q
  · subst q'
    exact (hq' hq).elim
  · exact (mem_flipAuxiliaryEdge_of_ne a hne).trans (ha.2 q' hq')

/-- On the actual square-ice support, flipping an auxiliary edge always leaves
the support: the even agreements are determined by the unchanged height. -/
theorem flipAuxiliaryEdge_not_mem_support [Nonempty (ZeroWindingEnvironment L)]
    {a : ZeroWindingState L} (ha : a ∈ (zeroWindingPMF L 1 le_rfl).support)
    (q : Vertex L) :
    flipAuxiliaryEdge a q ∉ (zeroWindingPMF L 1 le_rfl).support := by
  intro hb
  have ha' := aux_eq_evenAgreements_of_mem_support ha
  have hb' := aux_eq_evenAgreements_of_mem_support hb
  apply flipAuxiliaryEdge_ne a q
  change (flipAuxiliaryEdge a q).2 = evenAgreements a.1.1.1 at hb'
  exact Prod.ext rfl (hb'.trans ha'.symm)

/-- Every member of a canonical fixed-gauge lift is supported at square ice. -/
theorem mem_support_of_mem_lift [Nonempty (ZeroWindingEnvironment L)]
    {g : Bool} {A : Set (ZeroWindingEnvironment L)} {b : ZeroWindingState L}
    (hb : b ∈ lift (L := L) g A) :
    b ∈ (zeroWindingPMF L 1 le_rfl).support := by
  obtain ⟨ω, hω, rfl⟩ := hb
  rw [PMF.mem_support_iff, zeroWindingPMF_one_apply,
    if_pos (show (squareIceAuxiliaryState (ω, g)).2 =
      evenAgreements (squareIceAuxiliaryState (ω, g)).1.1.1 from rfl)]
  exact ENNReal.inv_ne_zero.mpr
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))

/-- The basic contour/scar conditioning identity already rules out a raw
canonical-lift representation whenever the full fibre has an off-support
member. -/
theorem positive_negative_conditioning_ne_fibre_inter_lift
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L)
    {D : PolarDomain L} {γ : List Lattice} {S : Set (Vertex L)}
    (hγ : ExteriorObservationCircuitSupport D γ)
    (hS : CrossingBoundaryScars D S) {a : ZeroWindingState L}
    (haγ : a ∈ positiveBoundaryPreimage γ)
    (haS : a ∈ negativeBoundaryPreimage S)
    {b : ZeroWindingState L} (hb : b ∈ polarExteriorFibre D a)
    (hbnot : b ∉ (zeroWindingPMF L 1 le_rfl).support) (g : Bool)
    (A : Set (ZeroWindingEnvironment L)) :
    positiveBoundaryPreimage γ ∩
      (negativeBoundaryPreimage S ∩ polarExteriorFibre D a) ≠
      polarExteriorFibre D a ∩ lift g A := by
  rw [positiveBoundary_negativeBoundary_conditioning_eq_fibre
    hL hγ hS.exteriorSupport haγ haS]
  intro heq
  have hb' : b ∈ polarExteriorFibre D a ∩ lift g A := by
    rw [← heq]
    exact hb
  exact hbnot (mem_support_of_mem_lift hb'.2)

/-- The exact full-fibre conditioning identity cannot subsequently be turned
into a raw `F ∩ lift g A` identity in the presence of an off-support fibre
member. -/
theorem contour_scars_history_conditioning_ne_fibre_inter_lift
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L)
    {D : PolarDomain L} {γ : List Lattice} {S : Set (Vertex L)}
    {P : List (Bool × List Lattice)}
    (hγ : ExteriorObservationCircuitSupport D γ) (hS : CrossingBoundaryScars D S)
    (hP : ExteriorSignedPathHistorySupport D P) {a : ZeroWindingState L}
    (haγ : a ∈ positiveBoundaryPreimage γ)
    (haS : a ∈ negativeBoundaryPreimage S)
    (haP : a ∈ fixedSignedPathHistoryEvent P)
    {b : ZeroWindingState L} (hb : b ∈ polarExteriorFibre D a)
    (hbnot : b ∉ (zeroWindingPMF L 1 le_rfl).support) (g : Bool)
    (A : Set (ZeroWindingEnvironment L)) :
    positiveBoundaryPreimage γ ∩
      (negativeBoundaryPreimage S ∩
        (fixedSignedPathHistoryEvent P ∩ polarExteriorFibre D a)) ≠
      polarExteriorFibre D a ∩ lift g A := by
  rw [contour_scars_history_conditioning_eq_fibre hL hγ hS hP haγ haS haP]
  intro heq
  have hb' : b ∈ polarExteriorFibre D a ∩ lift g A := by
    rw [← heq]
    exact hb
  exact hbnot (mem_support_of_mem_lift hb'.2)

/-- An explicit square whose first even endpoint is the inner-circuit vertex
`(24,16)`, hence which is interior to the finite explored contour. -/
def finiteInteriorSquare : Vertex 32 := vertexMod 32 (24, 16)

/-- The explicit square is an actual interior square of `outerDomain`. -/
theorem finiteInteriorSquare_inside : outerDomain.InsideSquare finiteInteriorSquare := by
  apply GeometricPartialCircuit.insideSquare_of_inside_evenEndpoint
  apply Or.inl
  have he : (spinEvenEndpoints 32 finiteInteriorSquare).1 = vertexMod 32 (24, 16) := by
    have hrep : vertexRep 32 finiteInteriorSquare = (24, 16) := by
      change vertexRep 32 (vertexMod 32 (24, 16)) = (24, 16)
      exact vertexRep_vertexMod_of_coords 32 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    unfold spinEvenEndpoints
    rw [hrep]
    norm_num [evenDiagonal, EvenFace]
  rw [he]
  exact innerCircuit_inside_outerDomain (24, 16) (by norm_num [innerCircuit])

/-- The flipped finite state remains in the same full exterior fibre. -/
theorem finiteFlip_mem_polarExteriorFibre :
    flipAuxiliaryEdge finiteState finiteInteriorSquare ∈
      polarExteriorFibre outerDomain finiteState :=
  flipAuxiliaryEdge_mem_polarExteriorFibre finiteInteriorSquare_inside
    finiteState_mem_polarFibre

/-- The flipped finite state is off the actual square-ice support. -/
theorem finiteFlip_not_mem_support :
    flipAuxiliaryEdge finiteState finiteInteriorSquare ∉
      (zeroWindingPMF 32 1 le_rfl).support := by
  exact flipAuxiliaryEdge_not_mem_support finiteState_mem_support finiteInteriorSquare

/-- In the concrete finite protective geometry, no environment event can make
the raw full exterior fibre equal to its intersection with a canonical lift. -/
theorem finite_fibre_ne_fibre_inter_lift (A : Set (ZeroWindingEnvironment 32)) :
    polarExteriorFibre outerDomain finiteState ≠
      polarExteriorFibre outerDomain finiteState ∩ lift false A := by
  intro heq
  have hb := finiteFlip_mem_polarExteriorFibre
  rw [heq] at hb
  exact finiteFlip_not_mem_support (mem_support_of_mem_lift hb.2)

end

end SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportBoundary
