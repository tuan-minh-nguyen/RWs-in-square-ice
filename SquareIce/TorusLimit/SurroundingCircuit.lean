import SquareIce.TorusLimit.HomogeneousCircuitMarkov
import SquareIce.TorusLimit.ScarFreeHomogeneousPolar
import SquareIce.TorusLimit.FiniteComponentFlipDLR

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SurroundingCircuitBridge

open InfiniteVolume DKKLMPolarExplored
open SquareIce.PartialCircuitBlocking

/-- A negative agreement circuit supported in the annulus and in the polar
interior, together with the source-required condition that its Jordan bounded
side contains the annulus centre.  The polygon is height- and gauge-independent. -/
def surroundingNegativeAnnularCircuitEvent {L : ℕ} [NeZero L]
    (D : PolarDomain L) (seed : Lattice) (r R : ℕ) : Set (ZeroWindingState L) :=
  {a | ∃ γ : List Lattice, ∃ hγ : 5 ≤ γ.length,
    SignedAgreementCircuit (twoGaugeHeight a.1) (-1) γ ∧
    CircuitInAnnulus seed r R γ ∧ (∀ z ∈ γ, D.Inside z) ∧
    Pick.toReal seed ∈ boundedComplementInterior (signedCircuitPolygon γ hγ)}

/-- Centre-surrounding is a geometric condition on the witness list, so the
refined event remains exactly polar-interior measurable. -/
theorem isPolarInteriorEvent_surroundingNegativeAnnularCircuitEvent
    {L : ℕ} [NeZero L] (D : PolarDomain L) (seed : Lattice) (r R : ℕ) :
    IsPolarInteriorEvent D (surroundingNegativeAnnularCircuitEvent D seed r R) := by
  intro a b hs _he
  constructor
  · rintro ⟨γ, hγ, C, hann, hinside, hroot⟩
    refine ⟨γ, hγ, ?_, hann, hinside, hroot⟩
    exact (signedAgreementCircuit_congr_of_evenSpin
      (fun z hz he => hs z (hinside z hz) he)).mp C
  · rintro ⟨γ, hγ, C, hann, hinside, hroot⟩
    refine ⟨γ, hγ, ?_, hann, hinside, hroot⟩
    exact (signedAgreementCircuit_congr_of_evenSpin
      (fun z hz he => hs z (hinside z hz) he)).mpr C

/-- A centre-surrounding witness supplies the actual graph-separation
certificate used by the wired arm and cut-circuit geometry. -/
theorem circuitSeparates_of_mem_surroundingNegativeAnnularCircuitEvent
    {L : ℕ} [NeZero L] {D : PolarDomain L} {a : ZeroWindingState L}
    {seed : Lattice} {r R : ℕ}
    (ha : a ∈ surroundingNegativeAnnularCircuitEvent D seed r R) :
    ∃ γ : List Lattice, ∃ _C : SignedAgreementCircuit (twoGaugeHeight a.1) (-1) γ,
      CircuitSeparates (twoGaugeHeight a.1) seed γ R := by
  rcases ha with ⟨γ, _hγ, _C, hann, _hinside, hroot⟩
  refine ⟨γ, _C, circuitSeparates_of_mem_boundedComplementInterior _C hann ?_⟩
  exact hroot

end SquareIce.TorusLimit.DKKLMAuxiliary.SurroundingCircuitBridge
