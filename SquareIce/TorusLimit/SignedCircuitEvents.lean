import SquareIce.TorusLimit.PolarGeometry
import SquareIce.DKKLM.Circuit.PolarMarkov
import SquareIce.TorusLimit.FiniteComponentFlipDLR
import SquareIce.Components.Geometry.ZeroEvenCircuit

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored

open InfiniteVolume DKKLMAuxiliary

/-- Equality of even spins on a fixed list transports its signed circuit
certificate. No height normalization, association, or probability premise
is involved. -/
theorem signedAgreementCircuit_congr_of_evenSpin {h g : Lattice → ℤ} {κ : ℤ}
    {γ : List Lattice}
    (hs : ∀ z ∈ γ, EvenFace z → evenSpin h z = evenSpin g z) :
    SignedAgreementCircuit h κ γ ↔ SignedAgreementCircuit g κ γ := by
  have transfer {h g : Lattice → ℤ}
      (hsg : ∀ z ∈ γ, EvenFace z → evenSpin h z = evenSpin g z)
      (C : SignedAgreementCircuit h κ γ) : SignedAgreementCircuit g κ γ := by
    refine ⟨?_, C.2.1, C.2.2.1, C.2.2.2⟩
    refine ⟨List.forall_iff_forall_mem.mpr ?_, ?_⟩
    · intro z hz
      have hzz := List.forall_iff_forall_mem.mp C.path.1 z hz
      exact ⟨hzz.1, (hsg z hz hzz.1).symm.trans hzz.2⟩
    · apply C.path.2.imp_of_mem_imp
      intro u v hu hv huv
      exact ⟨huv.1, huv.2.1,
        (hsg u hu huv.2.1).symm.trans <| huv.2.2.trans <|
          hsg v hv (evenFace_of_diagonal huv.1 huv.2.1)⟩
  exact ⟨transfer hs, transfer fun z hz he => (hs z hz he).symm⟩

/-- The event that a prescribed closed list is a signed agreement circuit of
the actual two-gauge height on a both-zero-winding auxiliary state. -/
def fixedSignedAgreementCircuitEvent {L : ℕ} [NeZero L]
    (κ : ℤ) (γ : List Lattice) : Set (ZeroWindingState L) :=
  {a | SignedAgreementCircuit (twoGaugeHeight a.1) κ γ}

/-- A fixed signed-circuit event supported in the polar interior is an actual
`IsPolarInteriorEvent`. Open edges are irrelevant because this particular
circuit certificate is read only from even spins. -/
theorem isPolarInteriorEvent_fixedSignedAgreementCircuit {L : ℕ} [NeZero L]
    (D : PolarDomain L) (κ : ℤ) (γ : List Lattice)
    (hγ : ∀ z ∈ γ, D.Inside z) :
    IsPolarInteriorEvent D (fixedSignedAgreementCircuitEvent κ γ) := by
  intro a b hs _he
  exact signedAgreementCircuit_congr_of_evenSpin
    (fun z hz he => hs z (hγ z hz) he)

/-- If every circuit vertex is outside the polar interior, its fixed circuit
event is an actual `IsPolarExteriorEvent`. -/
theorem isPolarExteriorEvent_fixedSignedAgreementCircuit {L : ℕ} [NeZero L]
    (D : PolarDomain L) (κ : ℤ) (γ : List Lattice)
    (hγ : ∀ z ∈ γ, ¬ D.Inside z) :
    IsPolarExteriorEvent D (fixedSignedAgreementCircuitEvent κ γ) := by
  intro a b hh _he
  apply signedAgreementCircuit_congr_of_evenSpin
  intro z hz _hev
  unfold evenSpin
  rw [hh z (hγ z hz)]

/-- One fixed auxiliary open edge outside the interior squares is exterior
measurable, with no support or positivity assumption. -/
theorem isPolarExteriorEvent_fixedOpenEdge {L : ℕ} [NeZero L]
    (D : PolarDomain L) (z : Vertex L) (hz : ¬ D.InsideSquare z) :
    IsPolarExteriorEvent D {a | z ∈ a.2} := by
  intro _a _b _hh he
  exact he z hz

end SquareIce.TorusLimit.DKKLMPolarExplored
