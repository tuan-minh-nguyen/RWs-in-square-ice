import SquareIce.TorusLimit.PolarGeometry
import SquareIce.TorusLimit.DKKLMPolarMarkov
import SquareIce.TorusLimit.RadiusTailStrictCalibration
import SquareIce.TorusLimit.FiniteComponentFlipDLR
import SquareIce.Components.ZeroEvenCircuit

/-!
# A semantic obstruction in the scar-free partial-circuit branch

DKKLM Lemma 19.4 permits an empty scar family. In that branch the
worst-case circuit event is positive and the negative boundary event is
vacuous. The canonical `polarDomainOfSignedCircuitWindow` constructor,
however, requires a nonempty negative signed arc contained in the same
circuit. We construct a shifted positive circuit, its one-face torus window,
and an actual both-zero-winding representative for which every even spin is
positive. Thus the required nonempty negative subarc cannot exist.

This is an obstruction to applying that one constructor directly in the
scar-free branch, not a counterexample to Lemma 19.4. We also prove literal
fixed-circuit interior/exterior measurability lemmas so that this geometric
obstruction is not confused with an event-measurability gap.
-/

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

/-- The shifted unit circuit used for the scar-free branch. It has a
one-face margin in the period-eight torus window. -/
def scarFreeWindowCircuit : List Lattice := unitSelectedLoop (3, 2)

lemma oddFace_scarFreeWindowSeed : OddFace (3, 2) := by
  norm_num [OddFace, EvenFace, Int.even_iff]

/-- The shifted circuit is a genuine positive signed circuit of the flat
height. -/
theorem signedAgreementCircuit_scarFreeWindowCircuit :
    SignedAgreementCircuit flatOddHeight 1 scarFreeWindowCircuit := by
  rw [scarFreeWindowCircuit, flatOddHeight_eq_zeroEvenHeight (3, 2)]
  exact signedAgreementCircuit_unitSelectedLoop oddFace_scarFreeWindowSeed true

/-- The whole scar-free circuit is available as its positive arc. -/
theorem signedAgreementPath_scarFreeWindowCircuit :
    SignedAgreementPath flatOddHeight 1 scarFreeWindowCircuit :=
  signedAgreementCircuit_scarFreeWindowCircuit.path

/-- Literal one-face-margin hypothesis of the canonical polar-window
constructor, at period eight. -/
theorem scarFreeWindowCircuit_mem_window (L : ℕ) (hL : L = 8) :
    ∀ w ∈ scarFreeWindowCircuit,
      1 ≤ w.1 ∧ w.1 ≤ (L : ℤ) - 2 ∧
        1 ≤ w.2 ∧ w.2 ≤ (L : ℤ) - 2 := by
  subst L
  intro w hw
  norm_num [scarFreeWindowCircuit, unitSelectedLoop] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The normalized torus origin is not in the strict interior of the shifted
circuit. -/
theorem origin_not_mem_scarFreeWindowCircuitInterior :
    Pick.toReal (0 : Lattice) ∉
      boundedComplementInterior
        (agreementCircuitPolygon signedAgreementCircuit_scarFreeWindowCircuit) :=
  origin_not_mem_agreementCircuitInterior_of_window 8
    signedAgreementCircuit_scarFreeWindowCircuit
    (scarFreeWindowCircuit_mem_window 8 rfl)

/-- On the flat scar-free carrier, the negative-arc data required by
`polarDomainOfSignedCircuitWindow` is impossible. The subset premise is kept
literal even though positivity of every even spin already gives the stronger
statement without it. -/
theorem no_negative_subarc_scarFreeWindowCircuit {minus : List Lattice}
    (_hminus : minus ⊆ scarFreeWindowCircuit)
    (hm : SignedAgreementPath flatOddHeight (-1) minus)
    {m : Lattice} (hmM : m ∈ minus) : False :=
  flatOdd_not_negative_signedAgreementPath (List.ne_nil_of_mem hmM) hm

/-- The actual origin-pinned flat representative on the period-eight
both-zero-winding torus has exactly the flat two-gauge height. -/
theorem twoGaugeHeight_scarFreeSample :
    twoGaugeHeight (FiniteComponentFlipDLR.flatOddSample 4, false) = flatOddHeight := by
  rw [twoGaugeHeight_false]
  unfold FiniteComponentFlipDLR.flatOddSample
  rw [zeroWindingHeight_environmentOfHeight]
  rfl

/-- The flat representative supplies the standard nonemptiness witness for
the period-eight auxiliary law. -/
noncomputable instance scarFreeEnvironmentNonempty : Nonempty (ZeroWindingEnvironment 8) :=
  ⟨FiniteComponentFlipDLR.flatOddSample 4⟩

/-- The full even-agreement auxiliary set on the origin-pinned flat state.
At square ice this is the unique auxiliary set charged by the canonical law. -/
noncomputable def scarFreeAuxState : ZeroWindingState 8 :=
  ((FiniteComponentFlipDLR.flatOddSample 4, false),
    evenAgreements (FiniteComponentFlipDLR.flatOddSample 4).1)

/-- The auxiliary state's two-gauge height is the flat height. -/
theorem twoGaugeHeight_scarFreeAuxState :
    twoGaugeHeight scarFreeAuxState.1 = flatOddHeight :=
  twoGaugeHeight_scarFreeSample

/-- The flat auxiliary state has nonzero mass in the actual normalized
both-zero-winding square-ice law. -/
theorem scarFreeAuxState_mem_support :
    scarFreeAuxState ∈ (zeroWindingPMF 8 1 le_rfl).support := by
  rw [PMF.mem_support_iff, zeroWindingPMF_one_apply]
  rw [if_pos (show scarFreeAuxState.2 = evenAgreements scarFreeAuxState.1.1.1 from rfl)]
  exact ENNReal.inv_ne_zero.mpr
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))

/-- The same positive circuit exists on the actual positive-mass auxiliary
state, not just on an abstract height function. -/
theorem signedAgreementCircuit_scarFreeAuxState :
    SignedAgreementCircuit (twoGaugeHeight scarFreeAuxState.1)
      1 scarFreeWindowCircuit := by
  rw [twoGaugeHeight_scarFreeAuxState]
  exact signedAgreementCircuit_scarFreeWindowCircuit

/-- **Direct-constructor obstruction on the actual positive-mass carrier.**
With the positive scar-free circuit above, supplying the negative signed
subarc and its distinguished vertex required by
`polarDomainOfSignedCircuitWindow` is impossible. This concerns the scar-free
(`B = ∅`) case of Lemma 19.4; it does not refute the partial-circuit estimate
or any non-scar-free polar domain. -/
theorem no_scarFree_polarWindow_negative_arc {minus : List Lattice}
    (hminus : minus ⊆ scarFreeWindowCircuit)
    (hm : SignedAgreementPath (twoGaugeHeight scarFreeAuxState.1) (-1) minus)
    {m : Lattice} (hmM : m ∈ minus) : False := by
  rw [twoGaugeHeight_scarFreeAuxState] at hm
  exact no_negative_subarc_scarFreeWindowCircuit hminus hm hmM

end SquareIce.TorusLimit.DKKLMPolarExplored
