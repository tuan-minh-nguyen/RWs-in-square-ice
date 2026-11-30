import SquareIce.TorusLimit.NondegenerateSurroundingCircuitBridge
import SquareIce.TorusLimit.DKKLMCircuitBoundReduction
import SquareIce.TorusLimit.ProjectedSignedLaw
import SquareIce.TorusLimit.DKKLMLemma18_5Transport

set_option warningAsError true

/-!
# Actual open-circuit events for DKKLM (330)

The older annular event uses agreement diagonals only. A DKKLM circuit also
requires its diagonals to belong to the auxiliary open configuration. This
module constructs that stronger event directly in the three signed
coordinates `(σ, ω⁺, ω⁻)`, with `ω⁻` order-dual, and pulls it back to the
literal both-zero-winding carrier. The probabilistic four-point condition is
kept separate from these geometric results.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit

open InfiniteVolume DKKLMPolarExplored SquareIce.PartialCircuitBlocking OddSpinCompletion
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.DKKLMAuxiliary.ProjectedSignedLaw
open SquareIce.TorusLimit.DKKLMAuxiliary.Lemma18_5Transport

noncomputable section

/-- The actual duplicate-free signed observation of a both-zero state. -/
noncomputable def signedObservation {L : ℕ} [NeZero L]
    (a : ZeroWindingState L) : ProjectedSignedState L :=
  toProjectedSignedState (toSpinState (includeZeroWinding a))

/-- A square index for the unoriented diagonal `uv` in the periodic lift. -/
def ObservationEdge {L : ℕ} [NeZero L] (q : Vertex L) (u v : Lattice) : Prop :=
  spinEvenEndpoints L q = (vertexMod L u, vertexMod L v) ∨
    spinEvenEndpoints L q = (vertexMod L v, vertexMod L u)

/-- The purely geometric part of a self-avoiding circuit. -/
def ObservationCircuitShape (γ : List Lattice) : Prop :=
  γ.Forall EvenFace ∧ γ.IsChain (fun u v => DiagonalAdjacent u v ∧ EvenFace u) ∧
    γ.head? = γ.getLast? ∧ γ.dropLast.Nodup ∧ 5 ≤ γ.length

/-- A signed open circuit. Openness is imposed on every torus square which
indexes a consecutive diagonal. The separate indexing conjunct rules out a
vacuous open-edge condition on a short-period torus. -/
def OpenObservationCircuit {L : ℕ} [NeZero L]
    (σ ω : Vertex L → Bool) (s : Bool) (γ : List Lattice) : Prop :=
  ObservationCircuitShape γ ∧
    (∀ u ∈ γ, σ (vertexMod L u) = s) ∧
    (∀ u v, ConsecutivePair γ u v ∨ ConsecutivePair γ v u →
      ∃ q : Vertex L, ObservationEdge q u v) ∧
    (∀ u v q, ConsecutivePair γ u v ∨ ConsecutivePair γ v u →
      ObservationEdge q u v → ω q = true)

/-- The fixed positive-boundary circuit event in signed coordinates. -/
def positiveOpenCircuitEvent {L : ℕ} [NeZero L]
    (γ : List Lattice) : Set (ProjectedSignedState L) :=
  {z | OpenObservationCircuit z.1.1 z.2.1 true γ}

/-- The fixed negative circuit event in signed coordinates. -/
def negativeOpenCircuitEvent {L : ℕ} [NeZero L]
    (γ : List Lattice) : Set (ProjectedSignedState L) :=
  {z | OpenObservationCircuit z.1.1 z.2.2 false γ}

/-- The negative boundary-scar event `{S ⊂ ω⁻}`. -/
def negativeOpenBoundaryEvent {L : ℕ} [NeZero L]
    (S : Set (Vertex L)) : Set (ProjectedSignedState L) :=
  {z | ∀ q ∈ S, z.2.2 q = true}

/-- The geometric edge support needed for interior measurability. -/
def InteriorObservationCircuitSupport {L : ℕ} [NeZero L]
    (D : PolarDomain L) (γ : List Lattice) : Prop :=
  (∀ z ∈ γ, D.Inside z) ∧
    ∀ u v q, ConsecutivePair γ u v ∨ ConsecutivePair γ v u →
      ObservationEdge q u v → D.InsideSquare q

/-- A negative open circuit around the annulus centre, with every vertex and
open edge read from the polar interior. -/
def negativeOpenSurroundingCircuitEvent {L : ℕ} [NeZero L]
    (D : PolarDomain L) (seed : Lattice) (r R : ℕ) : Set (ProjectedSignedState L) :=
  {z | ∃ γ : List Lattice, ∃ _hγ : 5 ≤ γ.length,
    OpenObservationCircuit z.1.1 z.2.2 false γ ∧
      CircuitInAnnulus seed r R γ ∧
      Pick.toReal seed ∈ boundedComplementInterior (signedCircuitPolygon γ _hγ) ∧
      InteriorObservationCircuitSupport D γ}

/-- A conditioning event closed under the two lattice operations. -/
def LatticeEvent {α : Type*} [Lattice α] (Q : Set α) : Prop :=
  ∀ ⦃a b : α⦄, a ∈ Q → b ∈ Q → a ⊓ b ∈ Q ∧ a ⊔ b ∈ Q

/-- Decreasing events use the actual product order, including order reversal
on the negative open-edge coordinate. -/
def DecreasingEvent {α : Type*} [Preorder α] (U : Set α) : Prop :=
  ∀ ⦃a b : α⦄, a ≤ b → b ∈ U → a ∈ U

/-- Positive open-circuit cylinders are lattice events. -/
theorem latticeEvent_positiveOpenCircuitEvent {L : ℕ} [NeZero L]
    (γ : List Lattice) : LatticeEvent (positiveOpenCircuitEvent (L := L) γ) := by
  intro a b ha hb
  change OpenObservationCircuit a.1.1 a.2.1 true γ at ha
  change OpenObservationCircuit b.1.1 b.2.1 true γ at hb
  have hspin_inf : ∀ u ∈ γ, (a ⊓ b).1.1 (vertexMod L u) = true := by
    intro u hu
    change (a.1.1 ⊓ b.1.1) (vertexMod L u) = true
    rw [Pi.inf_apply, ha.2.1 u hu, hb.2.1 u hu]
    rfl
  have hspin_sup : ∀ u ∈ γ, (a ⊔ b).1.1 (vertexMod L u) = true := by
    intro u hu
    change (a.1.1 ⊔ b.1.1) (vertexMod L u) = true
    rw [Pi.sup_apply, ha.2.1 u hu]
    rfl
  have hopen_inf : ∀ u v q, ConsecutivePair γ u v ∨ ConsecutivePair γ v u →
      ObservationEdge q u v → (a ⊓ b).2.1 q = true := by
    intro u v q hp hq
    change (a.2.1 ⊓ b.2.1) q = true
    rw [Pi.inf_apply, ha.2.2.2 u v q hp hq, hb.2.2.2 u v q hp hq]
    rfl
  have hopen_sup : ∀ u v q, ConsecutivePair γ u v ∨ ConsecutivePair γ v u →
      ObservationEdge q u v → (a ⊔ b).2.1 q = true := by
    intro u v q hp hq
    change (a.2.1 ⊔ b.2.1) q = true
    rw [Pi.sup_apply, ha.2.2.2 u v q hp hq]
    rfl
  exact ⟨⟨ha.1, hspin_inf, ha.2.2.1, hopen_inf⟩,
    ha.1, hspin_sup, ha.2.2.1, hopen_sup⟩

/-- A negative open circuit is decreasing in the DKKLM signed order. -/
theorem decreasing_negativeOpenCircuitEvent {L : ℕ} [NeZero L]
    (γ : List Lattice) : DecreasingEvent (negativeOpenCircuitEvent (L := L) γ) := by
  intro a b hab hb
  change OpenObservationCircuit b.1.1 b.2.2 false γ at hb
  change OpenObservationCircuit a.1.1 a.2.2 false γ
  refine ⟨hb.1, ?_, hb.2.2.1, ?_⟩
  · intro u hu
    have h := hab.1 (vertexMod L u)
    change a.1.1 (vertexMod L u) ≤ b.1.1 (vertexMod L u) at h
    rw [hb.2.1 u hu] at h
    exact le_antisymm h bot_le
  · intro u v q hp hq
    have h := hab.2.2 q
    change b.2.2 q ≤ a.2.2 q at h
    rw [hb.2.2.2 u v q hp hq] at h
    exact le_antisymm le_top h

/-- Requiring a fixed set of negative open edges is decreasing. -/
theorem decreasing_negativeOpenBoundaryEvent {L : ℕ} [NeZero L]
    (S : Set (Vertex L)) : DecreasingEvent (negativeOpenBoundaryEvent (L := L) S) := by
  intro a b hab hb q hq
  have h := hab.2.2 q
  change b.2.2 q ≤ a.2.2 q at h
  rw [hb q hq] at h
  exact le_antisymm le_top h

/-- Arbitrary unions of decreasing events are decreasing. -/
lemma DecreasingEvent.iUnion {α ι : Type*} [Preorder α] {U : ι → Set α}
    (h : ∀ i, DecreasingEvent (U i)) : DecreasingEvent (⋃ i, U i) := by
  intro a b hab hb
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hb
  exact Set.mem_iUnion.mpr ⟨i, h i hab hi⟩

/-- The existential centre-surrounding circuit event is decreasing: all
annulus, Jordan and support conditions are state-independent. -/
theorem decreasing_negativeOpenSurroundingCircuitEvent {L : ℕ} [NeZero L]
    (D : PolarDomain L) (seed : Lattice) (r R : ℕ) :
    DecreasingEvent (negativeOpenSurroundingCircuitEvent D seed r R) := by
  intro a b hab hb
  obtain ⟨γ, hγ, hc, hann, hroot, hsupp⟩ := hb
  exact ⟨γ, hγ, decreasing_negativeOpenCircuitEvent γ hab hc, hann, hroot, hsupp⟩

/-- The positive conditioning event pulled back to the literal both-zero
carrier, retaining both winding restrictions in its type and measure. -/
def positiveBoundaryPreimage {L : ℕ} [NeZero L]
    (γ : List Lattice) : Set (ZeroWindingState L) :=
  signedObservation ⁻¹' positiveOpenCircuitEvent γ

/-- The negative circuit preimage on the both-zero carrier. -/
def negativeCircuitPreimage {L : ℕ} [NeZero L]
    (D : PolarDomain L) (seed : Lattice) (r R : ℕ) : Set (ZeroWindingState L) :=
  signedObservation ⁻¹' negativeOpenSurroundingCircuitEvent D seed r R

/-- The negative boundary preimage on the both-zero carrier. -/
def negativeBoundaryPreimage {L : ℕ} [NeZero L]
    (S : Set (Vertex L)) : Set (ZeroWindingState L) :=
  signedObservation ⁻¹' negativeOpenBoundaryEvent S


/-- Every square indexes its own even diagonal, independently of the chosen
periodic representative. -/
lemma observationEdge_evenDiagonal {L : ℕ} [NeZero L] (hL : Even L)
    (x : Lattice) :
    ObservationEdge (vertexMod L x) (evenDiagonal x).1 (evenDiagonal x).2 := by
  apply Or.inl
  apply Prod.ext
  · exact vertexMod_evenDiagonal_fst hL x
  · exact vertexMod_evenDiagonal_snd hL x

/-- Diagonal indices do not depend on orientation. -/
lemma observationEdge_symm {L : ℕ} [NeZero L] {q : Vertex L} {u v : Lattice}
    (h : ObservationEdge q u v) : ObservationEdge q v u := h.elim Or.inr Or.inl

/-- On an even-period torus every even-face diagonal has an actual square
index.  The four cases are the four orientations of a unit diagonal. -/
lemma exists_observationEdge_of_diagonalAdjacent {L : ℕ} [NeZero L]
    (hL : Even L) {u v : Lattice} (hu : EvenFace u)
    (huv : DiagonalAdjacent u v) : ∃ q : Vertex L, ObservationEdge q u v := by
  have hv : EvenFace v := evenFace_of_diagonal huv hu
  rcases huv with rfl | rfl | rfl | rfl
  · refine ⟨vertexMod L u, ?_⟩
    simpa only [evenDiagonal, if_pos hu] using observationEdge_evenDiagonal hL u
  · refine ⟨vertexMod L (u - (1, 1)), ?_⟩
    have hd := observationEdge_symm (observationEdge_evenDiagonal hL (u - (1, 1)))
    have he : u - (1, 1) + (1, 1) = u := by abel
    simpa only [evenDiagonal, if_pos hv, he] using hd
  · let x := u + (0, -1)
    have hx : ¬ EvenFace x := by
      rw [EvenFace, Int.even_iff] at hu ⊢
      simp only [x, Prod.fst_add, Prod.snd_add]
      omega
    have he₁ : x + (1, 0) = u + (1, -1) := by dsimp [x]; abel
    have he₂ : x + (0, 1) = u := by dsimp [x]; abel
    refine ⟨vertexMod L x, ?_⟩
    have hd := observationEdge_symm (observationEdge_evenDiagonal hL x)
    simpa only [evenDiagonal, if_neg hx, he₁, he₂] using hd
  · let x := u + (-1, 0)
    have hx : ¬ EvenFace x := by
      rw [EvenFace, Int.even_iff] at hu ⊢
      simp only [x, Prod.fst_add, Prod.snd_add]
      omega
    have he₁ : x + (1, 0) = u := by dsimp [x]; abel
    have he₂ : x + (0, 1) = u - (1, -1) := by dsimp [x]; abel
    refine ⟨vertexMod L x, ?_⟩
    have hd := observationEdge_evenDiagonal hL x
    simpa only [evenDiagonal, if_neg hx, he₁, he₂] using hd

/-- `true` denotes spin `+1` and `false` spin `-1`. -/
def observationSign : Bool → ℤ
  | true => 1
  | false => -1

/-- The normalized spin and signed open coordinates before packing them into
the subtype.  Keeping these definitions separate makes the preimage formulas
literally definitional. -/
def actualNormalizedSpin {L : ℕ} [NeZero L] (a : ZeroWindingState L) :
    Vertex L → Bool :=
  evenSpinRepresentative (toSpinState (includeZeroWinding a)).1

/-- The signed open-edge field read from the actual auxiliary set. -/
def actualSignedOpen {L : ℕ} [NeZero L] (a : ZeroWindingState L) (s : Bool) :
    Vertex L → Bool :=
  fun q => decide (q ∈ spinSignedOpenEdges (toSpinState (includeZeroWinding a)).1 a.2 s)

/-- The signed circuit read directly from an actual both-zero state. -/
def actualOpenObservationCircuit {L : ℕ} [NeZero L]
    (a : ZeroWindingState L) (s : Bool) (γ : List Lattice) : Prop :=
  OpenObservationCircuit (actualNormalizedSpin a) (actualSignedOpen a s) s γ

/-- Positive preimage formula in the actual spin/open coordinates. -/
theorem positiveBoundaryPreimage_eq_actual {L : ℕ} [NeZero L] (γ : List Lattice) :
    positiveBoundaryPreimage (L := L) γ =
      {a | actualOpenObservationCircuit a true γ} := rfl

/-- Negative fixed-circuit preimage formula in the actual coordinates. -/
theorem signedObservation_preimage_negativeOpenCircuitEvent {L : ℕ} [NeZero L]
    (γ : List Lattice) :
    signedObservation ⁻¹' negativeOpenCircuitEvent (L := L) γ =
      {a | actualOpenObservationCircuit a false γ} := rfl

/-- The normalized even spin agrees with the two-gauge height spin. -/
lemma actualNormalizedSpin_sign {L : ℕ} [NeZero L] (hL : Even L)
    (a : ZeroWindingState L) (x : Lattice) (hx : EvenFace x) :
    (if actualNormalizedSpin a (vertexMod L x) = true then (1 : ℤ) else -1) =
      evenSpin (twoGaugeHeight a.1) x := by
  have hr : EvenFace (vertexRep L (vertexMod L x)) :=
    (evenFace_vertexMod_iff hL (vertexMod_vertexRep L (vertexMod L x)).symm).mp hx
  simp only [actualNormalizedSpin, evenSpinRepresentative, hr, if_pos]
  have h := torusSpin_vertexMod hL (includeZeroWinding a).1 x
  change (if torusSpin (includeZeroWinding a).1 (vertexMod L x) = true then
    (1 : ℤ) else -1) = _
  rw [h]
  simp only [faceSpin, hx, if_pos]
  rfl

/-- A signed Boolean value on the torus determines the corresponding height
spin on an even face. -/
lemma torusSpin_includeZeroWinding_eq_of_evenSpin {L : ℕ} [NeZero L]
    (hL : Even L) (a : ZeroWindingState L) (s : Bool)
    (x : Lattice) (hx : EvenFace x)
    (hs : evenSpin (twoGaugeHeight a.1) x = observationSign s) :
    torusSpin (includeZeroWinding a).1 (vertexMod L x) = s := by
  cases s
  · exact torusSpin_eq_false_of_evenSpin_eq_neg_one hL _ hx hs
  · exact torusSpin_eq_true_of_evenSpin_eq_one hL _ hx hs

/-- The exact height-circuit characterization.  In particular, the observed
circuit cannot be vacuous when its auxiliary open edges are closed. -/
theorem actualOpenObservationCircuit_iff {L : ℕ} [NeZero L] (hL : Even L)
    (a : ZeroWindingState L) (s : Bool) (γ : List Lattice) :
    actualOpenObservationCircuit a s γ ↔
      SignedAgreementCircuit (twoGaugeHeight a.1) (observationSign s) γ ∧
      (∀ u v, ConsecutivePair γ u v ∨ ConsecutivePair γ v u →
        ∃ q : Vertex L, ObservationEdge q u v) ∧
      (∀ u v q, ConsecutivePair γ u v ∨ ConsecutivePair γ v u →
        ObservationEdge q u v → q ∈ a.2) := by
  classical
  constructor
  · intro h
    have hsign (u : Lattice) (hu : u ∈ γ) :
        evenSpin (twoGaugeHeight a.1) u = observationSign s := by
      have he : EvenFace u := List.forall_iff_forall_mem.mp h.1.1 u hu
      have hs := actualNormalizedSpin_sign hL a u he
      rw [h.2.1 u hu] at hs
      cases s <;> simpa [observationSign] using hs.symm
    have hC : SignedAgreementCircuit (twoGaugeHeight a.1) (observationSign s) γ := by
      refine ⟨?_, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2⟩
      refine ⟨List.forall_iff_forall_mem.mpr ?_, ?_⟩
      · intro u hu
        exact ⟨List.forall_iff_forall_mem.mp h.1.1 u hu, hsign u hu⟩
      · exact h.1.2.1.imp_of_mem_imp fun u v hu hv huv =>
          ⟨huv.1, huv.2, (hsign u hu).trans (hsign v hv).symm⟩
    refine ⟨hC, h.2.2.1, ?_⟩
    intro u v q hp hq
    have hb := h.2.2.2 u v q hp hq
    change decide (q ∈ spinSignedOpenEdges (toSpinState (includeZeroWinding a)).1 a.2 s) = true at hb
    exact (Finset.mem_filter.mp (of_decide_eq_true hb)).1
  · rintro ⟨hC, hindex, hopen⟩
    have hsign (u : Lattice) (hu : u ∈ γ) : actualNormalizedSpin a (vertexMod L u) = s := by
      have he : EvenFace u := evenFace_mem_signedAgreementPath hC.path hu
      have hs := actualNormalizedSpin_sign hL a u he
      rw [evenSpin_mem_signedAgreementPath hC.path hu] at hs
      cases ht : actualNormalizedSpin a (vertexMod L u) <;>
        cases s <;> simp [observationSign, ht] at hs ⊢
    refine ⟨⟨List.forall_iff_forall_mem.mpr
      (fun u hu => evenFace_mem_signedAgreementPath hC.path hu),
      hC.path.2.imp (fun _ _ h => ⟨h.1, h.2.1⟩), hC.2.1, hC.2.2.1, hC.2.2.2⟩,
      hsign, hindex, ?_⟩
    intro u v q hp hq
    have hu : u ∈ γ := hp.elim (fun h => (mem_of_consecutivePair h).1)
      (fun h => (mem_of_consecutivePair h).2)
    have hv : v ∈ γ := hp.elim (fun h => (mem_of_consecutivePair h).2)
      (fun h => (mem_of_consecutivePair h).1)
    have hsu := torusSpin_includeZeroWinding_eq_of_evenSpin hL a s u
      (evenFace_mem_signedAgreementPath hC.path hu) (evenSpin_mem_signedAgreementPath hC.path hu)
    have hsv := torusSpin_includeZeroWinding_eq_of_evenSpin hL a s v
      (evenFace_mem_signedAgreementPath hC.path hv) (evenSpin_mem_signedAgreementPath hC.path hv)
    change decide (q ∈ spinSignedOpenEdges (toSpinState (includeZeroWinding a)).1 a.2 s) = true
    simp only [spinSignedOpenEdges, Finset.mem_filter, decide_eq_true_eq]
    rcases hq with hq | hq
    · exact ⟨hopen u v q hp (Or.inl hq), by simpa only [hq, toSpinState] using And.intro hsu hsv⟩
    · exact ⟨hopen u v q hp (Or.inr hq), by simpa only [hq, toSpinState] using And.intro hsv hsu⟩

/-- A relation in an `IsChain` list holds on every explicitly presented
consecutive pair. -/
lemma isChain_relation_of_consecutivePair {R : Lattice → Lattice → Prop}
    {γ : List Lattice} (hC : γ.IsChain R) {u v : Lattice}
    (hp : ConsecutivePair γ u v) : R u v := by
  obtain ⟨pre, post, rfl⟩ := hp
  induction pre with
  | nil =>
      simp only [List.nil_append] at hC
      exact (List.isChain_cons.mp hC).1 v (by simp)
  | cons a pre ih =>
      simp only [List.cons_append] at hC
      exact ih (List.isChain_cons.mp hC).2

/-- On a canonical square-ice auxiliary state, every signed agreement
circuit is automatically an actual open signed circuit. -/
theorem actualOpenObservationCircuit_of_signedAgreementCircuit_of_canonicalEdges
    {L : ℕ} [NeZero L] (hL : Even L) (a : ZeroWindingState L) (s : Bool) (γ : List Lattice)
    (C : SignedAgreementCircuit (twoGaugeHeight a.1) (observationSign s) γ)
    (hB : a.2 = evenAgreements a.1.1.1) : actualOpenObservationCircuit a s γ := by
  apply (actualOpenObservationCircuit_iff hL a s γ).mpr
  refine ⟨C, ?_, ?_⟩
  · intro u v hp
    have hu : u ∈ γ := hp.elim (fun h => (mem_of_consecutivePair h).1)
      (fun h => (mem_of_consecutivePair h).2)
    have he : EvenFace u := evenFace_mem_signedAgreementPath C.path hu
    have hd : DiagonalAdjacent u v := hp.elim
      (fun h => (isChain_relation_of_consecutivePair C.path.2 h).1)
      (fun h => diagonalAdjacent_symm (isChain_relation_of_consecutivePair C.path.2 h).1)
    exact exists_observationEdge_of_diagonalAdjacent hL he hd
  · intro u v q hp hq
    have hu : u ∈ γ := hp.elim (fun h => (mem_of_consecutivePair h).1)
      (fun h => (mem_of_consecutivePair h).2)
    have hv : v ∈ γ := hp.elim (fun h => (mem_of_consecutivePair h).2)
      (fun h => (mem_of_consecutivePair h).1)
    have hsu := torusSpin_includeZeroWinding_eq_of_evenSpin hL a s u
      (evenFace_mem_signedAgreementPath C.path hu) (evenSpin_mem_signedAgreementPath C.path hu)
    have hsv := torusSpin_includeZeroWinding_eq_of_evenSpin hL a s v
      (evenFace_mem_signedAgreementPath C.path hv) (evenSpin_mem_signedAgreementPath C.path hv)
    rw [hB]
    apply (mem_evenAgreements_iff_torusSpin hL (includeZeroWinding a).1 q).mpr
    change torusSpin (includeZeroWinding a).1 (spinEvenEndpoints L q).1 =
      torusSpin (includeZeroWinding a).1 (spinEvenEndpoints L q).2
    rcases hq with hq | hq
    · rw [hq, hsu, hsv]
    · rw [hq, hsv, hsu]

/-- The integrated scar-free positive circuit is a circuit of genuinely open
positive auxiliary edges, not just of agreement diagonals. -/
theorem actualOpenObservationCircuit_scarFreeAuxState :
    actualOpenObservationCircuit DKKLMPolarExplored.scarFreeAuxState true
      DKKLMPolarExplored.scarFreeWindowCircuit := by
  apply actualOpenObservationCircuit_of_signedAgreementCircuit_of_canonicalEdges
    (a := DKKLMPolarExplored.scarFreeAuxState) (s := true)
    (γ := DKKLMPolarExplored.scarFreeWindowCircuit) (by decide)
  · simpa only [observationSign] using DKKLMPolarExplored.signedAgreementCircuit_scarFreeAuxState
  · rfl

/-- Membership of the supported scar-free representative in the new positive
conditioning event. -/
theorem scarFreeAuxState_mem_positiveBoundaryPreimage :
    DKKLMPolarExplored.scarFreeAuxState ∈
      positiveBoundaryPreimage DKKLMPolarExplored.scarFreeWindowCircuit := by
  rw [positiveBoundaryPreimage_eq_actual]
  exact actualOpenObservationCircuit_scarFreeAuxState

/-- The actual positive open-circuit conditioning event has positive mass.
This is nonvacuity only, not a circuit lower bound uniform in scale. -/
theorem zeroWindingPMF_scarFree_positiveBoundaryPreimage_pos :
    0 < (zeroWindingPMF 8 1 le_rfl).toOuterMeasure
      (positiveBoundaryPreimage DKKLMPolarExplored.scarFreeWindowCircuit) := by
  have hatom : 0 < zeroWindingPMF 8 1 le_rfl DKKLMPolarExplored.scarFreeAuxState :=
    lt_of_le_of_ne bot_le (Ne.symm DKKLMPolarExplored.scarFreeAuxState_pmf_one_ne_zero)
  have hsingle : zeroWindingPMF 8 1 le_rfl DKKLMPolarExplored.scarFreeAuxState ≤
      (zeroWindingPMF 8 1 le_rfl).toOuterMeasure
        (positiveBoundaryPreimage DKKLMPolarExplored.scarFreeWindowCircuit) := by
    calc
      zeroWindingPMF 8 1 le_rfl DKKLMPolarExplored.scarFreeAuxState =
          (zeroWindingPMF 8 1 le_rfl).toOuterMeasure
            {DKKLMPolarExplored.scarFreeAuxState} :=
        (PMF.toOuterMeasure_apply_singleton _ _).symm
      _ ≤ _ := measure_mono
        (Set.singleton_subset_iff.mpr scarFreeAuxState_mem_positiveBoundaryPreimage)
  exact hatom.trans_le hsingle

/-- The scar-free negative boundary event is vacuous, as required by the
`B = ∅` branch of Lemma 19.4. -/
theorem negativeBoundaryPreimage_empty {L : ℕ} [NeZero L] :
    negativeBoundaryPreimage (L := L) ∅ = Set.univ := by
  ext a
  simp [negativeBoundaryPreimage, negativeOpenBoundaryEvent]

/-- Exterior support for a fixed observed circuit. -/
def ExteriorObservationCircuitSupport {L : ℕ} [NeZero L]
    (D : PolarDomain L) (γ : List Lattice) : Prop :=
  (∀ z ∈ γ, ¬ D.Inside z) ∧
    ∀ u v q, ConsecutivePair γ u v ∨ ConsecutivePair γ v u →
      ObservationEdge q u v → ¬ D.InsideSquare q

/-- The actual open negative circuit preimage is interior measurable. -/
theorem isPolarInteriorEvent_negativeCircuitPreimage {L : ℕ} [NeZero L]
    (hL : Even L) (D : PolarDomain L) (seed : Lattice) (r R : ℕ) :
    IsPolarInteriorEvent D (negativeCircuitPreimage D seed r R) := by
  intro a b hs he
  change (∃ γ : List Lattice, ∃ _hγ : 5 ≤ γ.length,
    actualOpenObservationCircuit a false γ ∧ CircuitInAnnulus seed r R γ ∧
      Pick.toReal seed ∈ boundedComplementInterior (signedCircuitPolygon γ _hγ) ∧
      InteriorObservationCircuitSupport D γ) ↔ _
  constructor <;> rintro ⟨γ, hγ, hC, hann, hroot, hsupp⟩
  · refine ⟨γ, hγ, ?_, hann, hroot, hsupp⟩
    apply (actualOpenObservationCircuit_iff hL b false γ).mpr
    obtain ⟨C, hi, ho⟩ := (actualOpenObservationCircuit_iff hL a false γ).mp hC
    refine ⟨(signedAgreementCircuit_congr_of_evenSpin
      (fun z hz hez => hs z (hsupp.1 z hz) hez)).mp C, hi, ?_⟩
    intro u v q hp hq
    exact (he q (hsupp.2 u v q hp hq)).mp (ho u v q hp hq)
  · refine ⟨γ, hγ, ?_, hann, hroot, hsupp⟩
    apply (actualOpenObservationCircuit_iff hL a false γ).mpr
    obtain ⟨C, hi, ho⟩ := (actualOpenObservationCircuit_iff hL b false γ).mp hC
    refine ⟨(signedAgreementCircuit_congr_of_evenSpin
      (fun z hz hez => hs z (hsupp.1 z hz) hez)).mpr C, hi, ?_⟩
    intro u v q hp hq
    exact (he q (hsupp.2 u v q hp hq)).mpr (ho u v q hp hq)

/-- A positive open circuit with exterior vertex and edge support is an
actual exterior event, not merely a formal preimage. -/
theorem isPolarExteriorEvent_positiveBoundaryPreimage {L : ℕ} [NeZero L]
    (hL : Even L) (D : PolarDomain L) (γ : List Lattice)
    (hsupp : ExteriorObservationCircuitSupport D γ) :
    IsPolarExteriorEvent D (positiveBoundaryPreimage γ) := by
  intro a b hh he
  change actualOpenObservationCircuit a true γ ↔ actualOpenObservationCircuit b true γ
  have hspin : ∀ z ∈ γ, EvenFace z →
      evenSpin (twoGaugeHeight a.1) z = evenSpin (twoGaugeHeight b.1) z := by
    intro z hz _
    unfold evenSpin
    rw [hh z (hsupp.1 z hz)]
  constructor
  · intro ha
    apply (actualOpenObservationCircuit_iff hL b true γ).mpr
    obtain ⟨C, hi, ho⟩ := (actualOpenObservationCircuit_iff hL a true γ).mp ha
    refine ⟨(signedAgreementCircuit_congr_of_evenSpin hspin).mp C, hi, ?_⟩
    intro u v q hp hq
    exact (he q (hsupp.2 u v q hp hq)).mp (ho u v q hp hq)
  · intro hb
    apply (actualOpenObservationCircuit_iff hL a true γ).mpr
    obtain ⟨C, hi, ho⟩ := (actualOpenObservationCircuit_iff hL b true γ).mp hb
    refine ⟨(signedAgreementCircuit_congr_of_evenSpin hspin).mpr C, hi, ?_⟩
    intro u v q hp hq
    exact (he q (hsupp.2 u v q hp hq)).mpr (ho u v q hp hq)


/-- The new open circuit is a refinement of the older agreement-only
centre-surrounding event.  No reverse inclusion is claimed. -/
theorem negativeCircuitPreimage_subset_surroundingAgreementEvent {L : ℕ} [NeZero L]
    (hL : Even L) (D : PolarDomain L) (seed : Lattice) (r R : ℕ) :
    negativeCircuitPreimage D seed r R ⊆
      SurroundingCircuitBridge.surroundingNegativeAnnularCircuitEvent D seed r R := by
  intro a ha
  change ∃ γ : List Lattice, ∃ _hγ : 5 ≤ γ.length,
    actualOpenObservationCircuit a false γ ∧ CircuitInAnnulus seed r R γ ∧
      Pick.toReal seed ∈ boundedComplementInterior (signedCircuitPolygon γ _hγ) ∧
      InteriorObservationCircuitSupport D γ at ha
  obtain ⟨γ, hγ, hC, hann, hroot, hsupp⟩ := ha
  have C := ((actualOpenObservationCircuit_iff hL a false γ).mp hC).1
  exact ⟨γ, hγ, C, hann, hsupp.1, hroot⟩

/-- Literal geometric reading of a negative boundary preimage: each required
square is open and both endpoints of its even diagonal have negative spin. -/
theorem mem_negativeBoundaryPreimage {L : ℕ} [NeZero L]
    (S : Set (Vertex L)) (a : ZeroWindingState L) :
    a ∈ negativeBoundaryPreimage S ↔ ∀ q ∈ S, q ∈ a.2 ∧
      torusSpin (includeZeroWinding a).1 (spinEvenEndpoints L q).1 = false ∧
      torusSpin (includeZeroWinding a).1 (spinEvenEndpoints L q).2 = false := by
  classical
  change (∀ q ∈ S, decide (q ∈ spinSignedOpenEdges
    (toSpinState (includeZeroWinding a)).1 a.2 false) = true) ↔ _
  constructor
  · intro h q hq
    have hm : q ∈ spinSignedOpenEdges (toSpinState (includeZeroWinding a)).1 a.2 false :=
      of_decide_eq_true (h q hq)
    exact Finset.mem_filter.mp hm
  · intro h q hq
    apply decide_eq_true
    exact Finset.mem_filter.mpr (h q hq)

/-- The negative indicator of a decreasing event is increasing. -/
lemma monotone_neg_indicator_of_decreasing {α : Type*} [Preorder α]
    {U : Set α} (hU : DecreasingEvent U) :
    Monotone (fun a => -U.indicator (fun _ => (1 : ℝ)) a) := by
  classical
  intro a b hab
  by_cases hb : b ∈ U
  · have ha : a ∈ U := hU hab hb
    simp [ha, hb]
  · simp only [Set.indicator_apply, hb, if_false, neg_zero]
    split_ifs <;> norm_num

/-- Restriction to a lattice event preserves a nonnegative four-point weight
inequality. -/
lemma lattice_indicator_weight {α : Type*} [Fintype α] [DistribLattice α]
    {w : α → ℝ} (hw : 0 ≤ w) {Q : Set α} (hQ : LatticeEvent Q)
    (hlattice : ∀ a ∈ Q, ∀ b ∈ Q, w a * w b ≤ w (a ⊓ b) * w (a ⊔ b)) :
    0 ≤ Q.indicator w ∧
      ∀ a b, Q.indicator w a * Q.indicator w b ≤
        Q.indicator w (a ⊓ b) * Q.indicator w (a ⊔ b) := by
  classical
  have hnonneg : 0 ≤ Q.indicator w := by
    intro a
    simp only [Set.indicator_apply]
    split_ifs
    · exact hw a
    · exact le_rfl
  refine ⟨hnonneg, ?_⟩
  intro a b
  by_cases ha : a ∈ Q
  · by_cases hb : b ∈ Q
    · obtain ⟨hi, hs⟩ := hQ ha hb
      simpa only [Set.indicator_apply, ha, hb, hi, hs, if_true] using hlattice a ha b hb
    · simp only [Set.indicator_apply, hb, if_false, mul_zero]
      exact mul_nonneg (hnonneg _) (hnonneg _)
  · simp only [Set.indicator_apply, ha, if_false, zero_mul]
    exact mul_nonneg (hnonneg _) (hnonneg _)

/-- Finite conditional FKG in the exact cross-multiplied event-mass form.
The only input beyond order is the real atom four-point condition. -/
theorem pmf_association_of_latticeEvent {α : Type*} [Fintype α] [DistribLattice α]
    (p : PMF α) (Q U B : Set α)
    (hQ : LatticeEvent Q) (hU : DecreasingEvent U) (hB : DecreasingEvent B)
    (hlattice : ∀ a ∈ Q, ∀ b ∈ Q,
      pmfRealWeight p a * pmfRealWeight p b ≤
        pmfRealWeight p (a ⊓ b) * pmfRealWeight p (a ⊔ b)) :
    pmfExpectation p ((Q ∩ U).indicator (fun _ => (1 : ℝ))) *
        pmfExpectation p ((Q ∩ B).indicator (fun _ => (1 : ℝ))) ≤
      pmfExpectation p (Q.indicator (fun _ => (1 : ℝ))) *
        pmfExpectation p ((Q ∩ (U ∩ B)).indicator (fun _ => (1 : ℝ))) := by
  classical
  let w := pmfRealWeight p
  have hw : 0 ≤ w := fun a => (p a).toReal_nonneg
  obtain ⟨hwQ, hwQlattice⟩ := lattice_indicator_weight hw hQ hlattice
  let f := fun a => -U.indicator (fun _ => (1 : ℝ)) a
  let g := fun a => -B.indicator (fun _ => (1 : ℝ)) a
  have hf : Monotone f := monotone_neg_indicator_of_decreasing hU
  have hg : Monotone g := monotone_neg_indicator_of_decreasing hB
  have hbase : ∀ F G : α → ℝ, 0 ≤ F → 0 ≤ G → Monotone F → Monotone G →
      (∑ a, Q.indicator w a * F a) * (∑ a, Q.indicator w a * G a) ≤
        (∑ a, Q.indicator w a) * ∑ a, Q.indicator w a * (F a * G a) := by
    intro F G hF hG hFm hGm
    exact fkg F G (Q.indicator w) hwQ hF hG hFm hGm hwQlattice
  have h := weighted_fkg_of_monotone_of_nonneg_version (Q.indicator w) hbase f g hf hg
  change (∑ a, Q.indicator w a * f a) * (∑ a, Q.indicator w a * g a) ≤
    (∑ a, Q.indicator w a) * ∑ a, Q.indicator w a * (f a * g a) at h
  have hfneg (V : Set α) :
      (∑ a, Q.indicator w a * (-V.indicator (fun _ => (1 : ℝ)) a)) =
        -(∑ a, w a * (Q ∩ V).indicator (fun _ => (1 : ℝ)) a) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases haQ : a ∈ Q <;> by_cases haV : a ∈ V <;>
      simp [haQ, haV, w, pmfRealWeight]
  have hfg :
      (∑ a, Q.indicator w a * (f a * g a)) =
        ∑ a, w a * (Q ∩ (U ∩ B)).indicator (fun _ => (1 : ℝ)) a := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases haQ : a ∈ Q <;> by_cases haU : a ∈ U <;> by_cases haB : a ∈ B <;>
      simp [Set.indicator_apply, haQ, haU, haB, f, g, w]
  have hmass : (∑ a, Q.indicator w a) =
      ∑ a, w a * Q.indicator (fun _ => (1 : ℝ)) a := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a ∈ Q <;> simp [ha, w]
  rw [hfneg U, hfneg B, hfg, hmass] at h
  simpa only [neg_mul_neg, pmfExpectation, w, pmfRealWeight] using h

/-- On a finite carrier, real PMF event mass is an indicator expectation. -/
lemma toReal_pmf_outerMeasure {α : Type*} [Fintype α]
    (p : PMF α) (E : Set α) :
    (p.toOuterMeasure E).toReal = pmfExpectation p (E.indicator (fun _ => (1 : ℝ))) := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum]
  · unfold pmfExpectation
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a ∈ E <;> simp [ha]
  · intro a _
    by_cases ha : a ∈ E
    · simp [ha, p.apply_ne_top]
    · simp [ha]

/-- Conditional association with `ENNReal` outer-measure masses. -/
theorem pmf_outerMeasure_association_of_latticeEvent {α : Type*}
    [Fintype α] [DistribLattice α]
    (p : PMF α) (Q U B : Set α)
    (hQ : LatticeEvent Q) (hU : DecreasingEvent U) (hB : DecreasingEvent B)
    (hlattice : ∀ a ∈ Q, ∀ b ∈ Q,
      pmfRealWeight p a * pmfRealWeight p b ≤
        pmfRealWeight p (a ⊓ b) * pmfRealWeight p (a ⊔ b)) :
    p.toOuterMeasure (Q ∩ U) * p.toOuterMeasure (Q ∩ B) ≤
      p.toOuterMeasure Q * p.toOuterMeasure (Q ∩ (U ∩ B)) := by
  have hfinite (E : Set α) : p.toOuterMeasure E ≠ ∞ := by
    apply ne_of_lt
    calc
      p.toOuterMeasure E ≤ p.toOuterMeasure Set.univ := measure_mono (Set.subset_univ E)
      _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
      _ < ∞ := ENNReal.one_lt_top
  apply (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top (hfinite _) (hfinite _))
    (ENNReal.mul_ne_top (hfinite _) (hfinite _))).mp
  simp only [ENNReal.toReal_mul, toReal_pmf_outerMeasure]
  exact pmf_association_of_latticeEvent p Q U B hQ hU hB hlattice

/-- The actual normalized both-zero law observed in signed coordinates. -/
noncomputable def projectedBothZeroPMF (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (c : ℝ≥0) (hc : 1 ≤ c) :
    PMF (ProjectedSignedState L) :=
  (zeroWindingPMF L c hc).map signedObservation

/-- Each projected real atom is genuinely the sum of the actual both-zero
atoms in its signed-observation fibre. -/
theorem pmfRealWeight_projectedBothZeroPMF (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (c : ℝ≥0) (hc : 1 ≤ c) :
    pmfRealWeight (projectedBothZeroPMF L c hc) =
      pushforwardWeight signedObservation (pmfRealWeight (zeroWindingPMF L c hc)) := by
  exact pmfRealWeight_map (zeroWindingPMF L c hc) signedObservation

/-- Exact mass transport for every signed-observation event. -/
theorem projectedBothZeroPMF_toOuterMeasure_preimage (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (c : ℝ≥0) (hc : 1 ≤ c)
    (E : Set (ProjectedSignedState L)) :
    (zeroWindingPMF L c hc).toOuterMeasure (signedObservation ⁻¹' E) =
      (projectedBothZeroPMF L c hc).toOuterMeasure E := by
  rw [projectedBothZeroPMF, PMF.toOuterMeasure_map_apply]

/-- The summed projected-law comparison.  Its `hlattice` premise is the full
unsolved atom condition; no constant odd-fibre multiplicity is asserted. -/
theorem projectedBothZeroPMF_open_association_of_atomLattice
    (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) (Q U B : Set (ProjectedSignedState L))
    (hQ : LatticeEvent Q) (hU : DecreasingEvent U) (hB : DecreasingEvent B)
    (hlattice : ∀ a ∈ Q, ∀ b ∈ Q,
      pmfRealWeight (projectedBothZeroPMF L c hc) a *
          pmfRealWeight (projectedBothZeroPMF L c hc) b ≤
        pmfRealWeight (projectedBothZeroPMF L c hc) (a ⊓ b) *
          pmfRealWeight (projectedBothZeroPMF L c hc) (a ⊔ b)) :
    (projectedBothZeroPMF L c hc).toOuterMeasure (Q ∩ U) *
        (projectedBothZeroPMF L c hc).toOuterMeasure (Q ∩ B) ≤
      (projectedBothZeroPMF L c hc).toOuterMeasure Q *
        (projectedBothZeroPMF L c hc).toOuterMeasure (Q ∩ (U ∩ B)) := by
  exact pmf_outerMeasure_association_of_latticeEvent
    (projectedBothZeroPMF L c hc) Q U B hQ hU hB hlattice

/-- Pull a projected comparison back to the literal both-zero state space. -/
theorem zeroWindingPMF_open_association_of_projected_atomLattice
    (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) (Q U B : Set (ProjectedSignedState L))
    (Q₀ U₀ B₀ : Set (ZeroWindingState L))
    (hQ₀ : Q₀ = signedObservation ⁻¹' Q)
    (hU₀ : U₀ = signedObservation ⁻¹' U)
    (hB₀ : B₀ = signedObservation ⁻¹' B)
    (hQ : LatticeEvent Q) (hU : DecreasingEvent U) (hB : DecreasingEvent B)
    (hlattice : ∀ a ∈ Q, ∀ b ∈ Q,
      pmfRealWeight (projectedBothZeroPMF L c hc) a *
          pmfRealWeight (projectedBothZeroPMF L c hc) b ≤
        pmfRealWeight (projectedBothZeroPMF L c hc) (a ⊓ b) *
          pmfRealWeight (projectedBothZeroPMF L c hc) (a ⊔ b)) :
    (zeroWindingPMF L c hc).toOuterMeasure (Q₀ ∩ U₀) *
        (zeroWindingPMF L c hc).toOuterMeasure (Q₀ ∩ B₀) ≤
      (zeroWindingPMF L c hc).toOuterMeasure Q₀ *
        (zeroWindingPMF L c hc).toOuterMeasure (Q₀ ∩ (U₀ ∩ B₀)) := by
  have h := projectedBothZeroPMF_open_association_of_atomLattice
    L c hc Q U B hQ hU hB hlattice
  subst Q₀
  subst U₀
  subst B₀
  unfold projectedBothZeroPMF at h
  simpa only [PMF.toOuterMeasure_map_apply, Set.preimage_inter] using h

/-- The actual geometric (330) comparison.  `Q` is a positive open circuit,
`U` a negative open centre-surrounding annular circuit and `B` a negative
open boundary set.  Geometry supplies every order and preimage obligation;
only the displayed summed-atom inequality and positive denominators remain. -/
theorem zeroWindingPMF_openCircuit_step_330_of_atomLattice
    (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) (D : PolarDomain L) (seed : Lattice) (r R : ℕ)
    (γ : List Lattice) (S : Set (Vertex L))
    (hQ : 0 < (zeroWindingPMF L c hc).toOuterMeasure (positiveBoundaryPreimage γ))
    (hQB : 0 < (zeroWindingPMF L c hc).toOuterMeasure
      (positiveBoundaryPreimage γ ∩ negativeBoundaryPreimage S))
    (hlattice : ∀ a ∈ positiveOpenCircuitEvent γ, ∀ b ∈ positiveOpenCircuitEvent γ,
      pmfRealWeight (projectedBothZeroPMF L c hc) a *
          pmfRealWeight (projectedBothZeroPMF L c hc) b ≤
        pmfRealWeight (projectedBothZeroPMF L c hc) (a ⊓ b) *
          pmfRealWeight (projectedBothZeroPMF L c hc) (a ⊔ b)) :
    (zeroWindingPMF L c hc).toOuterMeasure
        (positiveBoundaryPreimage γ ∩ negativeCircuitPreimage D seed r R) /
      (zeroWindingPMF L c hc).toOuterMeasure (positiveBoundaryPreimage γ) ≤
    (zeroWindingPMF L c hc).toOuterMeasure
        ((positiveBoundaryPreimage γ ∩ negativeBoundaryPreimage S) ∩
          negativeCircuitPreimage D seed r R) /
      (zeroWindingPMF L c hc).toOuterMeasure
        (positiveBoundaryPreimage γ ∩ negativeBoundaryPreimage S) := by
  apply zeroWindingPMF_polar_step_330 c hc
    (negativeCircuitPreimage D seed r R) (positiveBoundaryPreimage γ)
    (negativeBoundaryPreimage S) hQ hQB
  exact zeroWindingPMF_open_association_of_projected_atomLattice L c hc
    (positiveOpenCircuitEvent γ) (negativeOpenSurroundingCircuitEvent D seed r R)
    (negativeOpenBoundaryEvent S) _ _ _ rfl rfl rfl
    (latticeEvent_positiveOpenCircuitEvent γ)
    (decreasing_negativeOpenSurroundingCircuitEvent D seed r R)
    (decreasing_negativeOpenBoundaryEvent S) hlattice

end

end SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit
