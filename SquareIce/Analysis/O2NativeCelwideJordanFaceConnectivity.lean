import SquareIce.Analysis.O2NativeCelwideTwoCircuitLocalization
import SquareIce.TorusLimit.ActualComponentPotentialValues
import SquareIce.TorusLimit.PolarGeometry
import SquareIce.TorusLimit.DKKLMIntermediateLevelGeometry

/-!
# Ordinary face connectivity on the two sides of a signed Jordan circuit

A signed circuit is allowed as part of either discrete carrier.  Away from its
support, a path on the inside carrier stays in the bounded Jordan interior;
a path on the outside carrier never enters that interior.  The circuit's even
vertices must be retained: deleting them would disconnect the ordinary face
lattice even for thin rectangles.  Odd side cells bridge every circuit
diagonal, and first hitting reroutes arbitrary lattice paths through the
resulting side-cell ring.  The outside result includes paths to faces outside
arbitrarily large centred boxes.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

open scoped BigOperators ENNReal ProbabilityTheory InnerProductSpace
open MeasureTheory Filter Set Classical

namespace SquareIce.Analysis.O2NativeCelwideTwoCircuit

open SquareIce Components InfiniteVolume TorusLimit
open SquareIce.TorusLimit.DKKLMAuxiliary
open ComponentBandBridge ComponentBandBridge.ComponentNormalized

noncomputable section

/-- The lattice carrier consisting of the bounded Jordan side and the circuit
itself. -/
def JordanInside {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) (z : Lattice) : Prop :=
  Pick.toReal z ∈ boundedComplementInterior (agreementCircuitPolygon C) ∨ z ∈ γ

/-- The complementary lattice carrier.  Circuit vertices belong to it because
they lie on the polygon boundary, not in its bounded complement interior. -/
def JordanOutside {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) (z : Lattice) : Prop :=
  Pick.toReal z ∉ boundedComplementInterior (agreementCircuitPolygon C)

/-- One ordinary step constrained to the inside carrier. -/
def JordanInsideStep {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) (u z : Lattice) : Prop :=
  Adjacent u z ∧ JordanInside C u ∧ JordanInside C z

/-- One ordinary step constrained to the outside carrier. -/
def JordanOutsideStep {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) (u z : Lattice) : Prop :=
  Adjacent u z ∧ JordanOutside C u ∧ JordanOutside C z

/-- Every vertex visited by a computable component face path, including both
endpoints. -/
def componentFacePathCarrier : {u z : Lattice} → ComponentFacePath u z → List Lattice
  | _, _, .refl u => [u]
  | _, _, .tail (w := w) p _ => w :: componentFacePathCarrier p

@[simp] theorem componentFacePathCarrier_refl (u : Lattice) :
    componentFacePathCarrier (ComponentFacePath.refl u) = [u] := by
  simp [componentFacePathCarrier]

@[simp] theorem componentFacePathCarrier_tail {u z w : Lattice}
    (p : ComponentFacePath u z) (hzw : Adjacent z w) :
    componentFacePathCarrier (p.tail hzw) = w :: componentFacePathCarrier p := by
  simp [componentFacePathCarrier]

/-- Retain a restricted propositional path as an actual computable path together
with the proof that every visited face satisfies the restriction. -/
theorem exists_componentFacePath_carrier_of_reflTransGen
    {S : Lattice → Prop} {u z : Lattice} (hu : S u)
    (hp : Relation.ReflTransGen (fun a b => Adjacent a b ∧ S a ∧ S b) u z) :
    ∃ p : ComponentFacePath u z, ∀ w ∈ componentFacePathCarrier p, S w := by
  induction hp with
  | refl =>
      refine ⟨ComponentFacePath.refl u, ?_⟩
      simpa using hu
  | @tail v w p hstep ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨q.tail hstep.1, ?_⟩
      intro a ha
      rw [componentFacePathCarrier_tail, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hstep.2.2
      · exact hq a ha

private lemma reflTransGen_symmetric {r : Lattice → Lattice → Prop}
    (hsymm : ∀ {u z}, r u z → r z u) {u z : Lattice}
    (hp : Relation.ReflTransGen r u z) : Relation.ReflTransGen r z u := by
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | @tail v w p hstep ih =>
      exact (Relation.ReflTransGen.refl.tail (hsymm hstep)).trans ih

private lemma insidePath_symm {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u z : Lattice}
    (hp : Relation.ReflTransGen (JordanInsideStep C) u z) :
    Relation.ReflTransGen (JordanInsideStep C) z u := by
  apply reflTransGen_symmetric _ hp
  rintro a b ⟨hab, ha, hb⟩
  exact ⟨adjacent_symm hab, hb, ha⟩

private lemma outsidePath_symm {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u z : Lattice}
    (hp : Relation.ReflTransGen (JordanOutsideStep C) u z) :
    Relation.ReflTransGen (JordanOutsideStep C) z u := by
  apply reflTransGen_symmetric _ hp
  rintro a b ⟨hab, ha, hb⟩
  exact ⟨adjacent_symm hab, hb, ha⟩

private lemma inside_of_insidePath {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    {C : SignedAgreementCircuit h κ γ} {u z : Lattice} (hu : JordanInside C u)
    (hp : Relation.ReflTransGen (JordanInsideStep C) u z) : JordanInside C z := by
  induction hp with
  | refl => exact hu
  | tail _ hstep _ => exact hstep.2.2

private lemma outside_of_outsidePath {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    {C : SignedAgreementCircuit h κ γ} {u z : Lattice} (hu : JordanOutside C u)
    (hp : Relation.ReflTransGen (JordanOutsideStep C) u z) : JordanOutside C z := by
  induction hp with
  | refl => exact hu
  | tail _ hstep _ => exact hstep.2.2

/-- Circuit support is boundary, hence belongs to the outside carrier. -/
theorem jordanOutside_of_mem_circuit {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {z : Lattice} (hz : z ∈ γ) :
    JordanOutside C z := by
  intro hi
  exact hi.1 (toReal_mem_agreementCircuitPolygon_boundary_of_mem C hz)

private lemma circuitDiagonal_mem {h : Lattice → ℤ} {γ : List Lattice}
    {u z : Lattice} (hd : CircuitDiagonal h γ u z) : u ∈ γ ∧ z ∈ γ := by
  rcases hd.2 with hp | hp
  · exact mem_of_consecutivePair hp
  · exact (mem_of_consecutivePair hp).symm

/-- An interior odd side cell gives an actual two-step ordinary bridge across
one circuit diagonal, without leaving the inside carrier. -/
theorem insidePath_two_of_circuitDiagonal {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u z : Lattice}
    (hd : CircuitDiagonal h γ u z) :
    Relation.ReflTransGen (JordanInsideStep C) u z := by
  obtain ⟨q, w, _hqodd, _hwodd, _hdiag, _hmid, huq, huw, hzq, hzw, hside⟩ :=
    oddSideCells_jordan_separated C hd
  obtain ⟨huγ, hzγ⟩ := circuitDiagonal_mem hd
  have hu : JordanInside C u := Or.inr huγ
  have hz : JordanInside C z := Or.inr hzγ
  rcases hside with ⟨hq, _hw⟩ | ⟨hw, _hq⟩
  · exact Relation.ReflTransGen.refl.tail
      ⟨huq, hu, Or.inl hq⟩ |>.tail ⟨adjacent_symm hzq, Or.inl hq, hz⟩
  · exact Relation.ReflTransGen.refl.tail
      ⟨huw, hu, Or.inl hw⟩ |>.tail ⟨adjacent_symm hzw, Or.inl hw, hz⟩

/-- The exterior odd side cell gives the corresponding two-step outside
bridge across the same diagonal. -/
theorem outsidePath_two_of_circuitDiagonal {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u z : Lattice}
    (hd : CircuitDiagonal h γ u z) :
    Relation.ReflTransGen (JordanOutsideStep C) u z := by
  obtain ⟨q, w, _hqodd, _hwodd, _hdiag, _hmid, huq, huw, hzq, hzw, hside⟩ :=
    oddSideCells_jordan_separated C hd
  obtain ⟨huγ, hzγ⟩ := circuitDiagonal_mem hd
  have hu : JordanOutside C u := jordanOutside_of_mem_circuit C huγ
  have hz : JordanOutside C z := jordanOutside_of_mem_circuit C hzγ
  rcases hside with ⟨_hq, hw⟩ | ⟨_hw, hq⟩
  · exact Relation.ReflTransGen.refl.tail
      ⟨huw, hu, hw⟩ |>.tail ⟨adjacent_symm hzw, hw, hz⟩
  · exact Relation.ReflTransGen.refl.tail
      ⟨huq, hu, hq⟩ |>.tail ⟨adjacent_symm hzq, hq, hz⟩

private lemma circuitDiagonal_getElem {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) (k : ℕ) (hk : k + 1 < γ.length) :
    CircuitDiagonal h γ γ[k] γ[k + 1] := by
  refine ⟨List.isChain_iff_getElem.mp C.path.2 k hk, Or.inl ?_⟩
  have hk0 : k < γ.length := by omega
  refine ⟨γ.take k, γ.drop (k + 2), ?_⟩
  calc
    γ = γ.take k ++ γ.drop k := (List.take_append_drop k γ).symm
    _ = γ.take k ++ γ[k] :: γ.drop (k + 1) := by rw [List.drop_eq_getElem_cons hk0]
    _ = γ.take k ++ γ[k] :: γ[k + 1] :: γ.drop (k + 2) := by
      rw [List.drop_eq_getElem_cons hk]

private lemma isChain_circuitDiagonal {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) : γ.IsChain (CircuitDiagonal h γ) :=
  List.isChain_iff_getElem.mpr (circuitDiagonal_getElem C)

private lemma circuit_ne_nil {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) : γ ≠ [] := by
  intro hnil
  subst γ
  have hlen := C.2.2.2
  simp at hlen

private lemma insidePath_head_of_mem_circuit {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {z : Lattice} (hz : z ∈ γ) :
    Relation.ReflTransGen (JordanInsideStep C) (γ.head (circuit_ne_nil C)) z := by
  refine List.IsChain.induction
    (fun a => Relation.ReflTransGen (JordanInsideStep C) (γ.head (circuit_ne_nil C)) a)
    γ (isChain_circuitDiagonal C) ?_ (fun _ => Relation.ReflTransGen.refl) z hz
  intro u v hd hp
  exact hp.trans (insidePath_two_of_circuitDiagonal C hd)

private lemma outsidePath_head_of_mem_circuit {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {z : Lattice} (hz : z ∈ γ) :
    Relation.ReflTransGen (JordanOutsideStep C) (γ.head (circuit_ne_nil C)) z := by
  refine List.IsChain.induction
    (fun a => Relation.ReflTransGen (JordanOutsideStep C) (γ.head (circuit_ne_nil C)) a)
    γ (isChain_circuitDiagonal C) ?_ (fun _ => Relation.ReflTransGen.refl) z hz
  intro u v hd hp
  exact hp.trans (outsidePath_two_of_circuitDiagonal C hd)

/-- All circuit vertices are joined by inside-carrier paths. -/
theorem insidePath_of_mem_circuit {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u z : Lattice} (hu : u ∈ γ) (hz : z ∈ γ) :
    Relation.ReflTransGen (JordanInsideStep C) u z :=
  (insidePath_symm C (insidePath_head_of_mem_circuit C hu)).trans
    (insidePath_head_of_mem_circuit C hz)

/-- All circuit vertices are joined by outside-carrier paths. -/
theorem outsidePath_of_mem_circuit {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u z : Lattice} (hu : u ∈ γ) (hz : z ∈ γ) :
    Relation.ReflTransGen (JordanOutsideStep C) u z :=
  (outsidePath_symm C (outsidePath_head_of_mem_circuit C hu)).trans
    (outsidePath_head_of_mem_circuit C hz)

private lemma insidePath_or_circuit_hit {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u z : Lattice} (hu : JordanInside C u)
    (hp : Relation.ReflTransGen Adjacent u z) :
    Relation.ReflTransGen (JordanInsideStep C) u z ∨
      ∃ t ∈ γ, Relation.ReflTransGen (JordanInsideStep C) u t := by
  induction hp with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail v w p hstep ih =>
      rcases ih with hp | ⟨t, ht, hp⟩
      · have hv := inside_of_insidePath hu hp
        by_cases hw : JordanInside C w
        · exact Or.inl (hp.tail ⟨hstep, hv, hw⟩)
        · by_cases hvγ : v ∈ γ
          · exact Or.inr ⟨v, hvγ, hp⟩
          · have hvInt : Pick.toReal v ∈
                boundedComplementInterior (agreementCircuitPolygon C) := hv.resolve_right hvγ
            have hwOut : Pick.toReal w ∉
                boundedComplementInterior (agreementCircuitPolygon C) := fun hwInt => hw (Or.inl hwInt)
            have hwγ := mem_circuit_of_adjacent_inside_outside C hstep hvInt hwOut
            exact Or.inr ⟨w, hwγ, hp.tail ⟨hstep, hv, Or.inr hwγ⟩⟩
      · exact Or.inr ⟨t, ht, hp⟩

private lemma outsidePath_or_circuit_hit {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u z : Lattice} (hu : JordanOutside C u)
    (hp : Relation.ReflTransGen Adjacent u z) :
    Relation.ReflTransGen (JordanOutsideStep C) u z ∨
      ∃ t ∈ γ, Relation.ReflTransGen (JordanOutsideStep C) u t := by
  induction hp with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail v w p hstep ih =>
      rcases ih with hp | ⟨t, ht, hp⟩
      · have hv := outside_of_outsidePath hu hp
        by_cases hw : JordanOutside C w
        · exact Or.inl (hp.tail ⟨hstep, hv, hw⟩)
        · have hwInt : Pick.toReal w ∈
              boundedComplementInterior (agreementCircuitPolygon C) := not_not.mp hw
          have hvγ := mem_circuit_of_adjacent_inside_outside C (adjacent_symm hstep) hwInt hv
          exact Or.inr ⟨v, hvγ, hp⟩
      · exact Or.inr ⟨t, ht, hp⟩

/-- The literal nearest-neighbour connectivity statement on the bounded
Jordan side, with every intermediate vertex retained in that same carrier. -/
theorem insidePath_of_jordanInside {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u z : Lattice}
    (hu : JordanInside C u) (hz : JordanInside C z) :
    Relation.ReflTransGen (JordanInsideStep C) u z := by
  rcases insidePath_or_circuit_hit C hu (facePath_to_actual u z) with hp | ⟨t, ht, hp⟩
  · exact hp
  · rcases insidePath_or_circuit_hit C hz (facePath_to_actual z u) with hq | ⟨s, hs, hq⟩
    · exact insidePath_symm C hq
    · exact hp.trans ((insidePath_of_mem_circuit C ht hs).trans (insidePath_symm C hq))

/-- The corresponding exterior connectivity statement. -/
theorem outsidePath_of_jordanOutside {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u z : Lattice}
    (hu : JordanOutside C u) (hz : JordanOutside C z) :
    Relation.ReflTransGen (JordanOutsideStep C) u z := by
  rcases outsidePath_or_circuit_hit C hu (facePath_to_actual u z) with hp | ⟨t, ht, hp⟩
  · exact hp
  · rcases outsidePath_or_circuit_hit C hz (facePath_to_actual z u) with hq | ⟨s, hs, hq⟩
    · exact outsidePath_symm C hq
    · exact hp.trans ((outsidePath_of_mem_circuit C ht hs).trans (outsidePath_symm C hq))

private lemma exists_rightmost_circuit_vertex {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) :
    ∃ t ∈ γ, ∀ z ∈ γ, z.1 ≤ t.1 := by
  have hne : γ.toFinset.Nonempty := (List.toFinset_nonempty_iff γ).mpr (circuit_ne_nil C)
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image γ.toFinset (fun z : Lattice => z.1) hne
  exact ⟨t, List.mem_toFinset.mp ht, fun z hz => hmax z (List.mem_toFinset.mpr hz)⟩

private lemma first_coord_le_of_mem_interior {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {right : ℤ}
    (hγ : ∀ w ∈ γ, w.1 ≤ right) {z : Lattice}
    (hz : Pick.toReal z ∈ boundedComplementInterior (agreementCircuitPolygon C)) :
    z.1 ≤ right := by
  letI : NeZero γ.dropLast.length := ⟨by
    simp only [List.length_dropLast, ne_eq]
    have := C.2.2.2
    omega⟩
  by_contra hn
  have hzero : (agreementCircuitPolygon C).winding (Pick.toReal z) = 0 := by
    apply Pick.winding_eq_zero_of_right
    intro i
    have hi := hγ _ (agreementCircuitPolygon_vert_mem' C i)
    change (((agreementCircuitPolygon C).vert i).1 : ℝ) < (z.1 : ℝ)
    exact_mod_cast (show ((agreementCircuitPolygon C).vert i).1 < z.1 by omega)
  exact ((mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon C)
    (agreementCircuitPolygon_isSimple C) (Pick.toReal z)).mp hz).2 hzero

private def eastPoint (t : Lattice) (n : ℕ) : Lattice := (t.1 + (n : ℤ), t.2)

private lemma outside_eastPoint {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {t : Lattice} (ht : t ∈ γ)
    (hmax : ∀ z ∈ γ, z.1 ≤ t.1) (n : ℕ) : JordanOutside C (eastPoint t n) := by
  by_cases hn : n = 0
  · subst n
    simpa [eastPoint] using jordanOutside_of_mem_circuit C ht
  · intro hi
    have hle := first_coord_le_of_mem_interior C hmax hi
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    simp only [eastPoint] at hle
    omega

private lemma outsidePath_east {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {t : Lattice} (ht : t ∈ γ)
    (hmax : ∀ z ∈ γ, z.1 ≤ t.1) (n : ℕ) :
    Relation.ReflTransGen (JordanOutsideStep C) t (eastPoint t n) := by
  induction n with
  | zero => simpa [eastPoint] using (Relation.ReflTransGen.refl :
      Relation.ReflTransGen (JordanOutsideStep C) t t)
  | succ n ih =>
      have hstep : Adjacent (eastPoint t n) (eastPoint t (n + 1)) := by
        left
        apply Prod.ext
        · simp [eastPoint, Nat.cast_add, Nat.cast_one]
          ring
        · simp [eastPoint]
      exact ih.tail ⟨hstep, outside_eastPoint C ht hmax n,
        outside_eastPoint C ht hmax (n + 1)⟩

/-- Exterior paths reach beyond every centred face box.  The endpoint and the
full avoiding propositional path are explicit. -/
theorem exists_outsidePath_beyond_centeredFaceBox
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u seed : Lattice}
    (hu : JordanOutside C u) (R : ℕ) :
    ∃ z, z ∉ centeredFaceBox seed R ∧
      Relation.ReflTransGen (JordanOutsideStep C) u z := by
  obtain ⟨t, ht, hmax⟩ := exists_rightmost_circuit_vertex C
  have htOut : JordanOutside C t := jordanOutside_of_mem_circuit C ht
  have hut : Relation.ReflTransGen (JordanOutsideStep C) u t := by
    rcases outsidePath_or_circuit_hit C hu (facePath_to_actual u t) with hp | ⟨s, hs, hp⟩
    · exact hp
    · exact hp.trans (outsidePath_of_mem_circuit C hs ht)
  let n := R + t.1.natAbs + seed.1.natAbs + 1
  let z := eastPoint t n
  have htAbs : 0 ≤ t.1 + (t.1.natAbs : ℤ) := by
    rcases le_total 0 t.1 with ht0 | ht0
    · rw [Int.natAbs_of_nonneg ht0]
      omega
    · have hAbs : (t.1.natAbs : ℤ) = -t.1 := by
        rw [← Int.natAbs_neg]
        exact Int.natAbs_of_nonneg (neg_nonneg.mpr ht0)
      omega
  have hsAbs : seed.1 ≤ (seed.1.natAbs : ℤ) := by
    rcases le_total 0 seed.1 with hs0 | hs0
    · rw [Int.natAbs_of_nonneg hs0]
    · have hAbs : (seed.1.natAbs : ℤ) = -seed.1 := by
        rw [← Int.natAbs_neg]
        exact Int.natAbs_of_nonneg (neg_nonneg.mpr hs0)
      omega
  have hdiff : (R : ℤ) < z.1 - seed.1 := by
    dsimp [z, n, eastPoint]
    omega
  refine ⟨z, ?_, hut.trans (outsidePath_east C ht hmax n)⟩
  rw [mem_centeredFaceBox]
  intro hz
  have hz' := hz.1.2
  omega

/-- Actual computable inside paths with all visited vertices in the exact
inside carrier. -/
theorem exists_componentFacePath_jordanInside
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u z : Lattice}
    (hu : JordanInside C u) (hz : JordanInside C z) :
    ∃ p : ComponentFacePath u z, ∀ w ∈ componentFacePathCarrier p, JordanInside C w :=
  exists_componentFacePath_carrier_of_reflTransGen hu (insidePath_of_jordanInside C hu hz)

/-- Actual computable outside paths between arbitrary exterior faces. -/
theorem exists_componentFacePath_jordanOutside
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u z : Lattice}
    (hu : JordanOutside C u) (hz : JordanOutside C z) :
    ∃ p : ComponentFacePath u z, ∀ w ∈ componentFacePathCarrier p, JordanOutside C w :=
  exists_componentFacePath_carrier_of_reflTransGen hu (outsidePath_of_jordanOutside C hu hz)

/-- Actual computable exterior-to-infinity paths with the exact required box
avoidance at their far endpoint and no intermediate entry into the interior. -/
theorem exists_componentFacePath_jordanOutside_beyond_centeredFaceBox
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u seed : Lattice}
    (hu : JordanOutside C u) (R : ℕ) :
    ∃ z, z ∉ centeredFaceBox seed R ∧
      ∃ p : ComponentFacePath u z,
        ∀ w ∈ componentFacePathCarrier p, JordanOutside C w := by
  obtain ⟨z, hz, hp⟩ := exists_outsidePath_beyond_centeredFaceBox C (seed := seed) hu R
  exact ⟨z, hz, exists_componentFacePath_carrier_of_reflTransGen hu hp⟩

end

end SquareIce.Analysis.O2NativeCelwideTwoCircuit
