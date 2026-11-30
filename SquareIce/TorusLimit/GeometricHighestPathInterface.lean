import SquareIce.TorusLimit.E8GeometricCircuitComparison
import SquareIce.TorusLimit.HighestOrderedExploration

/-!
# Fixed-path support for a geometric highest-crossing exploration

This module contains only deterministic path/edge facts.  It does not choose a
highest crossing, construct a polar domain, or assert a probability estimate.
-/

open scoped ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope

open InfiniteVolume DKKLMPolarExplored ProjectedSignedLaw
open SquareIce.OrderedRectangleCrossings

variable {L : ℕ} [NeZero L]

private theorem mem_of_pair {γ : List Lattice} {u v : Lattice}
    (h : ConsecutivePair γ u v ∨ ConsecutivePair γ v u) : u ∈ γ ∧ v ∈ γ :=
  h.elim mem_of_consecutivePair (fun h => (mem_of_consecutivePair h).symm)

private theorem consecutivePair_getElem_succ (γ : List Lattice) {i : ℕ}
    (hi : i + 1 < γ.length) : ConsecutivePair γ γ[i] γ[i + 1] := by
  have hi0 : i < γ.length := by omega
  refine ⟨γ.take i, γ.drop (i + 2), ?_⟩
  calc
    γ = γ.take i ++ γ.drop i := (List.take_append_drop i γ).symm
    _ = γ.take i ++ γ[i] :: γ.drop (i + 1) := by rw [List.drop_eq_getElem_cons hi0]
    _ = γ.take i ++ γ[i] :: γ[i + 1] :: γ.drop (i + 2) := by rw [List.drop_eq_getElem_cons hi]

/-- Every vertex of a list with at least two entries is incident to a
consecutive pair. -/
theorem exists_consecutivePair_of_mem_of_one_lt_length {γ : List Lattice}
    (hγ : 1 < γ.length) {z : Lattice} (hz : z ∈ γ) :
    ∃ u v : Lattice, (ConsecutivePair γ u v ∨ ConsecutivePair γ v u) ∧
      (z = u ∨ z = v) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  by_cases hsucc : i + 1 < γ.length
  · exact ⟨γ[i], γ[i + 1], Or.inl (consecutivePair_getElem_succ γ hsucc), Or.inl rfl⟩
  · have hipos : 0 < i := by omega
    have hpred : i - 1 + 1 = i := Nat.sub_add_cancel hipos
    have hprev : i - 1 + 1 < γ.length := by omega
    refine ⟨γ[i - 1], γ[i], Or.inl ?_, Or.inr rfl⟩
    simpa only [hpred] using consecutivePair_getElem_succ γ hprev

/-- On the canonical square-ice auxiliary state, every signed agreement
diagonal indexes an open edge with the same sign. -/
theorem actualSignedOpen_of_agreementDiagonal (hL : Even L)
    (a : ZeroWindingState L) (s : Bool) {u v : Lattice}
    (huv : AgreementDiagonal (twoGaugeHeight a.1) u v)
    (hs : evenSpin (twoGaugeHeight a.1) u = observationSign s)
    (hB : a.2 = evenAgreements a.1.1.1) {q : Vertex L}
    (hq : ObservationEdge q u v) : actualSignedOpen a s q = true := by
  classical
  have hsu := torusSpin_includeZeroWinding_eq_of_evenSpin hL a s u huv.2.1 hs
  have hsv := torusSpin_includeZeroWinding_eq_of_evenSpin hL a s v
    (evenFace_of_diagonal huv.1 huv.2.1) (huv.2.2.symm.trans hs)
  change decide (q ∈ spinSignedOpenEdges (toSpinState (includeZeroWinding a)).1 a.2 s) = true
  apply decide_eq_true
  apply Finset.mem_filter.mpr
  refine ⟨?_, ?_⟩
  · rw [hB]
    apply (mem_evenAgreements_iff_torusSpin hL (includeZeroWinding a).1 q).mpr
    change torusSpin (includeZeroWinding a).1 (spinEvenEndpoints L q).1 =
      torusSpin (includeZeroWinding a).1 (spinEvenEndpoints L q).2
    rcases hq with hq | hq
    · rw [hq, hsu, hsv]
    · rw [hq, hsv, hsu]
  · rcases hq with hq | hq
    · simpa only [hq, toSpinState] using And.intro hsu hsv
    · simpa only [hq, toSpinState] using And.intro hsv hsu

/-- Every square indexing a consecutive diagonal of a signed agreement path
is open in the canonical square-ice auxiliary state. -/
theorem actualSignedOpen_of_mem_circuitSquares (hL : Even L)
    (a : ZeroWindingState L) (s : Bool) {γ : List Lattice}
    (hp : SignedAgreementPath (twoGaugeHeight a.1) (observationSign s) γ)
    (hB : a.2 = evenAgreements a.1.1.1) {q : Vertex L}
    (hq : q ∈ circuitSquares γ) : actualSignedOpen a s q = true := by
  obtain ⟨u, v, hpair, hq⟩ := hq
  obtain ⟨hu, hv⟩ := mem_of_pair hpair
  have huv : AgreementDiagonal (twoGaugeHeight a.1) u v := hpair.elim
    (fun h => isChain_relation_of_consecutivePair hp.2 h)
    (fun h => agreementDiagonal_symm (isChain_relation_of_consecutivePair hp.2 h))
  exact actualSignedOpen_of_agreementDiagonal hL a s huv
    ((List.forall_iff_forall_mem.mp hp.1 u hu).2) hB hq

/-- In particular, all square indices prescribed by a signed path belong to
the actual auxiliary open set at square ice. -/
theorem mem_aux_of_mem_circuitSquares (hL : Even L)
    (a : ZeroWindingState L) (s : Bool) {γ : List Lattice}
    (hp : SignedAgreementPath (twoGaugeHeight a.1) (observationSign s) γ)
    (hB : a.2 = evenAgreements a.1.1.1) {q : Vertex L}
    (hq : q ∈ circuitSquares γ) : q ∈ a.2 := by
  have h := actualSignedOpen_of_mem_circuitSquares hL a s hp hB hq
  change decide (q ∈ spinSignedOpenEdges (toSpinState (includeZeroWinding a)).1 a.2 s) = true at h
  exact (Finset.mem_filter.mp (of_decide_eq_true h)).1

/-- A signed agreement path together with its prescribed auxiliary open
edges.  There is no closed-circuit condition on the list. -/
def OpenSignedAgreementPath (a : ZeroWindingState L) (s : Bool) (γ : List Lattice) : Prop :=
  SignedAgreementPath (twoGaugeHeight a.1) (observationSign s) γ ∧
    ∀ q ∈ circuitSquares γ, q ∈ a.2

/-- At square ice, prescribing the auxiliary path edges adds nothing to an
actual signed agreement path. -/
theorem openSignedAgreementPath_iff_signed (hL : Even L)
    (a : ZeroWindingState L) (s : Bool) (γ : List Lattice)
    (hB : a.2 = evenAgreements a.1.1.1) :
    OpenSignedAgreementPath a s γ ↔
      SignedAgreementPath (twoGaugeHeight a.1) (observationSign s) γ := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro q hq
  exact mem_aux_of_mem_circuitSquares hL a s h hB hq

/-- The event of a fixed signed path with every auxiliary path edge open. -/
def openSignedAgreementPathEvent (s : Bool) (γ : List Lattice) : Set (ZeroWindingState L) :=
  {a | OpenSignedAgreementPath a s γ}

/-- Equality on a polar exterior fixes both the signed path and all of its
prescribed auxiliary edges. -/
theorem openSignedAgreementPath_congr_of_sameExterior
    {D : PolarDomain L} {a b : ZeroWindingState L} {s : Bool} {γ : List Lattice}
    (hh : ∀ z, ¬ D.Inside z → twoGaugeHeight a.1 z = twoGaugeHeight b.1 z)
    (he : ∀ q, ¬ D.InsideSquare q → (q ∈ a.2 ↔ q ∈ b.2))
    (hsupp : ExteriorObservationCircuitSupport D γ) :
    OpenSignedAgreementPath a s γ ↔ OpenSignedAgreementPath b s γ := by
  have hspin : ∀ z ∈ γ, twoGaugeHeight a.1 z = twoGaugeHeight b.1 z :=
    fun z hz => hh z (hsupp.1 z hz)
  have hsigned : SignedAgreementPath (twoGaugeHeight a.1) (observationSign s) γ ↔
      SignedAgreementPath (twoGaugeHeight b.1) (observationSign s) γ :=
    ⟨highestStart_signedAgreementPath_congr hspin,
      highestStart_signedAgreementPath_congr (fun z hz => (hspin z hz).symm)⟩
  have hedge : (∀ q ∈ circuitSquares γ, q ∈ a.2) ↔
      ∀ q ∈ circuitSquares γ, q ∈ b.2 := by
    constructor <;> intro h q hq
    · obtain ⟨u, v, hpair, hobs⟩ := hq
      exact (he q (hsupp.2 u v q hpair hobs)).mp (h q ⟨u, v, hpair, hobs⟩)
    · obtain ⟨u, v, hpair, hobs⟩ := hq
      exact (he q (hsupp.2 u v q hpair hobs)).mpr (h q ⟨u, v, hpair, hobs⟩)
  exact and_congr hsigned hedge

/-- The fixed signed-path/open-edge reveal is an actual exterior event when
its vertices and square indices have exterior support. -/
theorem isPolarExteriorEvent_openSignedAgreementPathEvent
    (D : PolarDomain L) (s : Bool) (γ : List Lattice)
    (hsupp : ExteriorObservationCircuitSupport D γ) :
    IsPolarExteriorEvent D (openSignedAgreementPathEvent s γ) := by
  intro a b hh he
  exact openSignedAgreementPath_congr_of_sameExterior hh he hsupp

/-- An actual crossing at positive width has at least two path vertices. -/
theorem one_lt_length_of_hasPathCrossingAtStartIndex
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} (hn : 0 < n) {d : Fin 4}
    {sign : ℤ} {i : ℕ} {γ : List Lattice}
    (hp : HasPathCrossingAtStartIndex h x n d sign i γ) : 1 < γ.length := by
  obtain ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hi⟩ := hp
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  cases γ with
  | nil => simp at hhead
  | cons a tail =>
    cases tail with
    | nil =>
      simp at hhead hlast
      subst z
      subst w
      omega
    | cons b rest => simp only [List.length_cons]; omega

/-- Avoiding the endpoints of all prescribed path squares rules out sharing
either endpoint of any actual path diagonal. -/
theorem not_shared_edge_vertex_of_avoids_circuitSquares
    (hL : Even L) {γ δ : List Lattice}
    (hchain : γ.IsChain DiagonalAdjacent) (heven : γ.Forall EvenFace)
    {u v z : Lattice} (hpair : ConsecutivePair γ u v ∨ ConsecutivePair γ v u)
    (hzuv : z = u ∨ z = v) (hzδ : z ∈ δ)
    (hav : ∀ q ∈ circuitSquares γ, ∀ w ∈ δ,
      vertexMod L w ≠ (spinEvenEndpoints L q).1 ∧
        vertexMod L w ≠ (spinEvenEndpoints L q).2) : False := by
  obtain ⟨hu, -⟩ := mem_of_pair hpair
  have hd : DiagonalAdjacent u v := hpair.elim
    (fun h => isChain_relation_of_consecutivePair hchain h)
    (fun h => diagonalAdjacent_symm (isChain_relation_of_consecutivePair hchain h))
  obtain ⟨q, hq⟩ := exists_observationEdge_of_diagonalAdjacent hL
    (List.forall_iff_forall_mem.mp heven u hu) hd
  have hn := hav q ⟨u, v, hpair, hq⟩ z hzδ
  rcases hq with hq | hq <;> rcases hzuv with rfl | rfl
  · exact hn.1 (congrArg Prod.fst hq).symm
  · exact hn.2 (congrArg Prod.snd hq).symm
  · exact hn.2 (congrArg Prod.snd hq).symm
  · exact hn.1 (congrArg Prod.fst hq).symm

/-- The support of the actual square-ice law contains no auxiliary-edge
choice: a charged state has exactly all even agreements open. -/
theorem aux_eq_evenAgreements_of_mem_support [Nonempty (ZeroWindingEnvironment L)]
    {a : ZeroWindingState L} (ha : a ∈ (zeroWindingPMF L 1 le_rfl).support) :
    a.2 = evenAgreements a.1.1.1 := by
  by_contra h
  exact ((PMF.mem_support_iff _ _).mp ha) (by simp [zeroWindingPMF_one_apply, h])

/-- Path-square openness directly on the support of the actual square-ice
auxiliary law. -/
theorem actualSignedOpen_of_mem_circuitSquares_of_mem_support
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L)
    {a : ZeroWindingState L} (ha : a ∈ (zeroWindingPMF L 1 le_rfl).support)
    (s : Bool) {γ : List Lattice}
    (hp : SignedAgreementPath (twoGaugeHeight a.1) (observationSign s) γ)
    {q : Vertex L} (hq : q ∈ circuitSquares γ) : actualSignedOpen a s q = true :=
  actualSignedOpen_of_mem_circuitSquares hL a s hp
    (aux_eq_evenAgreements_of_mem_support ha) hq

/-- The signed path and its open-edge reveal coincide on every charged
square-ice state. -/
theorem openSignedAgreementPath_iff_signed_of_mem_support
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L)
    {a : ZeroWindingState L} (ha : a ∈ (zeroWindingPMF L 1 le_rfl).support)
    (s : Bool) (γ : List Lattice) :
    OpenSignedAgreementPath a s γ ↔
      SignedAgreementPath (twoGaugeHeight a.1) (observationSign s) γ :=
  openSignedAgreementPath_iff_signed hL a s γ (aux_eq_evenAgreements_of_mem_support ha)

/-- If every vertex of `γ` is incident to one of its diagonals, avoiding the
endpoints of all prescribed path squares makes the whole paths disjoint. -/
theorem disjoint_of_avoids_circuitSquares
    (hL : Even L) {γ δ : List Lattice}
    (hchain : γ.IsChain DiagonalAdjacent) (heven : γ.Forall EvenFace)
    (hinc : ∀ z ∈ γ, ∃ u v : Lattice,
      (ConsecutivePair γ u v ∨ ConsecutivePair γ v u) ∧ (z = u ∨ z = v))
    (hav : ∀ q ∈ circuitSquares γ, ∀ w ∈ δ,
      vertexMod L w ≠ (spinEvenEndpoints L q).1 ∧
        vertexMod L w ≠ (spinEvenEndpoints L q).2) : γ.Disjoint δ := by
  rw [List.disjoint_left]
  intro z hzγ hzδ
  obtain ⟨u, v, hpair, hzuv⟩ := hinc z hzγ
  exact not_shared_edge_vertex_of_avoids_circuitSquares hL hchain heven
    hpair hzuv hzδ hav

/-- For any path with at least two vertices, avoiding the prescribed square
endpoints makes the whole paths disjoint. -/
theorem disjoint_of_avoids_circuitSquares_of_one_lt_length
    (hL : Even L) {γ δ : List Lattice}
    (hchain : γ.IsChain DiagonalAdjacent) (heven : γ.Forall EvenFace)
    (hγ : 1 < γ.length)
    (hav : ∀ q ∈ circuitSquares γ, ∀ w ∈ δ,
      vertexMod L w ≠ (spinEvenEndpoints L q).1 ∧
        vertexMod L w ≠ (spinEvenEndpoints L q).2) : γ.Disjoint δ :=
  disjoint_of_avoids_circuitSquares hL hchain heven
    (fun _ hz => exists_consecutivePair_of_mem_of_one_lt_length hγ hz) hav

/-- On an actual crossing at positive width, endpoint avoidance gives the
stronger vertex-disjointness conclusion. -/
theorem disjoint_of_avoids_circuitSquares_of_hasPathCrossingAtStartIndex
    (hL : Even L) {h : Lattice → ℤ} {x : Lattice} {n : ℕ} (hn : 0 < n)
    {d : Fin 4} {sign : ℤ} {i : ℕ} {γ δ : List Lattice}
    (hp : HasPathCrossingAtStartIndex h x n d sign i γ)
    (hav : ∀ q ∈ circuitSquares γ, ∀ w ∈ δ,
      vertexMod L w ≠ (spinEvenEndpoints L q).1 ∧
        vertexMod L w ≠ (spinEvenEndpoints L q).2) : γ.Disjoint δ := by
  obtain ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hi⟩ := hp
  have hchain : γ.IsChain DiagonalAdjacent := hsigned.2.imp fun _ _ huv => huv.1
  have heven : γ.Forall EvenFace := hsigned.1.imp fun _ hu => hu.1
  have hlen := one_lt_length_of_hasPathCrossingAtStartIndex hn
    (show HasPathCrossingAtStartIndex h x n d sign i γ from ⟨z,
      ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hi⟩)
  exact disjoint_of_avoids_circuitSquares_of_one_lt_length hL hchain heven hlen hav

end SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope
