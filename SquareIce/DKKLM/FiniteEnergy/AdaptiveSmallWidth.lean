import SquareIce.DKKLM.FiniteEnergy.SpinRaiseFiniteEnergy
import SquareIce.TorusLimit.E8GeometricCircuitComparison

set_option warningAsError true

/-!
# Adaptive prefix reveals for the small-width DKKLM step

A highest-path cell reveals both spins and signed edges. After fixing such a
cell, an exterior event can add further, possibly inhomogeneous, spin and edge
values. This file constructs the union of two compatible exact reveals and
identifies its event with their intersection. The existing spin-raising
comparison then applies to the actual reveal-conditioned projected E8 law,
with its positive normalizer unchanged in form.

The final estimate is a single-stage blocker bound. It retains the chosen
positive path, a separate negative history/exterior reveal, every spin in the
supplied below-path set, and the exact conditional kernel. It is not an
all-scale path-cell decomposition and does not construct a full exterior
conditional law on the plane.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory Set

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

namespace EvenSpinReveal

variable {L : ℕ} [NeZero L]

/-- Two exact reveals prescribe the same value wherever their supports meet. -/
structure Compatible (R Q : EvenSpinReveal L) : Prop where
  spin_agree : ∀ x, x ∈ R.spinSupport → x ∈ Q.spinSupport →
    R.spinValue x = Q.spinValue x
  edge_agree : ∀ q, q ∈ R.edgeSupport → q ∈ Q.edgeSupport →
    R.edgeValue q = Q.edgeValue q

/-- A common supported point proves compatibility on every overlap. -/
theorem compatible_of_mem_inter {R Q : EvenSpinReveal L} {s : SpinState L}
    (hs : s ∈ R.event ∩ Q.event) : Compatible R Q where
  spin_agree x hxR hxQ := by
    rw [← hs.1.1 x hxR, ← hs.2.1 x hxQ]
  edge_agree q hqR hqQ := by
    rw [← hs.1.2 q hqR, ← hs.2.2 q hqQ]

/-- The exact union of two compatible finite spin/edge reveals. Values from
`R` are used on the overlap; compatibility makes that choice immaterial. -/
noncomputable def merge (R Q : EvenSpinReveal L) (_h : Compatible R Q) :
    EvenSpinReveal L := by
  classical
  exact {
    spinSupport := R.spinSupport ∪ Q.spinSupport
    edgeSupport := R.edgeSupport ∪ Q.edgeSupport
    spinValue := fun x => if x ∈ R.spinSupport then R.spinValue x else Q.spinValue x
    edgeValue := fun q => if q ∈ R.edgeSupport then R.edgeValue q else Q.edgeValue q
    spin_even := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxR | hxQ
      · exact R.spin_even x hxR
      · exact Q.spin_even x hxQ
    endpoints_mem := by
      intro q hq
      rcases Finset.mem_union.mp hq with hqR | hqQ
      · exact ⟨Finset.mem_union_left _ (R.endpoints_mem q hqR).1,
          Finset.mem_union_left _ (R.endpoints_mem q hqR).2⟩
      · exact ⟨Finset.mem_union_right _ (Q.endpoints_mem q hqQ).1,
          Finset.mem_union_right _ (Q.endpoints_mem q hqQ).2⟩ }

@[simp] theorem merge_spinSupport (R Q : EvenSpinReveal L) (h : Compatible R Q) :
    (merge R Q h).spinSupport = R.spinSupport ∪ Q.spinSupport := rfl

@[simp] theorem merge_edgeSupport (R Q : EvenSpinReveal L) (h : Compatible R Q) :
    (merge R Q h).edgeSupport = R.edgeSupport ∪ Q.edgeSupport := rfl

/-- The merged reveal is exactly the intersection of the two conditioning
cells, including closed-edge and negative-spin information. -/
theorem merge_event (R Q : EvenSpinReveal L) (h : Compatible R Q) :
    (merge R Q h).event = R.event ∩ Q.event := by
  classical
  ext s
  constructor
  · intro hs
    have hsR : s ∈ R.event := by
      constructor
      · intro x hx
        have hm := hs.1 x (Finset.mem_union_left _ hx)
        simpa [merge, hx] using hm
      · intro q hq
        have hm := hs.2 q (Finset.mem_union_left _ hq)
        simpa [merge, hq] using hm
    refine ⟨hsR, ?_⟩
    constructor
    · intro x hx
      by_cases hxR : x ∈ R.spinSupport
      · have hm := hsR.1 x hxR
        rw [h.spin_agree x hxR hx] at hm
        exact hm
      · have hm := hs.1 x (Finset.mem_union_right _ hx)
        simpa [merge, hxR] using hm
    · intro q hq
      by_cases hqR : q ∈ R.edgeSupport
      · have hm := hsR.2 q hqR
        rw [h.edge_agree q hqR hq] at hm
        exact hm
      · have hm := hs.2 q (Finset.mem_union_right _ hq)
        simpa [merge, hqR] using hm
  · rintro ⟨hsR, hsQ⟩
    constructor
    · intro x hx
      rcases Finset.mem_union.mp hx with hxR | hxQ
      · simpa [merge, hxR] using hsR.1 x hxR
      · by_cases hxR : x ∈ R.spinSupport
        · have hleft := hsR.1 x hxR
          have hagree := h.spin_agree x hxR hxQ
          simpa [merge, hxR, ← hagree] using hleft
        · simpa [merge, hxR] using hsQ.1 x hxQ
    · intro q hq
      rcases Finset.mem_union.mp hq with hqR | hqQ
      · simpa [merge, hqR] using hsR.2 q hqR
      · by_cases hqR : q ∈ R.edgeSupport
        · have hleft := hsR.2 q hqR
          have hagree := h.edge_agree q hqR hqQ
          simpa [merge, hqR, ← hagree] using hleft
        · simpa [merge, hqR] using hsQ.2 q hqQ

end EvenSpinReveal

open GeometricPartialCircuit

namespace SignedOpenFiniteEnergy.AdaptiveSmallWidth

open SignedEdgeLaws ProjectedSignedLaw
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Fixed spins and open signed edges on an arbitrary even-face path prefix.
Unlike `positiveCircuitReveal`, no closing vertex or minimum length is imposed. -/
noncomputable def signedPathReveal (hL : Even L) (sign : Bool) {γ : List Lattice}
    (hγ : γ.Forall EvenFace) : EvenSpinReveal L := by
  classical
  exact {
    spinSupport := Finset.univ.filter fun v => ∃ u ∈ γ, vertexMod L u = v
    edgeSupport := Finset.univ.filter fun q => q ∈ circuitSquares γ
    spinValue := fun _ => sign
    edgeValue := fun _ => true
    spin_even := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := (Finset.mem_filter.mp hv).2
      exact (evenFace_vertexMod_iff hL (vertexMod_vertexRep L (vertexMod L u)).symm).mp
        (List.forall_iff_forall_mem.mp hγ u hu)
    endpoints_mem := by
      intro q hq
      obtain ⟨u, v, hp, he⟩ := (Finset.mem_filter.mp hq).2
      have hum : u ∈ γ := hp.elim (fun h => (mem_of_consecutivePair h).1)
        (fun h => (mem_of_consecutivePair h).2)
      have hvm : v ∈ γ := hp.elim (fun h => (mem_of_consecutivePair h).2)
        (fun h => (mem_of_consecutivePair h).1)
      rcases he with he | he
      · rw [he]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hum, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvm, rfl⟩⟩
      · rw [he]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvm, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hum, rfl⟩⟩ }

@[simp] theorem mem_signedPathReveal_spinSupport (hL : Even L) (sign : Bool)
    {γ : List Lattice} (hγ : γ.Forall EvenFace) (v : Vertex L) :
    v ∈ (signedPathReveal hL sign hγ).spinSupport ↔
      ∃ u ∈ γ, vertexMod L u = v := by
  classical
  simp [signedPathReveal]

@[simp] theorem mem_signedPathReveal_edgeSupport (hL : Even L) (sign : Bool)
    {γ : List Lattice} (hγ : γ.Forall EvenFace) (q : Vertex L) :
    q ∈ (signedPathReveal hL sign hγ).edgeSupport ↔ q ∈ circuitSquares γ := by
  classical
  simp [signedPathReveal]

/-- The only oriented consecutive pair in a two-vertex list. -/
theorem consecutivePair_two {a b u v : Lattice} :
    ConsecutivePair [a, b] u v ↔ u = a ∧ v = b := by
  constructor
  · rintro ⟨pre, post, hlist⟩
    have hlen := congrArg List.length hlist
    have hpre : pre.length = 0 := by
      simp only [List.length_cons, List.length_append, List.length_nil] at hlen
      omega
    rw [List.length_eq_zero_iff] at hpre
    subst pre
    simp only [List.nil_append, List.cons.injEq, List.nil_eq] at hlist
    exact ⟨hlist.1.symm, hlist.2.1.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨[], [], rfl⟩

/-- Restrict an actual raw open circuit to a certified path prefix. The raw
auxiliary open edges are retained; the projected signed Ising fields are not
used as a substitute for them. -/
theorem mem_signedPathReveal_of_actualOpenObservationCircuit (hL : Even L)
    {a : ZeroWindingState L} {sign : Bool} {Γ γ : List Lattice}
    (hΓ : actualOpenObservationCircuit a sign Γ) (hγ : γ.Forall EvenFace)
    (hsub : ∀ u ∈ γ, u ∈ Γ)
    (hpairs : ∀ u v, ConsecutivePair γ u v ∨ ConsecutivePair γ v u →
      ConsecutivePair Γ u v ∨ ConsecutivePair Γ v u) :
    toSpinState (includeZeroWinding a) ∈ (signedPathReveal hL sign hγ).event := by
  classical
  have hspin (u : Lattice) (hu : u ∈ γ) :
      actualNormalizedSpin a (vertexMod L u) =
        torusSpin (includeZeroWinding a).1 (vertexMod L u) := by
    have he := List.forall_iff_forall_mem.mp hγ u hu
    have hev := (evenFace_vertexMod_iff hL
      (vertexMod_vertexRep L (vertexMod L u)).symm).mp he
    simp [actualNormalizedSpin, toSpinState, evenSpinRepresentative, hev]
  constructor
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := (mem_signedPathReveal_spinSupport hL sign hγ v).mp hv
    exact (hspin u hu).symm.trans (hΓ.2.1 u (hsub u hu))
  · intro q hq
    obtain ⟨u, v, hp, he⟩ := (mem_signedPathReveal_edgeSupport hL sign hγ q).mp hq
    have ho := hΓ.2.2.2 u v q (hpairs u v hp) he
    change decide (q ∈ spinSignedOpenEdges
      (torusSpin (includeZeroWinding a).1) a.2 sign) = true at ho
    exact decide_eq_true (Finset.mem_filter.mp (of_decide_eq_true ho)).1

/-- The literal open path on the signed E8 projection. The second field is
`ω⁺`; the third is `ω⁻` (stored in the dual order, without changing its value). -/
def signedOpenPathEvent (sign : Bool) (γ : List Lattice) : Set (TorusSignedState L) :=
  {z | (∀ u ∈ γ, z.1 (vertexMod L u) = sign) ∧
    ∀ q ∈ circuitSquares γ, if sign then z.2.1 q = true else z.2.2 q = true}

/-- A finite catalogue of signed open paths, retaining every path's spins and
open edges. This is a union of exact path events, not a supremum of probabilities. -/
def signedOpenPathFamilyEvent (sign : Bool) (Γ : List (List Lattice)) :
    Set (TorusSignedState L) :=
  {z | ∃ γ ∈ Γ, z ∈ signedOpenPathEvent sign γ}

/-- An all-plus below-path set meets no negative open path which has a vertex
in that set. Only the spins are needed for disjointness; all open edges of
the negative path remain in its event. -/
theorem disjoint_positiveSetEvent_signedOpenPathEvent (S : Finset (Vertex L))
    {γ : List Lattice} {u : Lattice} (hu : u ∈ γ) (huS : vertexMod L u ∈ S) :
    Disjoint (signedPositiveSetEvent S) (signedOpenPathEvent false γ) := by
  apply Set.disjoint_left.mpr
  intro z hzpos hzneg
  have hp : z.1 (vertexMod L u) = true := hzpos (vertexMod L u) huS
  have hn := hzneg.1 u hu
  rw [hp] at hn
  exact Bool.noConfusion hn

/-- The all-plus set is disjoint from an entire finite next-path catalogue
when every listed path has a certified vertex in that set. -/
theorem disjoint_positiveSetEvent_signedOpenPathFamilyEvent (S : Finset (Vertex L))
    (Γ : List (List Lattice))
    (hΓ : ∀ γ ∈ Γ, ∃ u, u ∈ γ ∧ vertexMod L u ∈ S) :
    Disjoint (signedPositiveSetEvent S) (signedOpenPathFamilyEvent false Γ) := by
  apply Set.disjoint_left.mpr
  rintro z hz ⟨γ, hγ, hzγ⟩
  obtain ⟨u, hu, huS⟩ := hΓ γ hγ
  exact Set.disjoint_left.mp
    (disjoint_positiveSetEvent_signedOpenPathEvent S hu huS) hz hzγ

/-- Exact identification of intersection conditioning with the merged-reveal
conditioned projected E8 law. No auxiliary or uniformizing law is introduced. -/
theorem map_filter_inter_eq_normalizedProjected_merge
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R Q : EvenSpinReveal L) (hRQ : EvenSpinReveal.Compatible R Q)
    (h : ∃ s ∈ R.event ∩ Q.event, s ∈ (spinPMF L c hc).support) :
    ((spinPMF L c hc).filter (R.event ∩ Q.event) h).map toSignedState =
      normalizedProjectedTorusSignedPMF L hL c hc (R.merge Q hRQ) (by
        simpa only [EvenSpinReveal.merge_event] using h) := by
  have hm := map_filter_reveal_eq_normalizedProjectedTorusSignedPMF
    L hL c hc (R.merge Q hRQ) (by
      simpa only [EvenSpinReveal.merge_event] using h)
  simpa only [EvenSpinReveal.merge_event] using hm

/-- **Single-stage small-width finite energy after an adaptive path prefix and
an additional exact exterior reveal.** `S` is retained in full; in the client
it is the whole even-spin below-prefix region. -/
theorem inv_mul_le_map_filter_inter_measureReal_positiveSetEvent
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R Q : EvenSpinReveal L) (hRQ : EvenSpinReveal.Compatible R Q)
    (h : ∃ s ∈ R.event ∩ Q.event, s ∈ (spinPMF L c hc).support)
    (S : Finset (Vertex L))
    (hSR : ∀ x ∈ S, x ∉ R.spinSupport) (hSQ : ∀ x ∈ S, x ∉ Q.spinSupport)
    (hSE : ∀ x ∈ S, EvenFace (vertexRep L x)) :
    ((32 * (c : ℝ) ^ 4) ^ S.card)⁻¹ ≤
      (((spinPMF L c hc).filter (R.event ∩ Q.event) h).map
        toSignedState).toMeasure.real (signedPositiveSetEvent S) := by
  rw [map_filter_inter_eq_normalizedProjected_merge hL c hc R Q hRQ h]
  apply inv_mul_le_normalizedProjected_measureReal_positiveSetEvent
    hL c hc (R.merge Q hRQ) _ S
  · intro x hx
    simp only [EvenSpinReveal.merge_spinSupport, Finset.mem_union, not_or]
    exact ⟨hSR x hx, hSQ x hx⟩
  · exact hSE

/-- Universal disjoint-blocker step toward (332). The lower bound is measured
against the same normalized kernel; no denominator is set to one by convention. -/
theorem measureReal_le_one_sub_of_disjoint_of_lower
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A N : Set Ω} {δ : ℝ} (hN : MeasurableSet N) (hdis : Disjoint A N)
    (hδ : δ ≤ μ.real A) : μ.real N ≤ 1 - δ := by
  have hsum : μ.real A + μ.real N = μ.real (A ∪ N) := by
    rw [measureReal_union hdis hN]
  have hle : μ.real (A ∪ N) ≤ 1 := by
    calc
      μ.real (A ∪ N) ≤ μ.real Set.univ :=
        measureReal_mono (μ := μ) (Set.subset_univ (A ∪ N))
      _ = 1 := by simp
  linarith

/-- The one-pair conditional decrement for every proposed negative next path
which enters the all-plus below-path set. -/
theorem map_filter_inter_negativePath_le_one_sub_inv
    [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R Q : EvenSpinReveal L) (hRQ : EvenSpinReveal.Compatible R Q)
    (h : ∃ s ∈ R.event ∩ Q.event, s ∈ (spinPMF L c hc).support)
    (S : Finset (Vertex L))
    (hSR : ∀ x ∈ S, x ∉ R.spinSupport) (hSQ : ∀ x ∈ S, x ∉ Q.spinSupport)
    (hSE : ∀ x ∈ S, EvenFace (vertexRep L x))
    {γ : List Lattice} {u : Lattice} (hu : u ∈ γ) (huS : vertexMod L u ∈ S) :
    (((spinPMF L c hc).filter (R.event ∩ Q.event) h).map
      toSignedState).toMeasure.real (signedOpenPathEvent false γ) ≤
        1 - ((32 * (c : ℝ) ^ 4) ^ S.card)⁻¹ := by
  apply measureReal_le_one_sub_of_disjoint_of_lower
    _ (Set.toFinite _).measurableSet
    (disjoint_positiveSetEvent_signedOpenPathEvent S hu huS)
  exact inv_mul_le_map_filter_inter_measureReal_positiveSetEvent
    hL c hc R Q hRQ h S hSR hSQ hSE

/-- The same conditional decrement for the union of any finite catalogue of
negative next paths entering the below-path set. -/
theorem map_filter_inter_negativePathFamily_le_one_sub_inv
    [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R Q : EvenSpinReveal L) (hRQ : EvenSpinReveal.Compatible R Q)
    (h : ∃ s ∈ R.event ∩ Q.event, s ∈ (spinPMF L c hc).support)
    (S : Finset (Vertex L))
    (hSR : ∀ x ∈ S, x ∉ R.spinSupport) (hSQ : ∀ x ∈ S, x ∉ Q.spinSupport)
    (hSE : ∀ x ∈ S, EvenFace (vertexRep L x))
    (Γ : List (List Lattice))
    (hΓ : ∀ γ ∈ Γ, ∃ u, u ∈ γ ∧ vertexMod L u ∈ S) :
    (((spinPMF L c hc).filter (R.event ∩ Q.event) h).map
      toSignedState).toMeasure.real (signedOpenPathFamilyEvent false Γ) ≤
        1 - ((32 * (c : ℝ) ^ 4) ^ S.card)⁻¹ := by
  apply measureReal_le_one_sub_of_disjoint_of_lower
    _ (Set.toFinite _).measurableSet
    (disjoint_positiveSetEvent_signedOpenPathFamilyEvent S Γ hΓ)
  exact inv_mul_le_map_filter_inter_measureReal_positiveSetEvent
    hL c hc R Q hRQ h S hSR hSQ hSE

end

end SignedOpenFiniteEnergy.AdaptiveSmallWidth

end SquareIce.TorusLimit.DKKLMAuxiliary
