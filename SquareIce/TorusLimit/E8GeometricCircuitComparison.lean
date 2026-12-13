import SquareIce.TorusLimit.E8WindowCircuitComparison
import SquareIce.TorusLimit.GeometricPartialCircuitEvents

set_option warningAsError true

/-!
# The open annular circuit comparison with both windings zero

We compare the actual centre-surrounding negative open circuit event with
and without forcing negative open boundary edges, under a homogeneous
positive boundary and with both winding constraints.
-/

open scoped ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit

open InfiniteVolume ProjectedSignedLaw Lemma18_5Transport SquareIce.PartialCircuitBlocking DKKLMPolarExplored

variable {L : ℕ} [NeZero L]

/-- A square with an interior even endpoint has both odd endpoints
in the interior. -/
theorem insideSquare_of_inside_evenEndpoint {D : PolarDomain L} {q : Vertex L}
    (hq : (spinEvenEndpoints L q).1 ∈ D.interior ∨ (spinEvenEndpoints L q).2 ∈ D.interior) :
    D.InsideSquare q := by
  classical
  let z := vertexRep L q
  have hdiag := oddDiagonal_adjacent_evenDiagonal z
  have ho := oddFace_oddDiagonal z
  rcases hq with h₁ | h₂
  · exact ⟨not_not.mp (fun h => outside_of_adjacent_odd hdiag.1.1 ho.1 h h₁),
      not_not.mp (fun h => outside_of_adjacent_odd hdiag.2.1 ho.2 h h₁)⟩
  · exact ⟨not_not.mp (fun h => outside_of_adjacent_odd hdiag.1.2 ho.1 h h₂),
      not_not.mp (fun h => outside_of_adjacent_odd hdiag.2.2 ho.2 h h₂)⟩

/-- Once the vertices of a circuit lie in the interior, each square
indexing a circuit edge lies there too. -/
theorem interiorObservationCircuitSupport_iff_inside {D : PolarDomain L} {γ : List Lattice} :
    InteriorObservationCircuitSupport D γ ↔ ∀ z ∈ γ, D.Inside z := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro u v q hp hq
  have hu := hp.elim (fun h => (mem_of_consecutivePair h).1) (fun h => (mem_of_consecutivePair h).2)
  apply insideSquare_of_inside_evenEndpoint
  rcases hq with hq | hq
  · exact Or.inl ((congrArg Prod.fst hq).symm ▸ h u hu)
  · exact Or.inr ((congrArg Prod.snd hq).symm ▸ h u hu)

/-- At square ice, a centre-surrounding agreement circuit in the interior
has all its edges open on the support of the actual auxiliary law. -/
theorem negativeCircuitPreimage_iff_surroundingAgreementEvent_on_support
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L)
    (D : PolarDomain L) (seed : Lattice) (r R : ℕ) {a : ZeroWindingState L}
    (ha : a ∈ (zeroWindingPMF L 1 le_rfl).support) :
    a ∈ negativeCircuitPreimage D seed r R ↔
      a ∈ SurroundingCircuitBridge.surroundingNegativeAnnularCircuitEvent D seed r R := by
  classical
  refine ⟨fun h => negativeCircuitPreimage_subset_surroundingAgreementEvent hL D seed r R h, ?_⟩
  rintro ⟨γ, hγ, C, hann, hinside, hroot⟩
  have hB : a.2 = evenAgreements a.1.1.1 := by
    by_contra h
    exact ((PMF.mem_support_iff _ _).mp ha) (by simp [zeroWindingPMF_one_apply, h])
  have hopen := actualOpenObservationCircuit_of_signedAgreementCircuit_of_canonicalEdges hL a false γ C hB
  exact ⟨γ, hγ, hopen, hann, hroot, interiorObservationCircuitSupport_iff_inside.mpr hinside⟩

/-- The square-ice mass of the negative open circuit equals that of the
centre-surrounding signed height circuit, even after intersection with any event. -/
theorem zeroWindingPMF_one_negativeCircuitPreimage_inter_eq [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (D : PolarDomain L) (seed : Lattice) (r R : ℕ) (Q : Set (ZeroWindingState L)) :
    (zeroWindingPMF L 1 le_rfl).toOuterMeasure (Q ∩ negativeCircuitPreimage D seed r R) =
      (zeroWindingPMF L 1 le_rfl).toOuterMeasure
        (Q ∩ SurroundingCircuitBridge.surroundingNegativeAnnularCircuitEvent D seed r R) := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ (zeroWindingPMF L 1 le_rfl).support
  · have h := negativeCircuitPreimage_iff_surroundingAgreementEvent_on_support hL D seed r R ha
    simp only [Set.indicator_apply, Set.mem_inter_iff, h]
  · have hzero : zeroWindingPMF L 1 le_rfl a = 0 := by
      simpa only [PMF.mem_support_iff, ne_eq, not_not] using ha
    simp [Set.indicator_apply, hzero]

private noncomputable def projectSignedState (z : TorusSignedState L) : ProjectedSignedState L :=
  (⟨evenSpinRepresentative z.1, evenSpinRepresentative_idem z.1⟩, z.2)

private theorem projectSignedState_inclusion (z : ProjectedSignedState L) :
    projectSignedState (projectedSignedStateInclusion z) = z :=
  Prod.ext (Subtype.ext z.1.2) rfl

private theorem projectSignedState_le {z w : TorusSignedState L} (h : EvenSignedLE z w) :
    projectSignedState z ≤ projectSignedState w := by
  refine ⟨?_, h.2⟩
  intro v
  change evenSpinRepresentative z.1 v ≤ evenSpinRepresentative w.1 v
  by_cases hv : EvenFace (vertexRep L v)
  · simpa only [evenSpinRepresentative, if_pos hv] using h.1 v hv
  · simp [evenSpinRepresentative, hv]

private theorem e8SignedEvent_projectSignedState_preimage (A : Set (ProjectedSignedState L)) :
    e8SignedEvent (projectSignedState ⁻¹' A) = (toProjectedSignedState ∘ toSpinState) ⁻¹' A := by
  ext a
  change projectSignedState (projectedSignedStateInclusion (toProjectedSignedState (toSpinState a))) ∈ A ↔ _
  rw [projectSignedState_inclusion]
  rfl

private theorem negativeOpen_eq_of_interior {D : PolarDomain L} (hL : Even L) {a b : State L}
    (hs : ∀ v : Vertex L, EvenFace (vertexRep L v) → v ∈ D.interior ∨ D.boundarySign v ≠ none →
      torusSpin a.1 v = torusSpin b.1 v)
    (he : ∀ q : Vertex L, D.InsideSquare q ∨ D.CrossingSquare q → (q ∈ a.2 ↔ q ∈ b.2))
    {q : Vertex L} (hq : D.InsideSquare q ∨ D.CrossingSquare q) :
    (toProjectedSignedState (toSpinState a)).2.2 q = (toProjectedSignedState (toSpinState b)).2.2 q := by
  classical
  have h := spinEvenEndpoints_inside_or_marked hq
  have h₁ := hs _ (evenFace_spinEvenEndpoints_fst hL q) h.1
  have h₂ := hs _ (evenFace_spinEvenEndpoints_snd hL q) h.2
  change decide (q ∈ spinSignedOpenEdges (toSpinState a).1 a.2 false) =
    decide (q ∈ spinSignedOpenEdges (toSpinState b).1 b.2 false)
  rw [decide_eq_decide]
  have hm (x : State L) : q ∈ spinSignedOpenEdges (toSpinState x).1 x.2 false ↔
      q ∈ x.2 ∧ torusSpin x.1 (spinEvenEndpoints L q).1 = false ∧
        torusSpin x.1 (spinEvenEndpoints L q).2 = false := Finset.mem_filter
  rw [hm a, hm b, he q hq, h₁, h₂]

private theorem isE8WindowInteriorEvent_negativeOpenBoundaryEvent {D : PolarDomain L}
    (hL : Even L) (S : Set (Vertex L))
    (hS : ∀ q ∈ S, D.InsideSquare q ∨ D.CrossingSquare q) :
    IsE8WindowInteriorEvent D (e8SignedEvent (projectSignedState ⁻¹' negativeOpenBoundaryEvent S)) := by
  rw [e8SignedEvent_projectSignedState_preimage]
  intro a b _ _ hs he
  change (∀ q ∈ S, (toProjectedSignedState (toSpinState a)).2.2 q = true) ↔
    (∀ q ∈ S, (toProjectedSignedState (toSpinState b)).2.2 q = true)
  exact forall_congr' fun q => forall_congr' fun hq => by
    rw [negativeOpen_eq_of_interior hL hs he (hS q hq)]

private theorem isE8WindowInteriorEvent_negativeOpenSurroundingCircuitEvent
    (hL : Even L) (D : PolarDomain L) (seed : Lattice) (r R : ℕ) :
    IsE8WindowInteriorEvent D
      (e8SignedEvent (projectSignedState ⁻¹' negativeOpenSurroundingCircuitEvent D seed r R)) := by
  rw [e8SignedEvent_projectSignedState_preimage]
  intro a b _ _ hs he
  let s := toProjectedSignedState (toSpinState a)
  let t := toProjectedSignedState (toSpinState b)
  have hcongr (γ : List Lattice) (hsupp : InteriorObservationCircuitSupport D γ) :
      OpenObservationCircuit s.1.1 s.2.2 false γ ↔ OpenObservationCircuit t.1.1 t.2.2 false γ := by
    unfold OpenObservationCircuit
    apply and_congr_right
    intro hshape
    refine and_congr ?_ (and_congr Iff.rfl ?_)
    · refine forall_congr' fun v => forall_congr' fun hv => ?_
      have hev := List.forall_iff_forall_mem.mp hshape.1 v hv
      have hevr := (evenFace_vertexMod_iff hL (vertexMod_vertexRep L (vertexMod L v)).symm).mp hev
      change (evenSpinRepresentative (torusSpin a.1) (vertexMod L v) = false) ↔
        (evenSpinRepresentative (torusSpin b.1) (vertexMod L v) = false)
      rw [evenSpinRepresentative, evenSpinRepresentative, if_pos hevr, if_pos hevr,
        hs _ hevr (Or.inl (hsupp.1 v hv))]
    · refine forall_congr' fun u => forall_congr' fun v => forall_congr' fun q =>
        forall_congr' fun hp => forall_congr' fun hq => ?_
      rw [negativeOpen_eq_of_interior hL hs he (Or.inl (hsupp.2 u v q hp hq))]
  change s ∈ negativeOpenSurroundingCircuitEvent D seed r R ↔
    t ∈ negativeOpenSurroundingCircuitEvent D seed r R
  exact ⟨fun ⟨γ, hγ, hC, ha, hi, hsupp⟩ => ⟨γ, hγ, (hcongr γ hsupp).mp hC, ha, hi, hsupp⟩,
    fun ⟨γ, hγ, hC, ha, hi, hsupp⟩ => ⟨γ, hγ, (hcongr γ hsupp).mpr hC, ha, hi, hsupp⟩⟩

private theorem preimage_e8SignedEvent_projectSignedState_preimage (A : Set (ProjectedSignedState L)) :
    includeZeroWinding ⁻¹' e8SignedEvent (projectSignedState ⁻¹' A) = signedObservation ⁻¹' A := by
  rw [e8SignedEvent_projectSignedState_preimage]
  rfl

/-- The centre-surrounding open circuit comparison in the actual both-zero
law with its homogeneous positive boundary. -/
theorem zeroWindingPMF_openBoundary_negativeCircuitPreimage_comparison [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    {T : EvenSpinReveal L} (hT : IsHomogeneousOpenReveal D T)
    (c : ℝ≥0) (hc : 1 ≤ c) (seed : Lattice) (r R : ℕ) (S : Set (Vertex L))
    (hS : ∀ q ∈ S, D.InsideSquare q ∨ D.CrossingSquare q) :
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let Q : Set (ZeroWindingState L) := includeZeroWinding ⁻¹' e8OpenBoundaryEvent D T.edgeSupport
    let U := negativeCircuitPreimage D seed r R
    let B := negativeBoundaryPreimage S
    0 < p (Q ∩ B) → p (Q ∩ U) / p Q ≤ p (Q ∩ (U ∩ B)) / p (Q ∩ B) := by
  have hU := decreasing_negativeOpenSurroundingCircuitEvent D seed r R
  have hB := decreasing_negativeOpenBoundaryEvent S
  have h := zeroWindingPMF_openBoundary_decreasing_comparison hL hD hT c hc
    (A := projectSignedState ⁻¹' negativeOpenSurroundingCircuitEvent D seed r R)
    (B := projectSignedState ⁻¹' negativeOpenBoundaryEvent S)
    (by intro s t hle ha; exact hU (projectSignedState_le hle) ha)
    (by intro s t hle hb; exact hB (projectSignedState_le hle) hb)
    (isE8WindowInteriorEvent_negativeOpenSurroundingCircuitEvent hL D seed r R)
    (isE8WindowInteriorEvent_negativeOpenBoundaryEvent hL S hS)
  simpa only [preimage_e8SignedEvent_projectSignedState_preimage, negativeCircuitPreimage,
    negativeBoundaryPreimage] using h

/-- A square belongs to the circuit if it indexes a consecutive diagonal. -/
def circuitSquares (γ : List Lattice) : Set (Vertex L) :=
  {q | ∃ u v : Lattice, (ConsecutivePair γ u v ∨ ConsecutivePair γ v u) ∧ ObservationEdge q u v}

private theorem consecutive_mem {γ : List Lattice} {u v : Lattice}
    (h : ConsecutivePair γ u v ∨ ConsecutivePair γ v u) : u ∈ γ ∧ v ∈ γ :=
  h.elim mem_of_consecutivePair (fun h => (mem_of_consecutivePair h).symm)

private theorem exists_circuit_square (hL : Even L) {γ : List Lattice} (hγ : ObservationCircuitShape γ)
    {u v : Lattice} (h : ConsecutivePair γ u v ∨ ConsecutivePair γ v u) :
    ∃ q : Vertex L, ObservationEdge q u v := by
  have he := List.forall_iff_forall_mem.mp hγ.1 u (consecutive_mem h).1
  have hd := h.elim (fun huv => (isChain_relation_of_consecutivePair hγ.2.1 huv).1)
    (fun hvu => diagonalAdjacent_symm (isChain_relation_of_consecutivePair hγ.2.1 hvu).1)
  exact exists_observationEdge_of_diagonalAdjacent hL he hd

/-- The fixed positive spins and open edges of a specified contour. -/
noncomputable def positiveCircuitReveal (hL : Even L) {γ : List Lattice}
    (hγ : ObservationCircuitShape γ) : EvenSpinReveal L := by
  classical
  refine {
    spinSupport := Finset.univ.filter fun v => ∃ u ∈ γ, vertexMod L u = v
    edgeSupport := Finset.univ.filter fun q => q ∈ circuitSquares γ
    spinValue := fun _ => true
    edgeValue := fun _ => true
    spin_even := ?_
    endpoints_mem := ?_ }
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := (Finset.mem_filter.mp hv).2
    exact (evenFace_vertexMod_iff hL (vertexMod_vertexRep L (vertexMod L u)).symm).mp
      (List.forall_iff_forall_mem.mp hγ.1 u hu)
  · intro q hq
    obtain ⟨u, v, hp, he⟩ := (Finset.mem_filter.mp hq).2
    obtain ⟨hu, hv⟩ := consecutive_mem hp
    rcases he with he | he
    · rw [he]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, rfl⟩⟩
    · rw [he]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, rfl⟩⟩

private theorem mem_positiveCircuitReveal_spinSupport (hL : Even L) {γ : List Lattice}
    (hγ : ObservationCircuitShape γ) (v : Vertex L) :
    v ∈ (positiveCircuitReveal hL hγ).spinSupport ↔ ∃ u ∈ γ, vertexMod L u = v := by
  classical
  simp [positiveCircuitReveal]

private theorem mem_positiveCircuitReveal_edgeSupport (hL : Even L) {γ : List Lattice}
    (hγ : ObservationCircuitShape γ) (q : Vertex L) :
    q ∈ (positiveCircuitReveal hL hγ).edgeSupport ↔ q ∈ circuitSquares γ := by
  classical
  simp [positiveCircuitReveal]

/-- The canonical positive-circuit preimage fixes exactly the positive
reveal on the actual both-zero carrier. -/
theorem positiveBoundaryPreimage_eq_circuitReveal (hL : Even L) {γ : List Lattice}
    (hγ : ObservationCircuitShape γ) :
    positiveBoundaryPreimage (L := L) γ =
      includeZeroWinding ⁻¹' (toSpinState ⁻¹' (positiveCircuitReveal hL hγ).event) := by
  classical
  let T := positiveCircuitReveal hL hγ
  ext a
  change actualOpenObservationCircuit a true γ ↔ toSpinState (includeZeroWinding a) ∈ T.event
  have hspin (u : Lattice) (hu : u ∈ γ) :
      actualNormalizedSpin a (vertexMod L u) = torusSpin (includeZeroWinding a).1 (vertexMod L u) := by
    have he := List.forall_iff_forall_mem.mp hγ.1 u hu
    have hev := (evenFace_vertexMod_iff hL (vertexMod_vertexRep L (vertexMod L u)).symm).mp he
    simp [actualNormalizedSpin, toSpinState, evenSpinRepresentative, hev]
  constructor
  · intro ha
    refine ⟨fun v hv => ?_, fun q hq => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := (mem_positiveCircuitReveal_spinSupport hL hγ v).mp hv
      exact (hspin u hu).symm.trans (ha.2.1 u hu)
    · obtain ⟨u, v, hp, he⟩ := (mem_positiveCircuitReveal_edgeSupport hL hγ q).mp hq
      have ho := ha.2.2.2 u v q hp he
      change decide (q ∈ spinSignedOpenEdges (torusSpin (includeZeroWinding a).1) a.2 true) = true at ho
      exact decide_eq_true (Finset.mem_filter.mp (of_decide_eq_true ho)).1
  · intro ha
    refine ⟨hγ, fun u hu => ?_, fun _ _ hp => exists_circuit_square hL hγ hp, ?_⟩
    · rw [hspin u hu]
      exact ha.1 _ ((mem_positiveCircuitReveal_spinSupport hL hγ _).mpr ⟨u, hu, rfl⟩)
    · intro u v q hp he
      have hq := (mem_positiveCircuitReveal_edgeSupport hL hγ q).mpr ⟨u, v, hp, he⟩
      obtain ⟨h₁, h₂⟩ := T.endpoints_mem q hq
      change decide (q ∈ spinSignedOpenEdges (torusSpin (includeZeroWinding a).1) a.2 true) = true
      exact decide_eq_true (Finset.mem_filter.mpr ⟨of_decide_eq_true (ha.2 q hq), ha.1 _ h₁, ha.1 _ h₂⟩)

/-- The marked faces match the circuit vertices and the circuit includes
every crossing diagonal of the domain. -/
structure CircuitBoundaryGeometry (D : PolarDomain L) (γ : List Lattice) : Prop where
  shape : ObservationCircuitShape γ
  plus_mem : D.plusFace ∈ γ
  marked : ∀ v : Vertex L, D.boundarySign v ≠ none ↔ ∃ u ∈ γ, vertexMod L u = v
  crossing : ∀ q : Vertex L, D.CrossingSquare q → q ∈ circuitSquares γ
  in_fundamental_square : ∀ u ∈ γ, 1 ≤ u.1 ∧ u.1 ≤ (L : ℤ) - 2 ∧ 1 ≤ u.2 ∧ u.2 ≤ (L : ℤ) - 2

omit [NeZero L] in
private theorem eqvGen_vertexMod_of_mem_circuit {r : Vertex L → Vertex L → Prop}
    {γ : List Lattice} (h : ∀ u v, ConsecutivePair γ u v → Relation.EqvGen r (vertexMod L u) (vertexMod L v))
    {u v : Lattice} (hu : u ∈ γ) (hv : v ∈ γ) : Relation.EqvGen r (vertexMod L u) (vertexMod L v) := by
  induction γ generalizing u v with
  | nil => simp at hu
  | cons x xs ih =>
    have htail (p q : Lattice) (hpq : ConsecutivePair xs p q) :
        Relation.EqvGen r (vertexMod L p) (vertexMod L q) := by
      obtain ⟨l, k, heq⟩ := hpq
      exact h p q ⟨x :: l, k, congrArg (List.cons x) heq⟩
    have hhead (y : Lattice) (hy : y ∈ x :: xs) : Relation.EqvGen r (vertexMod L x) (vertexMod L y) := by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Relation.EqvGen.refl _
      · cases xs with
        | nil => simp at hy
        | cons z zs =>
          exact Relation.EqvGen.trans _ _ _ (h x z ⟨[], zs, rfl⟩) (ih htail (by simp) hy)
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (hhead u hu)) (hhead v hv)

private theorem evenDiagonal_vertexRep_bounds (q : Vertex L) :
    let InClosedSquare (x : Lattice) :=
      (0 ≤ x.1 ∧ x.1 ≤ (L : ℤ)) ∧ (0 ≤ x.2 ∧ x.2 ≤ (L : ℤ))
    InClosedSquare (evenDiagonal (vertexRep L q)).1 ∧ InClosedSquare (evenDiagonal (vertexRep L q)).2 := by
  have hx₁ : 0 ≤ (vertexRep L q).1 := by
    change 0 ≤ (q.1.val : ℤ)
    positivity
  have hx₂ : 0 ≤ (vertexRep L q).2 := by
    change 0 ≤ (q.2.val : ℤ)
    positivity
  have hy₁ : (vertexRep L q).1 < (L : ℤ) := by
    change (q.1.val : ℤ) < (L : ℤ)
    exact_mod_cast q.1.val_lt
  have hy₂ : (vertexRep L q).2 < (L : ℤ) := by
    change (q.2.val : ℤ) < (L : ℤ)
    exact_mod_cast q.2.val_lt
  dsimp only
  by_cases h : EvenFace (vertexRep L q)
  · simp only [evenDiagonal, if_pos h, Prod.fst_add, Prod.snd_add]
    omega
  · simp only [evenDiagonal, if_neg h, Prod.fst_add, Prod.snd_add]
    omega

private theorem vertexRep_eq_of_circuit_corner {γ : List Lattice} {x u : Lattice}
    (hu : u ∈ γ) (hγ : ∀ v ∈ γ, 1 ≤ v.1 ∧ v.1 ≤ (L : ℤ) - 2 ∧ 1 ≤ v.2 ∧ v.2 ≤ (L : ℤ) - 2)
    (hx : (0 ≤ x.1 ∧ x.1 ≤ (L : ℤ)) ∧ (0 ≤ x.2 ∧ x.2 ≤ (L : ℤ)))
    (heq : vertexMod L x = vertexMod L u) : vertexRep L (vertexMod L x) = x := by
  have hr : vertexRep L (vertexMod L x) = u :=
    (congrArg (vertexRep L) heq).trans (vertexRep_vertexMod_of_mem_window L hu hγ)
  have hpos := hγ u hu
  have hlt (t : ℤ) (hle : t ≤ (L : ℤ)) (h : 0 < t % (L : ℤ)) : t < (L : ℤ) := by
    apply lt_of_le_of_ne hle
    intro he
    simp [he] at h
  apply vertexRep_vertexMod_of_coords L hx.1.1 _ hx.2.1 _
  · apply hlt _ hx.1.2
    have hp : 0 < (vertexRep L (vertexMod L x)).1 := by rw [hr]; omega
    change 0 < (((x.1 : ZMod L).val : ℤ)) at hp
    rwa [ZMod.val_intCast] at hp
  · apply hlt _ hx.2.2
    have hp : 0 < (vertexRep L (vertexMod L x)).2 := by rw [hr]; omega
    change 0 < (((x.2 : ZMod L).val : ℤ)) at hp
    rwa [ZMod.val_intCast] at hp

/-- The contour reveal has all the hypotheses of the homogeneous exchange. -/
theorem CircuitBoundaryGeometry.isHomogeneousOpenReveal {D : PolarDomain L}
    {γ : List Lattice} (G : CircuitBoundaryGeometry D γ) (hL : Even L) :
    IsHomogeneousOpenReveal D (positiveCircuitReveal hL G.shape) := by
  refine ⟨fun v => (mem_positiveCircuitReveal_spinSupport hL G.shape v).trans (G.marked v).symm,
    fun _ _ => rfl, fun _ _ => rfl,
    fun q hq => (mem_positiveCircuitReveal_edgeSupport hL G.shape q).mpr (G.crossing q hq), ?_, ?_⟩
  · intro q hq
    obtain ⟨u, v, hp, he⟩ := (mem_positiveCircuitReveal_edgeSupport hL G.shape q).mp hq
    obtain ⟨hu, hv⟩ := consecutive_mem hp
    have hb := evenDiagonal_vertexRep_bounds q
    rcases he with he | he
    · exact ⟨vertexRep_eq_of_circuit_corner hu G.in_fundamental_square hb.1 (congrArg Prod.fst he),
        vertexRep_eq_of_circuit_corner hv G.in_fundamental_square hb.2 (congrArg Prod.snd he)⟩
    · exact ⟨vertexRep_eq_of_circuit_corner hv G.in_fundamental_square hb.1 (congrArg Prod.fst he),
        vertexRep_eq_of_circuit_corner hu G.in_fundamental_square hb.2 (congrArg Prod.snd he)⟩
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := (G.marked v).mp hv
    apply eqvGen_vertexMod_of_mem_circuit _ G.plus_mem hw
    intro u z hp
    obtain ⟨q, he⟩ := exists_circuit_square hL G.shape (Or.inl hp)
    have hq := (mem_positiveCircuitReveal_edgeSupport hL G.shape q).mpr ⟨u, z, Or.inl hp, he⟩
    rcases he with he | he
    · exact Relation.EqvGen.rel _ _ ⟨q, hq, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
    · exact Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ ⟨q, hq, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩)

/-- The canonical domain inside a circuit has the required margin and
contour reveal. -/
theorem circuitBoundaryGeometry_geometricPolarDomainOfCircuitWindow
    (hL : Even L) {h : Lattice → ℤ} {κ : ℤ} {γ plus minus : List Lattice}
    (C : SignedAgreementCircuit h κ γ)
    (hplus : plus ⊆ γ) (hminus : minus ⊆ γ)
    (hcover : ∀ z ∈ γ, z ∈ plus ∨ z ∈ minus)
    (p m : Lattice) (hp : p ∈ plus) (hm : m ∈ minus) (hmNotPlus : m ∉ plus)
    (hγ : ∀ w ∈ γ, 1 ≤ w.1 ∧ w.1 ≤ (L : ℤ) - 2 ∧ 1 ≤ w.2 ∧ w.2 ≤ (L : ℤ) - 2) :
    let D := geometricPolarDomainOfCircuitWindow L hL C plus minus hplus hminus hcover p m hp hm hmNotPlus hγ
    InteriorInFundamentalSquare D ∧ CircuitBoundaryGeometry D γ := by
  classical
  constructor
  · intro v hv
    change Pick.toReal (vertexRep L v) ∈ boundedComplementInterior (agreementCircuitPolygon C) at hv
    obtain ⟨h₁, h₂, h₃, h₄⟩ := coords_of_mem_agreementCircuitInterior C hv hγ
    exact ⟨by omega, by omega, by omega, by omega⟩
  · refine ⟨⟨List.forall_iff_forall_mem.mpr (fun u hu => evenFace_mem_signedAgreementPath C.path hu),
      C.path.2.imp (fun _ _ hh => ⟨hh.1, hh.2.1⟩), C.2.1, C.2.2.1, C.2.2.2⟩,
      hplus hp, ?_, ?_, hγ⟩
    · intro v
      change signedCircuitBoundarySign L plus minus v ≠ none ↔ ∃ u ∈ γ, vertexMod L u = v
      constructor
      · intro hv
        exact ⟨vertexRep L v, mem_circuit_of_signedCircuitBoundarySign_ne_none hplus hminus hv,
          vertexMod_vertexRep L v⟩
      · rintro ⟨u, hu, rfl⟩
        have hRep := vertexRep_vertexMod_of_mem_window L hu hγ
        by_cases hup : u ∈ plus
        · simp [signedCircuitBoundarySign, hRep, hup]
        · have hum := (hcover u hu).resolve_left hup
          simp [signedCircuitBoundarySign, hRep, hup, hum]
    · intro q hq
      have hdiag := circuitDiagonal_evenDiagonal_of_geometricWindowCrossingSquare
        L hL C hplus hminus hcover hp hm (hmNotPlus := hmNotPlus) hγ q hq
      exact ⟨(evenDiagonal (vertexRep L q)).1, (evenDiagonal (vertexRep L q)).2, hdiag.2, Or.inl rfl⟩

/-- Exact identification of the positive contour with the homogeneous
boundary and its prescribed open edges. -/
theorem positiveBoundaryPreimage_eq_e8OpenBoundaryEvent {D : PolarDomain L} {γ : List Lattice}
    (hL : Even L) (G : CircuitBoundaryGeometry D γ) :
    positiveBoundaryPreimage (L := L) γ =
      includeZeroWinding ⁻¹' e8OpenBoundaryEvent D (positiveCircuitReveal hL G.shape).edgeSupport := by
  rw [positiveBoundaryPreimage_eq_circuitReveal hL G.shape]
  ext a
  exact ((G.isHomogeneousOpenReveal hL).event_iff_of_even hL (includeZeroWinding a)).symm

/-- The same homogeneous-boundary circuit probability in the normalized
both-zero law and the full E8 law. -/
theorem zeroWindingPMF_positiveBoundary_negativeCircuit_eq_e8 [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} {γ : List Lattice} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (G : CircuitBoundaryGeometry D γ) (c : ℝ≥0) (hc : 1 ≤ c) (seed : Lattice) (r R : ℕ) :
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let μ := (e8PMF L c hc).toOuterMeasure
    let Q := positiveBoundaryPreimage (L := L) γ
    let P := e8OpenBoundaryEvent D (positiveCircuitReveal hL G.shape).edgeSupport
    let U := (toProjectedSignedState ∘ toSpinState) ⁻¹' negativeOpenSurroundingCircuitEvent D seed r R
    0 < p Q → p (Q ∩ negativeCircuitPreimage D seed r R) / p Q = μ (P ∩ U) / μ P := by
  dsimp only
  rw [positiveBoundaryPreimage_eq_e8OpenBoundaryEvent hL G]
  have h := zeroWindingPMF_openBoundary_conditional_eq_e8 hL hD c hc
    (positiveCircuitReveal hL G.shape).edgeSupport
    (isE8WindowInteriorEvent_negativeOpenSurroundingCircuitEvent hL D seed r R)
  dsimp only at h
  rw [Set.preimage_inter, preimage_e8SignedEvent_projectSignedState_preimage,
    e8SignedEvent_projectSignedState_preimage] at h
  exact h

/-- The comparison on the canonical positive contour, negative open
annular circuit, and negative open boundary preimages. -/
theorem zeroWindingPMF_positiveBoundary_negativeCircuit_comparison [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} {γ : List Lattice} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (G : CircuitBoundaryGeometry D γ) (c : ℝ≥0) (hc : 1 ≤ c) (seed : Lattice) (r R : ℕ)
    (S : Set (Vertex L)) (hS : ∀ q ∈ S, D.InsideSquare q ∨ D.CrossingSquare q) :
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let Q := positiveBoundaryPreimage (L := L) γ
    let U := negativeCircuitPreimage D seed r R
    let B := negativeBoundaryPreimage S
    0 < p (Q ∩ B) → p (Q ∩ U) / p Q ≤ p (Q ∩ (U ∩ B)) / p (Q ∩ B) := by
  dsimp only
  rw [positiveBoundaryPreimage_eq_e8OpenBoundaryEvent hL G]
  exact zeroWindingPMF_openBoundary_negativeCircuitPreimage_comparison hL hD
    (G.isHomogeneousOpenReveal hL) c hc seed r R S hS

private def partialNegativeOpenSurroundingCircuitEvent (seed : Lattice) (r R : ℕ) (J : Set (Vertex L)) :
    Set (ProjectedSignedState L) :=
  {z | ∃ γ : List Lattice, ∃ hγ : 5 ≤ γ.length,
    ObservationCircuitShape γ ∧ CircuitInAnnulus seed r R γ ∧
    Pick.toReal seed ∈ boundedComplementInterior (signedCircuitPolygon γ hγ) ∧
    (∀ u v, ConsecutivePair γ u v ∨ ConsecutivePair γ v u → ∃ q : Vertex L, ObservationEdge q u v) ∧
    ∀ u v q, ConsecutivePair γ u v ∨ ConsecutivePair γ v u → ObservationEdge q u v →
      q ∈ J ∨ z.2.2 q = true}

/-- An annular circuit surrounding the centre whose edges belong to the
negative open configuration or to the prescribed set. -/
def partialNegativeCircuitPreimage (seed : Lattice) (r R : ℕ) (J : Set (Vertex L)) :
    Set (ZeroWindingState L) :=
  signedObservation ⁻¹' partialNegativeOpenSurroundingCircuitEvent seed r R J

private theorem isE8WindowInteriorEvent_partialNegativeOpenSurroundingCircuitEvent
    (hL : Even L) (D : PolarDomain L) (seed : Lattice) (r R : ℕ) (J : Set (Vertex L))
    (hJ : ∀ (q : Vertex L) (u v : Lattice), u ∈ centeredFaceBox seed R →
      v ∈ centeredFaceBox seed R → ObservationEdge q u v → q ∉ J →
        D.InsideSquare q ∨ D.CrossingSquare q) :
    IsE8WindowInteriorEvent D
      (e8SignedEvent (projectSignedState ⁻¹' partialNegativeOpenSurroundingCircuitEvent seed r R J)) := by
  rw [e8SignedEvent_projectSignedState_preimage]
  intro a b _ _ hs he
  change toProjectedSignedState (toSpinState a) ∈ partialNegativeOpenSurroundingCircuitEvent seed r R J ↔
    toProjectedSignedState (toSpinState b) ∈ partialNegativeOpenSurroundingCircuitEvent seed r R J
  refine exists_congr fun γ => exists_congr fun hγ => ?_
  refine and_congr_right fun _ => and_congr_right fun hann => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine forall_congr' fun u => forall_congr' fun v => forall_congr' fun q =>
    forall_congr' fun hp => forall_congr' fun hq => ?_
  by_cases hj : q ∈ J
  · simp only [hj, true_or]
  · obtain ⟨hu, hv⟩ := consecutive_mem hp
    have hmem := List.forall_iff_forall_mem.mp hann
    rw [negativeOpen_eq_of_interior hL hs he (hJ q u v (hmem u hu).1 (hmem v hv).1 hq hj)]

theorem negativeCircuitPreimage_subset_partialNegativeCircuitPreimage
    (D : PolarDomain L) (seed : Lattice) (r R : ℕ) (J : Set (Vertex L)) :
    negativeCircuitPreimage D seed r R ⊆ partialNegativeCircuitPreimage seed r R J := by
  intro a ha
  change (∃ γ : List Lattice, ∃ hγ : 5 ≤ γ.length,
    actualOpenObservationCircuit a false γ ∧ CircuitInAnnulus seed r R γ ∧
    Pick.toReal seed ∈ boundedComplementInterior (signedCircuitPolygon γ hγ) ∧
    InteriorObservationCircuitSupport D γ) at ha
  obtain ⟨γ, hγ, hC, ha, hi, _⟩ := ha
  exact ⟨γ, hγ, hC.1, ha, hi, hC.2.2.1, fun u v q hp hq => Or.inr (hC.2.2.2 u v q hp hq)⟩

open SquareIce.RaySpinka.PlanarDuality in
/-- A partial negative circuit separates positive paths that avoid the
endpoints of the prescribed edges. -/
theorem exists_partialNegativeCircuit_blocking {a : ZeroWindingState L} (hL : Even L)
    (seed : Lattice) (r R : ℕ) (J : Set (Vertex L))
    (ha : a ∈ partialNegativeCircuitPreimage seed r R J) :
    ∃ γ : List Lattice, ∃ hγ : 5 ≤ γ.length,
      CircuitInAnnulus seed r R γ ∧
      Pick.toReal seed ∈ boundedComplementInterior (signedCircuitPolygon γ hγ) ∧
      ∀ (δ : List Lattice), SignedAgreementPath (twoGaugeHeight a.1) 1 δ →
        (∀ q ∈ J, ∀ z ∈ δ, vertexMod L z ≠ (spinEvenEndpoints L q).1 ∧
          vertexMod L z ≠ (spinEvenEndpoints L q).2) →
        ∀ p q, ¬ WindingSeparated (signedCircuitPolygon γ hγ) δ p q := by
  classical
  obtain ⟨γ, hγ, hshape, hann, hroot, hindex, hopen⟩ := ha
  refine ⟨γ, hγ, hann, hroot, ?_⟩
  intro δ hδ hav p q hsep
  have C : SignedAgreementCircuit (fun _ => 0) 1 γ := by
    refine ⟨⟨?_, hshape.2.1.imp (fun _ _ h => ⟨h.1, h.2, rfl⟩)⟩, hshape.2.2⟩
    exact List.forall_iff_forall_mem.mpr fun z hz =>
      ⟨List.forall_iff_forall_mem.mp hshape.1 z hz, by simp [evenSpin, signPow]⟩
  have hw : (agreementCircuitPolygon C).winding p ≠ (agreementCircuitPolygon C).winding q := hsep.2.2
  obtain ⟨x, hxδ, hxC⟩ := nonempty_inter_pathTrace_boundary_of_winding_ne
    (agreementCircuitPolygon C) hsep.1 hsep.2.1 hw
  obtain ⟨u, v, huv, hxuv⟩ := agreementCircuitPolygon_boundary_subset_pathTrace C hxC
  obtain ⟨s, t, hst, hxst⟩ := hxδ
  have huv' := Consecutive.rel C.path.2 huv
  have hst' := Consecutive.rel hδ.2 hst
  have hmeet : ∃ z ∈ δ, z = u ∨ z = v := by
    rcases common_endpoint_of_even_diagonal_segment_intersection huv'.1 huv'.2.1 hst'.1 hst'.2.1
        ⟨hxuv, hxst⟩ with h | h | h | h
    · exact ⟨s, Consecutive.left_mem hst, Or.inl h.symm⟩
    · exact ⟨t, Consecutive.right_mem hst, Or.inl h.symm⟩
    · exact ⟨s, Consecutive.left_mem hst, Or.inr h.symm⟩
    · exact ⟨t, Consecutive.right_mem hst, Or.inr h.symm⟩
  obtain ⟨z, hz, hzuv⟩ := hmeet
  have hp : ConsecutivePair γ u v ∨ ConsecutivePair γ v u := Or.inl huv
  obtain ⟨i, hi⟩ := hindex u v hp
  have he : vertexMod L z = (spinEvenEndpoints L i).1 ∨
      vertexMod L z = (spinEvenEndpoints L i).2 := by
    rcases hzuv with rfl | rfl
    · exact hi.elim (fun h => Or.inl (congrArg Prod.fst h).symm) (fun h => Or.inr (congrArg Prod.snd h).symm)
    · exact hi.elim (fun h => Or.inr (congrArg Prod.snd h).symm) (fun h => Or.inl (congrArg Prod.fst h).symm)
  rcases hopen u v i hp hi with hj | ho
  · have hn := hav i hj z hz
    exact he.elim hn.1 hn.2
  · have hs := torusSpin_includeZeroWinding_eq_of_evenSpin hL a true z
      (evenFace_mem_signedAgreementPath hδ hz) (evenSpin_mem_signedAgreementPath hδ hz)
    change decide (i ∈ spinSignedOpenEdges (toSpinState (includeZeroWinding a)).1 a.2 false) = true at ho
    have hn := (Finset.mem_filter.mp (of_decide_eq_true ho)).2
    rcases he with he | he
    · rw [he] at hs
      exact Bool.false_ne_true (hn.1.symm.trans hs)
    · rw [he] at hs
      exact Bool.false_ne_true (hn.2.symm.trans hs)

/-- The partial-circuit comparison on the actual both-zero law. -/
theorem zeroWindingPMF_positiveBoundary_partialNegativeCircuit_comparison [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} {γ : List Lattice} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (G : CircuitBoundaryGeometry D γ) (c : ℝ≥0) (hc : 1 ≤ c) (seed : Lattice) (r R : ℕ)
    (S J : Set (Vertex L)) (hS : ∀ q ∈ S, D.InsideSquare q ∨ D.CrossingSquare q) :
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let Q := positiveBoundaryPreimage (L := L) γ
    let U := negativeCircuitPreimage D seed r R
    let V := partialNegativeCircuitPreimage seed r R J
    let B := negativeBoundaryPreimage S
    0 < p (Q ∩ B) → p (Q ∩ U) / p Q ≤ p (Q ∩ (V ∩ B)) / p (Q ∩ B) := by
  dsimp only
  intro hpos
  have h := zeroWindingPMF_positiveBoundary_negativeCircuit_comparison hL hD G c hc seed r R S hS hpos
  have hsub : positiveBoundaryPreimage γ ∩ (negativeCircuitPreimage D seed r R ∩ negativeBoundaryPreimage S) ⊆
      positiveBoundaryPreimage γ ∩ (partialNegativeCircuitPreimage seed r R J ∩ negativeBoundaryPreimage S) :=
    fun _ ha => ⟨ha.1, negativeCircuitPreimage_subset_partialNegativeCircuitPreimage D seed r R J ha.2.1,
      ha.2.2⟩
  exact h.trans (ENNReal.div_le_div_right (measure_mono hsub) _)

/-- The partial-circuit probability is unchanged by an exterior observation
if each unrevealed edge used by a candidate circuit has interior support. -/
theorem zeroWindingPMF_positiveBoundary_partialNegativeCircuit_exterior_conditional
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L} {γ : List Lattice}
    (hL : Even L) (hD : InteriorInFundamentalSquare D) (G : CircuitBoundaryGeometry D γ)
    (c : ℝ≥0) (hc : 1 ≤ c) (seed : Lattice) (r R : ℕ) (S J : Set (Vertex L))
    (hS : ∀ q ∈ S, D.InsideSquare q ∨ D.CrossingSquare q)
    (hJ : ∀ (q : Vertex L) (u v : Lattice), u ∈ centeredFaceBox seed R →
      v ∈ centeredFaceBox seed R → ObservationEdge q u v → q ∉ J →
        D.InsideSquare q ∨ D.CrossingSquare q)
    {V : Set (State L)} (hV : IsE8WindowExteriorEvent D V) :
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let Q := positiveBoundaryPreimage (L := L) γ
    let U := partialNegativeCircuitPreimage seed r R J
    let B := negativeBoundaryPreimage S
    let E := includeZeroWinding ⁻¹' V
    0 < p (Q ∩ (B ∩ E)) →
      p (Q ∩ ((U ∩ B) ∩ E)) / p (Q ∩ (B ∩ E)) = p (Q ∩ (U ∩ B)) / p (Q ∩ B) := by
  dsimp only
  rw [positiveBoundaryPreimage_eq_e8OpenBoundaryEvent hL G]
  have h := zeroWindingPMF_openBoundary_exterior_conditional_inter hL hD c hc
    (positiveCircuitReveal hL G.shape).edgeSupport
    (isE8WindowInteriorEvent_partialNegativeOpenSurroundingCircuitEvent hL D seed r R J hJ)
    (isE8WindowInteriorEvent_negativeOpenBoundaryEvent hL S hS) hV
  simpa only [Set.preimage_inter, preimage_e8SignedEvent_projectSignedState_preimage,
    partialNegativeCircuitPreimage, negativeBoundaryPreimage] using h

/-- On a full exterior fibre, the partial-circuit probability is at least
the ordinary circuit probability under the positive boundary. -/
theorem zeroWindingPMF_positiveBoundary_partialNegativeCircuit_fibre_comparison
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L} {γ : List Lattice}
    (hL : Even L) (hD : InteriorInFundamentalSquare D) (G : CircuitBoundaryGeometry D γ)
    (c : ℝ≥0) (hc : 1 ≤ c) (seed : Lattice) (r R : ℕ) (S J : Set (Vertex L))
    (hS : ∀ q ∈ S, D.InsideSquare q ∨ D.CrossingSquare q)
    (hJ : ∀ (q : Vertex L) (u v : Lattice), u ∈ centeredFaceBox seed R →
      v ∈ centeredFaceBox seed R → ObservationEdge q u v → q ∉ J →
        D.InsideSquare q ∨ D.CrossingSquare q)
    (a : ZeroWindingState L) :
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let Q := positiveBoundaryPreimage (L := L) γ
    let U := negativeCircuitPreimage D seed r R
    let V := partialNegativeCircuitPreimage seed r R J
    let B := negativeBoundaryPreimage S
    let F := polarExteriorFibre D a
    0 < p (Q ∩ (B ∩ F)) → p (Q ∩ U) / p Q ≤ p (Q ∩ ((V ∩ B) ∩ F)) / p (Q ∩ (B ∩ F)) := by
  dsimp only
  intro hpos
  have hsub : positiveBoundaryPreimage γ ∩ (negativeBoundaryPreimage S ∩ polarExteriorFibre D a) ⊆
      positiveBoundaryPreimage γ ∩ negativeBoundaryPreimage S := fun _ h => ⟨h.1, h.2.1⟩
  have hQB := hpos.trans_le (measure_mono hsub)
  have hext := zeroWindingPMF_positiveBoundary_partialNegativeCircuit_exterior_conditional
    hL hD G c hc seed r R S J hS hJ (isE8WindowExteriorEvent_fibre D (includeZeroWinding a))
  rw [preimage_e8WindowExteriorFibre] at hext
  rw [hext hpos]
  exact zeroWindingPMF_positiveBoundary_partialNegativeCircuit_comparison hL hD G c hc seed r R S J hS hQB

/-- The multiplied comparison on the same geometric events. It also
holds when the mass of the joint conditioning event vanishes. -/
theorem zeroWindingPMF_positiveBoundary_negativeCircuit_mul_le [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} {γ : List Lattice} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (G : CircuitBoundaryGeometry D γ) (c : ℝ≥0) (hc : 1 ≤ c) (seed : Lattice) (r R : ℕ)
    (S : Set (Vertex L)) (hS : ∀ q ∈ S, D.InsideSquare q ∨ D.CrossingSquare q) :
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let Q := positiveBoundaryPreimage (L := L) γ
    let U := negativeCircuitPreimage D seed r R
    let B := negativeBoundaryPreimage S
    p (Q ∩ U) * p (Q ∩ B) ≤ p Q * p (Q ∩ (U ∩ B)) := by
  let μ := zeroWindingPMF L c hc
  let p := μ.toOuterMeasure
  let Q := positiveBoundaryPreimage (L := L) γ
  let U := negativeCircuitPreimage D seed r R
  let B := negativeBoundaryPreimage S
  change p (Q ∩ U) * p (Q ∩ B) ≤ p Q * p (Q ∩ (U ∩ B))
  by_cases hQB : 0 < p (Q ∩ B)
  · have hQ : 0 < p Q := hQB.trans_le (measure_mono Set.inter_subset_left)
    have hfinite := CircuitBoundReduction.pmf_toOuterMeasure_ne_top μ
    have h := zeroWindingPMF_positiveBoundary_negativeCircuit_comparison hL hD G c hc seed r R S hS hQB
    have h' := (ENNReal.le_div_iff_mul_le (Or.inl hQB.ne') (Or.inl (hfinite _))).mp h
    calc
      p (Q ∩ U) * p (Q ∩ B) = ((p (Q ∩ U) / p Q) * p Q) * p (Q ∩ B) := by
        rw [ENNReal.div_mul_cancel hQ.ne' (hfinite Q)]
      _ = ((p (Q ∩ U) / p Q) * p (Q ∩ B)) * p Q := by rw [mul_right_comm]
      _ ≤ p (Q ∩ (U ∩ B)) * p Q := by gcongr
      _ = p Q * p (Q ∩ (U ∩ B)) := mul_comm _ _
  · rw [nonpos_iff_eq_zero.mp (le_of_not_gt hQB), mul_zero]
    exact zero_le

/-- The circuit comparison on the canonical interior of the positive
contour, with the explicitly supported negative boundary edges. -/
theorem zeroWindingPMF_geometricCircuit_comparison [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) {h : Lattice → ℤ} {κ : ℤ} {γ plus minus : List Lattice}
    (C : SignedAgreementCircuit h κ γ)
    (hplus : plus ⊆ γ) (hminus : minus ⊆ γ) (hcover : ∀ z ∈ γ, z ∈ plus ∨ z ∈ minus)
    (x y : Lattice) (hx : x ∈ plus) (hy : y ∈ minus) (hy' : y ∉ plus)
    (hγ : ∀ w ∈ γ, 1 ≤ w.1 ∧ w.1 ≤ (L : ℤ) - 2 ∧ 1 ≤ w.2 ∧ w.2 ≤ (L : ℤ) - 2)
    (c : ℝ≥0) (hc : 1 ≤ c) (seed : Lattice) (r R : ℕ) (S : Set (Vertex L)) :
    let D := geometricPolarDomainOfCircuitWindow L hL C plus minus hplus hminus hcover x y hx hy hy' hγ
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let Q := positiveBoundaryPreimage (L := L) γ
    let U := negativeCircuitPreimage D seed r R
    let B := negativeBoundaryPreimage S
    (∀ q ∈ S, D.InsideSquare q ∨ D.CrossingSquare q) →
      0 < p (Q ∩ B) → p (Q ∩ U) / p Q ≤ p (Q ∩ (U ∩ B)) / p (Q ∩ B) := by
  obtain ⟨hD, G⟩ := circuitBoundaryGeometry_geometricPolarDomainOfCircuitWindow hL C hplus hminus
    hcover x y hx hy hy' hγ
  exact fun hS => zeroWindingPMF_positiveBoundary_negativeCircuit_comparison hL hD G c hc seed r R S hS

end SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit
