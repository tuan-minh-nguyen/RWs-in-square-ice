import SquareIce.TorusLimit.E8GeometricCircuitComparison
import SquareIce.TorusLimit.OrderedPairDecrement

set_option warningAsError true

/-!
# Protective disjointness for partial DKKLM circuits

A partial circuit in `J ∪ ω⁻` blocks a positive path which avoids the
endpoints of every edge in `J`.  To obtain disjointness for the full
existential circuit event, the later path must cross every admissible annular
observation circuit, with its two separating trace points allowed to depend on
that circuit.  This is the geometric content needed from a highest-path
construction; no particular highest-path selection rule is imposed here.

The final measure-theoretic results keep the homogeneous circuit lower bound
as an explicit input.  This module does not prove DKKLM (331), a positive
local circuit probability, or an adaptive highest-path observation rule.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory Set

namespace SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.ProtectiveDisjointness

open InfiniteVolume DKKLMPolarExplored SquareIce.PartialCircuitBlocking
open SquareIce.RaySpinka.PlanarDuality
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.DKKLMAuxiliary.ProjectedSignedLaw
open SquareIce.TorusLimit.OrderedPairDecrement
open SquareIce.OrderedRectangleCrossings SquareIce.Components

noncomputable section

/-- A path does not use either projected endpoint of a prescribed explored
edge.  The two inequalities are deliberately retained separately: this is
exactly the avoidance condition of `exists_partialNegativeCircuit_blocking`. -/
def AvoidsPrescribedEdgeEndpoints {L : ℕ} [NeZero L]
    (J : Set (Vertex L)) (δ : List Lattice) : Prop :=
  ∀ q ∈ J, ∀ z ∈ δ, vertexMod L z ≠ (spinEvenEndpoints L q).1 ∧
    vertexMod L z ≠ (spinEvenEndpoints L q).2

/-- Avoidance restricts to any smaller prescribed-edge set. -/
theorem AvoidsPrescribedEdgeEndpoints.mono {L : ℕ} [NeZero L]
    {J K : Set (Vertex L)} {δ : List Lattice} (hJK : J ⊆ K)
    (h : AvoidsPrescribedEdgeEndpoints K δ) : AvoidsPrescribedEdgeEndpoints J δ := by
  intro q hq z hz
  exact h q (hJK hq) z hz

/-- Avoidance restricts to any sublist of the path. -/
theorem AvoidsPrescribedEdgeEndpoints.of_sublist {L : ℕ} [NeZero L]
    {J : Set (Vertex L)} {δ ε : List Lattice} (hδε : List.Sublist δ ε)
    (h : AvoidsPrescribedEdgeEndpoints J ε) : AvoidsPrescribedEdgeEndpoints J δ := by
  intro q hq z hz
  exact h q hq z (hδε.subset hz)

@[simp] theorem avoidsPrescribedEdgeEndpoints_empty {L : ℕ} [NeZero L]
    (δ : List Lattice) : AvoidsPrescribedEdgeEndpoints (∅ : Set (Vertex L)) δ := by
  intro q hq
  exact False.elim hq

/-- Fixed-witness form of `exists_partialNegativeCircuit_blocking`.  Keeping
`hshape`, `hindex` and `hopen` explicit lets a later path use the same
circuit, rather than a possibly different witness returned by an existential
blocking theorem. -/
theorem not_windingSeparated_of_partialNegativeCircuit_witness
    {L : ℕ} [NeZero L] {a : ZeroWindingState L} (hL : Even L)
    (J : Set (Vertex L)) {γ : List Lattice} (hγ : 5 ≤ γ.length)
    (hshape : ObservationCircuitShape γ)
    (hindex : ∀ u v, ConsecutivePair γ u v ∨ ConsecutivePair γ v u →
      ∃ q : Vertex L, ObservationEdge q u v)
    (hopen : ∀ u v q, ConsecutivePair γ u v ∨ ConsecutivePair γ v u →
      ObservationEdge q u v → q ∈ J ∨ (signedObservation a).2.2 q = true)
    (δ : List Lattice)
    (hδ : SignedAgreementPath (twoGaugeHeight a.1) 1 δ)
    (havoid : AvoidsPrescribedEdgeEndpoints J δ) (p q : ℝ × ℝ) :
    ¬ WindingSeparated (signedCircuitPolygon γ hγ) δ p q := by
  classical
  intro hsep
  have C : SignedAgreementCircuit (fun _ => 0) 1 γ := by
    refine ⟨⟨?_, hshape.2.1.imp (fun _ _ h => ⟨h.1, h.2, rfl⟩)⟩, hshape.2.2⟩
    exact List.forall_iff_forall_mem.mpr fun z hz =>
      ⟨List.forall_iff_forall_mem.mp hshape.1 z hz, by simp [evenSpin, signPow]⟩
  have hw : (agreementCircuitPolygon C).winding p ≠
      (agreementCircuitPolygon C).winding q := hsep.2.2
  obtain ⟨x, hxδ, hxC⟩ := nonempty_inter_pathTrace_boundary_of_winding_ne
    (agreementCircuitPolygon C) hsep.1 hsep.2.1 hw
  obtain ⟨u, v, huv, hxuv⟩ := agreementCircuitPolygon_boundary_subset_pathTrace C hxC
  obtain ⟨s, t, hst, hxst⟩ := hxδ
  have huv' := Consecutive.rel C.path.2 huv
  have hst' := Consecutive.rel hδ.2 hst
  have hmeet : ∃ z ∈ δ, z = u ∨ z = v := by
    rcases common_endpoint_of_even_diagonal_segment_intersection
        huv'.1 huv'.2.1 hst'.1 hst'.2.1 ⟨hxuv, hxst⟩ with h | h | h | h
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
    · exact hi.elim (fun h => Or.inl (congrArg Prod.fst h).symm)
        (fun h => Or.inr (congrArg Prod.snd h).symm)
    · exact hi.elim (fun h => Or.inr (congrArg Prod.snd h).symm)
        (fun h => Or.inl (congrArg Prod.fst h).symm)
  rcases hopen u v i hp hi with hj | ho
  · have hn := havoid i hj z hz
    exact he.elim hn.1 hn.2
  · have hs := torusSpin_includeZeroWinding_eq_of_evenSpin hL a true z
      (evenFace_mem_signedAgreementPath hδ hz) (evenSpin_mem_signedAgreementPath hδ hz)
    change decide (i ∈ spinSignedOpenEdges
      (toSpinState (includeZeroWinding a)).1 a.2 false) = true at ho
    have hn := (Finset.mem_filter.mp (of_decide_eq_true ho)).2
    rcases he with he | he
    · rw [he] at hs
      exact Bool.false_ne_true (hn.1.symm.trans hs)
    · rw [he] at hs
      exact Bool.false_ne_true (hn.2.symm.trans hs)

/-- The later positive path crosses every actual observation circuit in the
prescribed annulus.  Its two separating trace points may depend on the
circuit, which is all the blocking theorem requires and avoids an unnecessary
common-point geometric hypothesis. -/
def UniformlyWindingSeparatedPositivePath {L : ℕ} [NeZero L]
    (a : ZeroWindingState L) (seed : Lattice) (r R : ℕ) (J : Set (Vertex L)) : Prop :=
  ∃ δ : List Lattice, SignedAgreementPath (twoGaugeHeight a.1) 1 δ ∧
    AvoidsPrescribedEdgeEndpoints J δ ∧
    ∀ (γ : List Lattice) (hγ : 5 ≤ γ.length), ObservationCircuitShape γ →
      CircuitInAnnulus seed r R γ →
      Pick.toReal seed ∈ boundedComplementInterior (signedCircuitPolygon γ hγ) →
      ∃ p q : ℝ × ℝ, WindingSeparated (signedCircuitPolygon γ hγ) δ p q

/-- The corresponding event on the literal both-zero-winding state space. -/
def uniformlyWindingSeparatedPositivePathEvent {L : ℕ} [NeZero L]
    (seed : Lattice) (r R : ℕ) (J : Set (Vertex L)) : Set (ZeroWindingState L) :=
  {a | UniformlyWindingSeparatedPositivePath a seed r R J}

/-- A lattice point strictly to the right of the outer annulus box gives a
concrete exterior trace point.  The centre has nonzero winding by the actual
simple-circuit interior certificate, while the far-right point has winding
zero. -/
theorem windingSeparated_of_observationCircuit_farRight
    {L : ℕ} [NeZero L] {γ δ : List Lattice} {hγ : 5 ≤ γ.length}
    (hshape : ObservationCircuitShape γ) (seed : Lattice) (r R : ℕ)
    (hann : CircuitInAnnulus seed r R γ)
    (hroot : Pick.toReal seed ∈ boundedComplementInterior (signedCircuitPolygon γ hγ))
    (q : Lattice) (hq : seed.1 + (R : ℤ) < q.1)
    (hp : Pick.toReal seed ∈ PathTrace δ) (hqtrace : Pick.toReal q ∈ PathTrace δ) :
    WindingSeparated (signedCircuitPolygon γ hγ) δ (Pick.toReal seed) (Pick.toReal q) := by
  have C : SignedAgreementCircuit (fun _ => 0) 1 γ := by
    refine ⟨⟨?_, hshape.2.1.imp (fun _ _ h => ⟨h.1, h.2, rfl⟩)⟩, hshape.2.2⟩
    exact List.forall_iff_forall_mem.mpr fun z hz =>
      ⟨List.forall_iff_forall_mem.mp hshape.1 z hz, by simp [evenSpin, signPow]⟩
  let _ : NeZero γ.dropLast.length := ⟨by
    simp only [List.length_dropLast, ne_eq]
    omega⟩
  have hseed : (signedCircuitPolygon γ hγ).winding (Pick.toReal seed) ≠ 0 := by
    change (agreementCircuitPolygon C).winding (Pick.toReal seed) ≠ 0
    exact ((mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon C)
      (agreementCircuitPolygon_isSimple C) (Pick.toReal seed)).mp hroot).2
  have hqzero : (signedCircuitPolygon γ hγ).winding (Pick.toReal q) = 0 := by
    change (agreementCircuitPolygon C).winding (Pick.toReal q) = 0
    apply Pick.winding_eq_zero_of_right
    intro i
    have hi := List.forall_iff_forall_mem.mp hann _ (agreementCircuitPolygon_vert_mem' C i)
    rw [mem_centeredFaceBox] at hi
    have hcoord : ((agreementCircuitPolygon C).vert i).1 ≤ seed.1 + (R : ℤ) := by
      omega
    change (((agreementCircuitPolygon C).vert i).1 : ℝ) < (q.1 : ℝ)
    exact_mod_cast (lt_of_le_of_lt hcoord hq)
  exact ⟨hp, hqtrace, fun heq => hseed (heq.trans hqzero)⟩

/-- Constructor for the uniform bad-path predicate using one centre trace
point and one literal lattice point strictly to the right of every allowed
circuit. -/
theorem uniformlyWindingSeparatedPositivePath_of_farRight
    {L : ℕ} [NeZero L] {a : ZeroWindingState L}
    (seed : Lattice) (r R : ℕ) (J : Set (Vertex L)) (δ : List Lattice)
    (hδ : SignedAgreementPath (twoGaugeHeight a.1) 1 δ)
    (havoid : AvoidsPrescribedEdgeEndpoints J δ)
    (q : Lattice) (hq : seed.1 + (R : ℤ) < q.1)
    (hp : Pick.toReal seed ∈ PathTrace δ) (hqtrace : Pick.toReal q ∈ PathTrace δ) :
    UniformlyWindingSeparatedPositivePath a seed r R J := by
  refine ⟨δ, hδ, havoid, ?_⟩
  intro γ hγ hshape hann hroot
  exact ⟨Pick.toReal seed, Pick.toReal q,
    windingSeparated_of_observationCircuit_farRight (L := L) (δ := δ)
      hshape seed r R hann hroot q hq hp hqtrace⟩

/-- The pinned zero-winding height is the normalized height of the original
periodic lift, proved from uniqueness of the height representative. -/
theorem zeroWindingHeight_eq_normalizedHeight_periodicLift
    {L : ℕ} [NeZero L] (ω : ZeroWindingEnvironment L) :
    (zeroWindingHeight ω).1.1 = normalizedHeight (periodicLift ω.1) := by
  funext z
  have h := heightRep_sub_origin_eq_zeroWindingHeight ω
    (normalizedHeight (periodicLift ω.1)) (normalizedHeight_rep _) z
  simp only [normalizedHeight_zero, sub_zero] at h
  exact h.symm

/-- Positive paths in either two-gauge representative are exactly paths in
the pinned original lift with the explicit gauge-dependent sign.  In
particular, the `true` gauge reverses the requested sign. -/
theorem signedAgreementPath_twoGaugeHeight_iff_originalLift
    {L : ℕ} [NeZero L] (a : ZeroWindingState L) (δ : List Lattice) :
    SignedAgreementPath (twoGaugeHeight a.1) 1 δ ↔
      SignedAgreementPath (normalizedHeight (periodicLift a.1.1.1))
        (if a.1.2 then -1 else 1) δ := by
  rw [← zeroWindingHeight_eq_normalizedHeight_periodicLift a.1.1]
  unfold SignedAgreementPath
  rw [agreementDiagonal_twoGaugeHeight]
  simp only [evenSpin_twoGaugeHeight]
  cases a.1.2 <;> simp [neg_eq_iff_eq_neg]

/-- Rectangle-supported two-gauge positive paths transported to the direct
torus path predicate used by the ordered crossing events. -/
theorem torusSignedAgreementPath_iff_twoGaugeHeight
    {L n : ℕ} [NeZero L] (a : ZeroWindingState L)
    {x : Lattice} {d : Fin 4} {δ : List Lattice}
    (hL : 48 * n + 1 < L)
    (hsupp : ∀ z ∈ δ, integerToPlane z ∈ crossingRectangle x n d) :
    TorusSignedAgreementPath a.1.1 (if a.1.2 then -1 else 1) δ ↔
      SignedAgreementPath (twoGaugeHeight a.1) 1 δ := by
  exact (torusSignedAgreementPath_iff a.1.1 hL hsupp).trans
    (signedAgreementPath_twoGaugeHeight_iff_originalLift a δ).symm

/-- Enlarging the prescribed set can only remove uniformly separated bad
paths, since it strengthens their endpoint-avoidance obligation. -/
theorem uniformlyWindingSeparatedPositivePathEvent_mono {L : ℕ} [NeZero L]
    (seed : Lattice) (r R : ℕ) {J K : Set (Vertex L)} (hJK : J ⊆ K) :
    uniformlyWindingSeparatedPositivePathEvent seed r R K ⊆
      uniformlyWindingSeparatedPositivePathEvent seed r R J := by
  rintro a ⟨δ, hδ, havoid, hsep⟩
  exact ⟨δ, hδ, havoid.mono hJK, hsep⟩

/-- A uniformly separated positive path cannot coexist with a partial negative
circuit.  The circuit supplied by the existential event is used directly;
no second witness is selected and no empty-fibre argument is involved. -/
theorem not_partialNegativeCircuit_and_uniformlyWindingSeparated
    {L : ℕ} [NeZero L] {a : ZeroWindingState L} (hL : Even L)
    (seed : Lattice) (r R : ℕ) (J : Set (Vertex L))
    (ha : a ∈ partialNegativeCircuitPreimage seed r R J)
    (hbad : a ∈ uniformlyWindingSeparatedPositivePathEvent seed r R J) : False := by
  obtain ⟨δ, hδ, havoid, hsep⟩ := hbad
  obtain ⟨γ, hγ, hshape, hann, hroot, hindex, hopen⟩ := ha
  obtain ⟨p, q, hsep⟩ := hsep γ hγ hshape hann hroot
  exact not_windingSeparated_of_partialNegativeCircuit_witness
    hL J hγ hshape hindex hopen δ hδ havoid p q hsep

/-- Exact deterministic disjointness on the actual both-zero carrier. -/
theorem disjoint_partialNegativeCircuit_uniformlyWindingSeparated
    {L : ℕ} [NeZero L] (hL : Even L)
    (seed : Lattice) (r R : ℕ) (J : Set (Vertex L)) :
    Disjoint (partialNegativeCircuitPreimage (L := L) seed r R J)
      (uniformlyWindingSeparatedPositivePathEvent seed r R J) := by
  apply Set.disjoint_left.mpr
  intro a ha hbad
  exact not_partialNegativeCircuit_and_uniformlyWindingSeparated hL seed r R J ha hbad

/-- Intersecting the protective event with any conditioning set and any full
exterior fibre preserves disjointness.  No state outside the assumed fibre
is removed or added by this assertion. -/
theorem disjoint_conditioning_partialNegativeCircuit_uniformlyWindingSeparated
    {L : ℕ} [NeZero L] (hL : Even L)
    (seed : Lattice) (r R : ℕ) (J : Set (Vertex L))
    (C : Set (ZeroWindingState L)) :
    Disjoint (C ∩ partialNegativeCircuitPreimage (L := L) seed r R J)
      (uniformlyWindingSeparatedPositivePathEvent seed r R J) := by
  exact (disjoint_partialNegativeCircuit_uniformlyWindingSeparated hL seed r R J).mono
    Set.inter_subset_right (fun _ h => h)

/-- The actual protective set is contained in the residual after deleting the
uniformly separated bad event. -/
theorem conditioning_partialNegativeCircuit_subset_residual
    {L : ℕ} [NeZero L] (hL : Even L)
    (seed : Lattice) (r R : ℕ) (J : Set (Vertex L))
    (C : Set (ZeroWindingState L)) :
    C ∩ partialNegativeCircuitPreimage (L := L) seed r R J ⊆
      C \ uniformlyWindingSeparatedPositivePathEvent seed r R J := by
  intro a ha
  refine ⟨ha.1, fun hbad => ?_⟩
  exact not_partialNegativeCircuit_and_uniformlyWindingSeparated hL seed r R J ha.2 hbad

/-- The residual is partitioned into the actual protective states and a second
residual piece.  In particular, subtracting the bad event does not silently
subtract the latter piece. -/
theorem residual_eq_protective_union_unprotected
    {L : ℕ} [NeZero L] (hL : Even L)
    (seed : Lattice) (r R : ℕ) (J : Set (Vertex L))
    (C : Set (ZeroWindingState L)) :
    let V := partialNegativeCircuitPreimage (L := L) seed r R J
    let N := uniformlyWindingSeparatedPositivePathEvent seed r R J
    C \ N = (C ∩ V) ∪ ((C \ N) \ V) := by
  dsimp only
  ext a
  constructor
  · intro ha
    by_cases haV : a ∈ partialNegativeCircuitPreimage (L := L) seed r R J
    · exact Or.inl ⟨ha.1, haV⟩
    · exact Or.inr ⟨ha, haV⟩
  · rintro (ha | ha)
    · refine ⟨ha.1, fun hbad => ?_⟩
      exact not_partialNegativeCircuit_and_uniformlyWindingSeparated
        hL seed r R J ha.2 hbad
    · exact ha.1

/-- Generic finite-measure consumer of the deterministic residual inclusion.
The only probabilistic premise is the displayed protective-mass inequality;
its proof is not supplied here. -/
theorem measureReal_bad_le_of_disjoint_protective_mass
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : PMF α) (C V N : Set α) (δ : ℝ)
    (hNC : N ⊆ C) (hVN : Disjoint V N)
    (hmass : δ * μ.toMeasure.real C ≤ μ.toMeasure.real (C ∩ V)) :
    μ.toMeasure.real N ≤ (1 - δ) * μ.toMeasure.real C := by
  have hVres : C ∩ V ⊆ C \ N := by
    intro a ha
    exact ⟨ha.1, fun haN => Set.disjoint_left.mp hVN ha.2 haN⟩
  have hres : μ.toMeasure.real (C ∩ V) ≤ μ.toMeasure.real (C \ N) :=
    measureReal_mono hVres (measure_ne_top _ _)
  have haccount : μ.toMeasure.real C = μ.toMeasure.real N + μ.toMeasure.real (C \ N) := by
    have hdis : Disjoint N (C \ N) := by
      apply Set.disjoint_left.mpr
      intro a haN ha
      exact ha.2 haN
    have hunion : N ∪ (C \ N) = C := by
      ext a
      constructor
      · rintro (ha | ha)
        · exact hNC ha
        · exact ha.1
      · intro ha
        by_cases haN : a ∈ N
        · exact Or.inl haN
        · exact Or.inr ⟨ha, haN⟩
    calc
      μ.toMeasure.real C = μ.toMeasure.real (N ∪ (C \ N)) := congrArg _ hunion.symm
      _ = μ.toMeasure.real N + μ.toMeasure.real (C \ N) :=
        measureReal_union hdis (Set.toFinite _).measurableSet
  rw [show (1 - δ) * μ.toMeasure.real C = μ.toMeasure.real C -
    δ * μ.toMeasure.real C by ring]
  linarith

/-- The same consumer on the actual partial-circuit event and its uniformly
separated positive-path event. -/
theorem measureReal_uniformlySeparated_le_of_protective_mass
    {L : ℕ} [NeZero L] (μ : PMF (ZeroWindingState L)) (hL : Even L)
    (seed : Lattice) (r R : ℕ) (J : Set (Vertex L))
    (C : Set (ZeroWindingState L)) (δ : ℝ)
    (hNC : uniformlyWindingSeparatedPositivePathEvent seed r R J ⊆ C)
    (hmass : δ * μ.toMeasure.real C ≤ μ.toMeasure.real
      (C ∩ partialNegativeCircuitPreimage seed r R J)) :
    μ.toMeasure.real (uniformlyWindingSeparatedPositivePathEvent seed r R J) ≤
      (1 - δ) * μ.toMeasure.real C := by
  exact measureReal_bad_le_of_disjoint_protective_mass μ C
    (partialNegativeCircuitPreimage seed r R J)
    (uniformlyWindingSeparatedPositivePathEvent seed r R J) δ hNC
    (disjoint_partialNegativeCircuit_uniformlyWindingSeparated hL seed r R J) hmass

/-- Checked final consumer for the geometric fibre comparison.  DKKLM (331)
is the sole remaining circuit-probability input `hcircuit`; (329)--(330) are
obtained from `zeroWindingPMF_positiveBoundary_partialNegativeCircuit_fibre_comparison`.
The conditioning set is exactly `Q ∩ (B ∩ F)`, and the measured protective
set is exactly the numerator on the right of that comparison. -/
theorem zeroWindingPMF_uniformlySeparated_le_of_homogeneous_circuit_bound
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} {γ : List Lattice} (hL : Even L)
    (hD : InteriorInFundamentalSquare D) (G : CircuitBoundaryGeometry D γ)
    (c : ℝ≥0) (hc : 1 ≤ c) (seed : Lattice) (r R : ℕ)
    (S J : Set (Vertex L))
    (hS : ∀ q ∈ S, D.InsideSquare q ∨ D.CrossingSquare q)
    (hJ : ∀ (q : Vertex L) (u v : Lattice), u ∈ centeredFaceBox seed R →
      v ∈ centeredFaceBox seed R → ObservationEdge q u v → q ∉ J →
        D.InsideSquare q ∨ D.CrossingSquare q)
    (a : ZeroWindingState L) (δ : ℝ)
    (hpos : 0 < (zeroWindingPMF L c hc).toOuterMeasure
      (positiveBoundaryPreimage γ ∩
        (negativeBoundaryPreimage S ∩ polarExteriorFibre D a)))
    (hNC : uniformlyWindingSeparatedPositivePathEvent (L := L) seed r R J ⊆
      positiveBoundaryPreimage γ ∩
        (negativeBoundaryPreimage S ∩ polarExteriorFibre D a))
    (hcircuit : δ ≤ (zeroWindingPMF L c hc).toMeasure.real
        (positiveBoundaryPreimage γ ∩ negativeCircuitPreimage D seed r R) /
      (zeroWindingPMF L c hc).toMeasure.real (positiveBoundaryPreimage γ)) :
    (zeroWindingPMF L c hc).toMeasure.real
        (uniformlyWindingSeparatedPositivePathEvent seed r R J) ≤
      (1 - δ) * (zeroWindingPMF L c hc).toMeasure.real
        (positiveBoundaryPreimage γ ∩
          (negativeBoundaryPreimage S ∩ polarExteriorFibre D a)) := by
  let μ := zeroWindingPMF L c hc
  let Q := positiveBoundaryPreimage (L := L) γ
  let U := negativeCircuitPreimage D seed r R
  let V := partialNegativeCircuitPreimage (L := L) seed r R J
  let B := negativeBoundaryPreimage (L := L) S
  let F := polarExteriorFibre D a
  let C := Q ∩ (B ∩ F)
  let N := uniformlyWindingSeparatedPositivePathEvent (L := L) seed r R J
  have hcompare := zeroWindingPMF_positiveBoundary_partialNegativeCircuit_fibre_comparison
    hL hD G c hc seed r R S J hS hJ a hpos
  have hmeasure (A : Set (ZeroWindingState L)) :
      μ.toMeasure.real A = (μ.toOuterMeasure A).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      (Set.toFinite A).measurableSet]
  have hcompareReal : μ.toMeasure.real (Q ∩ U) / μ.toMeasure.real Q ≤
      μ.toMeasure.real (Q ∩ ((V ∩ B) ∩ F)) / μ.toMeasure.real C := by
    rw [hmeasure, hmeasure, hmeasure, hmeasure, ← ENNReal.toReal_div,
      ← ENNReal.toReal_div]
    exact ENNReal.toReal_mono
      (ENNReal.div_ne_top
        (SquareIce.TorusLimit.DKKLMAuxiliary.CircuitBoundReduction.pmf_toOuterMeasure_ne_top μ _)
        hpos.ne') hcompare
  have hratio : δ ≤ μ.toMeasure.real (Q ∩ ((V ∩ B) ∩ F)) /
      μ.toMeasure.real C := hcircuit.trans hcompareReal
  have hCpos : 0 < μ.toMeasure.real C :=
    SquareIce.TorusLimit.DKKLMAuxiliary.CircuitBoundReduction.pmf_measureReal_pos_of_toOuterMeasure_pos
      μ C hpos
  have hmass' : δ * μ.toMeasure.real C ≤ μ.toMeasure.real (Q ∩ ((V ∩ B) ∩ F)) :=
    (le_div_iff₀ hCpos).mp hratio
  have hset : Q ∩ ((V ∩ B) ∩ F) = C ∩ V := by
    ext z
    simp only [C, Set.mem_inter_iff]
    tauto
  rw [hset] at hmass'
  exact measureReal_uniformlySeparated_le_of_protective_mass μ hL seed r R J C δ
    hNC hmass'

end

end SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.ProtectiveDisjointness
