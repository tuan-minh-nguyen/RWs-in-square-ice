import SquareIce.TorusLimit.AdaptiveGeometricConditioning

set_option warningAsError true

/-!
# Contour scars are incompatible with a positive contour reveal

This module checks a geometric obstruction in the current large-width adapter.
When `G : CircuitBoundaryGeometry D γ`, every crossing square of `D` is a
square of `γ`. Consequently a negative boundary scar on such a square cannot
coexist with the event that the whole contour `γ` is positive. Thus the
conditioning event used by `AdaptiveGeometricConditioning` is empty whenever
its crossing-scar set is nonempty.

This is not a counterexample to DKKLM Lemma 19.4. In (327)--(331), `γ` is a
circuit surrounding the ball while the negative boundary edges belong to the
boundaries of the scar domains `Dᵢ` inside it. They are not negative scars on
`γ` itself. A faithful adapter must retain that distinction. No large-width
probability estimate, positive association theorem, or positive circuit
estimate is asserted here.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.CrossingScarObstruction

open InfiniteVolume DKKLMPolarExplored ProjectedSignedLaw OddSpinCompletion
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry

/-- On an even torus, the normalized Boolean spin used by the signed
observation is literally the torus spin at an even-face representative. -/
theorem actualNormalizedSpin_eq_torusSpin {L : ℕ} [NeZero L]
    (hL : Even L) (a : ZeroWindingState L) {u : Lattice} (hu : EvenFace u) :
    actualNormalizedSpin a (vertexMod L u) =
      torusSpin (includeZeroWinding a).1 (vertexMod L u) := by
  have hr : EvenFace (vertexRep L (vertexMod L u)) :=
    (evenFace_vertexMod_iff hL (vertexMod_vertexRep L (vertexMod L u)).symm).mp hu
  simp [actualNormalizedSpin, toSpinState, evenSpinRepresentative, hr]

/-- A state cannot satisfy a positive contour reveal and a negative boundary
reveal at one crossing square of the same domain. Only membership at the
single displayed scar is needed; the rest of the scar set is irrelevant. -/
theorem not_mem_positiveBoundary_and_negativeBoundary_of_crossingSquare
    {L : ℕ} [NeZero L] (hL : Even L) {D : PolarDomain L} {γ : List Lattice}
    (G : CircuitBoundaryGeometry D γ) {a : ZeroWindingState L}
    (haγ : a ∈ positiveBoundaryPreimage γ) {q : Vertex L}
    (hq : D.CrossingSquare q) (haq : a ∈ negativeBoundaryPreimage {q}) : False := by
  obtain ⟨u, v, hp, he⟩ := G.crossing q hq
  have hum : u ∈ γ ∧ v ∈ γ := hp.elim mem_of_consecutivePair
    (fun h => (mem_of_consecutivePair h).symm)
  rw [positiveBoundaryPreimage_eq_actual] at haγ
  have hu : torusSpin (includeZeroWinding a).1 (vertexMod L u) = true := by
    rw [← actualNormalizedSpin_eq_torusSpin hL a
      (List.forall_iff_forall_mem.mp G.shape.1 u hum.1)]
    exact haγ.2.1 u hum.1
  have hv : torusSpin (includeZeroWinding a).1 (vertexMod L v) = true := by
    rw [← actualNormalizedSpin_eq_torusSpin hL a
      (List.forall_iff_forall_mem.mp G.shape.1 v hum.2)]
    exact haγ.2.1 v hum.2
  have hn := (mem_negativeBoundaryPreimage {q} a).mp haq q rfl
  rcases he with he | he
  · rw [he] at hn
    exact Bool.false_ne_true (hn.2.1.symm.trans hu)
  · rw [he] at hn
    exact Bool.false_ne_true (hn.2.1.symm.trans hv)

/-- Any scar set compatible with a positive contour and a negative boundary
reveal must be empty. The hypothesis is the actual intersection on the
normalized both-zero carrier, not an arbitrary record of intended inputs. -/
theorem scars_eq_empty_of_mem_positiveBoundary_inter_negativeBoundary
    {L : ℕ} [NeZero L] (hL : Even L) {D : PolarDomain L} {γ : List Lattice}
    (G : CircuitBoundaryGeometry D γ) {S : Set (Vertex L)}
    (hS : CrossingBoundaryScars D S) {a : ZeroWindingState L}
    (ha : a ∈ positiveBoundaryPreimage γ ∩ negativeBoundaryPreimage S) : S = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  apply not_mem_positiveBoundary_and_negativeBoundary_of_crossingSquare
    hL G ha.1 (hS q hq) (q := q)
  apply (mem_negativeBoundaryPreimage {q} a).mpr
  intro z hz
  rw [Set.mem_singleton_iff] at hz
  subst z
  exact (mem_negativeBoundaryPreimage S a).mp ha.2 q hq

/-- Nonempty crossing scars make the exact positive-contour/negative-boundary
conditioning event empty. -/
theorem positiveBoundary_inter_negativeBoundary_eq_empty_of_nonempty
    {L : ℕ} [NeZero L] (hL : Even L) {D : PolarDomain L} {γ : List Lattice}
    (G : CircuitBoundaryGeometry D γ) {S : Set (Vertex L)}
    (hS : CrossingBoundaryScars D S) (hne : S.Nonempty) :
    positiveBoundaryPreimage (L := L) γ ∩ negativeBoundaryPreimage S = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have h := scars_eq_empty_of_mem_positiveBoundary_inter_negativeBoundary
    hL G hS ha
  rw [h] at hne
  simp at hne

/-- Intersecting with any further retained event, including a genuine full
exterior fibre, cannot restore positivity of the impossible conditioning
set. -/
theorem retained_conditioning_eq_empty_of_nonempty
    {L : ℕ} [NeZero L] (hL : Even L) {D : PolarDomain L} {γ : List Lattice}
    (G : CircuitBoundaryGeometry D γ) {S : Set (Vertex L)}
    (hS : CrossingBoundaryScars D S) (hne : S.Nonempty)
    (F : Set (ZeroWindingState L)) :
    positiveBoundaryPreimage (L := L) γ ∩
      (negativeBoundaryPreimage S ∩ F) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have h := scars_eq_empty_of_mem_positiveBoundary_inter_negativeBoundary
    hL G hS ⟨ha.1, ha.2.1⟩
  rw [h] at hne
  simp at hne

/-- The normalized both-zero law gives zero mass to the scarred conditioning
set, for every admissible weight and every retained event. -/
theorem zeroWindingPMF_retained_conditioning_eq_zero_of_nonempty
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) {D : PolarDomain L} {γ : List Lattice}
    (G : CircuitBoundaryGeometry D γ) {S : Set (Vertex L)}
    (hS : CrossingBoundaryScars D S) (hne : S.Nonempty)
    (c : ℝ≥0) (hc : 1 ≤ c) (F : Set (ZeroWindingState L)) :
    (zeroWindingPMF L c hc).toOuterMeasure
      (positiveBoundaryPreimage γ ∩ (negativeBoundaryPreimage S ∩ F)) = 0 := by
  rw [retained_conditioning_eq_empty_of_nonempty hL G hS hne F]
  exact measure_empty

/-- In particular, the positive-denominator premise of the existing retained
fibre comparison is unavailable for any nonempty crossing-scar set. -/
theorem not_retained_conditioning_pos_of_nonempty
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) {D : PolarDomain L} {γ : List Lattice}
    (G : CircuitBoundaryGeometry D γ) {S : Set (Vertex L)}
    (hS : CrossingBoundaryScars D S) (hne : S.Nonempty)
    (c : ℝ≥0) (hc : 1 ≤ c) (F : Set (ZeroWindingState L)) :
    ¬ 0 < (zeroWindingPMF L c hc).toOuterMeasure
      (positiveBoundaryPreimage γ ∩ (negativeBoundaryPreimage S ∩ F)) := by
  rw [zeroWindingPMF_retained_conditioning_eq_zero_of_nonempty
    hL G hS hne c hc F]
  exact lt_irrefl 0

end SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.CrossingScarObstruction

namespace SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.CrossingScarObstruction

open InfiniteVolume DKKLMPolarExplored
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry

/-- Positivity of any retained scarred conditioning event forces the scar set
to be empty. This is the contrapositive form consumed when reviewing the
large-width denominator premises. -/
theorem scars_eq_empty_of_retained_conditioning_pos
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) {D : PolarDomain L} {γ : List Lattice}
    (G : CircuitBoundaryGeometry D γ) {S : Set (Vertex L)}
    (hS : CrossingBoundaryScars D S) (c : ℝ≥0) (hc : 1 ≤ c)
    (F : Set (ZeroWindingState L))
    (hpos : 0 < (zeroWindingPMF L c hc).toOuterMeasure
      (positiveBoundaryPreimage γ ∩ (negativeBoundaryPreimage S ∩ F))) : S = ∅ := by
  by_contra hne
  have hne' : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  exact not_retained_conditioning_pos_of_nonempty hL G hS hne' c hc F hpos

end SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.CrossingScarObstruction
