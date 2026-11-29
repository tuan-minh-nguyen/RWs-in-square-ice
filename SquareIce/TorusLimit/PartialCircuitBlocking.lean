import SquareIce.Probability.RaySpinkaLevelTwoWinding
import SquareIce.TorusLimit.ZeroWindingWeakLimit

/-!
# Deterministic partial-circuit blocking for actual signed paths

A signed agreement circuit has a native Jordan polygon. If another signed
agreement path contains two trace points with different winding numbers for
that polygon, its polyline meets the circuit. Same-parity diagonal segments
can meet only at a common vertex. Thus opposite selected signs make the
winding change impossible.

This is the deterministic topological step behind a partial-circuit blocking
argument. No circuit probability, spin FKG inequality, Markov property, or
crossing-tail estimate is assumed here.
-/

open MeasureTheory ProbabilityTheory
open SquareIce.RaySpinka.PlanarDuality

namespace SquareIce.PartialCircuitBlocking

open SquareIce TorusLimit

/-- The edge between two consecutive list entries is an existing polyline
`Consecutive` witness. -/
theorem consecutive_getElem {γ : List (ℤ × ℤ)} {k : ℕ} (hk : k + 1 < γ.length) :
    Consecutive γ γ[k] γ[k + 1] := by
  have hk0 : k < γ.length := by omega
  refine ⟨γ.take k, γ.drop (k + 2), ?_⟩
  calc
    γ = γ.take k ++ γ.drop k := (List.take_append_drop k γ).symm
    _ = γ.take k ++ (γ[k] :: γ.drop (k + 1)) := by
      rw [List.drop_eq_getElem_cons hk0]
    _ = γ.take k ++ γ[k] :: γ[k + 1] :: γ.drop (k + 2) := by
      rw [List.drop_eq_getElem_cons hk]

/-- Every boundary point of an actual signed circuit belongs to the polyline
trace of its original closed list. -/
theorem agreementCircuitPolygon_boundary_subset_pathTrace
    {h : (ℤ × ℤ) → ℤ} {κ : ℤ} {γ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) :
    (agreementCircuitPolygon C).boundary ⊆ PathTrace γ := by
  intro p hp
  obtain ⟨k, hk, hpk⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hp
  exact ⟨γ[k], γ[k + 1], consecutive_getElem hk, hpk⟩

/-- Two signed diagonal paths whose polylines meet have a common vertex.
This uses only their selected parity and diagonal adjacency, not their signs. -/
theorem exists_common_vertex_of_signedAgreementPath_trace_intersection
    {h : (ℤ × ℤ) → ℤ} {κ τ : ℤ} {γ δ : List (ℤ × ℤ)}
    (pγ : SignedAgreementPath h κ γ) (pδ : SignedAgreementPath h τ δ)
    {p : ℝ × ℝ} (hp : p ∈ PathTrace γ ∩ PathTrace δ) :
    ∃ z : ℤ × ℤ, z ∈ γ ∧ z ∈ δ := by
  obtain ⟨u, v, huv, hpuv⟩ := hp.1
  obtain ⟨x, y, hxy, hpxy⟩ := hp.2
  have huvA : AgreementDiagonal h u v := Consecutive.rel pγ.2 huv
  have hxyA : AgreementDiagonal h x y := Consecutive.rel pδ.2 hxy
  have hu : EvenFace u :=
    (List.forall_iff_forall_mem.mp pγ.1 u (Consecutive.left_mem huv)).1
  have hx : EvenFace x :=
    (List.forall_iff_forall_mem.mp pδ.1 x (Consecutive.left_mem hxy)).1
  rcases common_endpoint_of_even_diagonal_segment_intersection
      huvA.1 hu hxyA.1 hx ⟨hpuv, hpxy⟩ with h | h | h | h
  · exact ⟨u, Consecutive.left_mem huv, by simpa only [h] using Consecutive.left_mem hxy⟩
  · exact ⟨u, Consecutive.left_mem huv, by simpa only [h] using Consecutive.right_mem hxy⟩
  · exact ⟨v, Consecutive.right_mem huv, by simpa only [h] using Consecutive.left_mem hxy⟩
  · exact ⟨v, Consecutive.right_mem huv, by simpa only [h] using Consecutive.right_mem hxy⟩

/-- A signed path with unequal polygon winding at two trace points meets the
actual signed circuit at a vertex. -/
theorem exists_common_vertex_of_signedAgreementCircuit_of_winding_ne
    {h : (ℤ × ℤ) → ℤ} {κ τ : ℤ} {γ δ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) (pδ : SignedAgreementPath h τ δ)
    {p q : ℝ × ℝ} (hp : p ∈ PathTrace δ) (hq : q ∈ PathTrace δ)
    (hw : (agreementCircuitPolygon C).winding p ≠
      (agreementCircuitPolygon C).winding q) :
    ∃ z : ℤ × ℤ, z ∈ γ ∧ z ∈ δ := by
  obtain ⟨x, hxδ, hxC⟩ := nonempty_inter_pathTrace_boundary_of_winding_ne
    (agreementCircuitPolygon C) hp hq hw
  exact exists_common_vertex_of_signedAgreementPath_trace_intersection
    C.path pδ ⟨agreementCircuitPolygon_boundary_subset_pathTrace C hxC, hxδ⟩

/-- A positive signed agreement path cannot change winding across a negative
signed agreement circuit. -/
theorem winding_eq_of_negativeCircuit_positivePath
    {h : (ℤ × ℤ) → ℤ} {γ δ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h (-1) γ) (pδ : SignedAgreementPath h 1 δ)
    {p q : ℝ × ℝ} (hp : p ∈ PathTrace δ) (hq : q ∈ PathTrace δ) :
    (agreementCircuitPolygon C).winding p = (agreementCircuitPolygon C).winding q := by
  by_contra hw
  obtain ⟨z, hzγ, hzδ⟩ := exists_common_vertex_of_signedAgreementCircuit_of_winding_ne
    C pδ hp hq hw
  exact List.disjoint_left.mp (disjoint_signedAgreementPath_one_neg_one pδ C.path) hzδ hzγ

/-- A negative signed agreement path cannot change winding across a positive
signed agreement circuit. -/
theorem winding_eq_of_positiveCircuit_negativePath
    {h : (ℤ × ℤ) → ℤ} {γ δ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h 1 γ) (pδ : SignedAgreementPath h (-1) δ)
    {p q : ℝ × ℝ} (hp : p ∈ PathTrace δ) (hq : q ∈ PathTrace δ) :
    (agreementCircuitPolygon C).winding p = (agreementCircuitPolygon C).winding q := by
  by_contra hw
  obtain ⟨z, hzγ, hzδ⟩ := exists_common_vertex_of_signedAgreementCircuit_of_winding_ne
    C pδ hp hq hw
  exact List.disjoint_left.mp (disjoint_signedAgreementPath_one_neg_one C.path pδ) hzγ hzδ

/-- The trace of `δ` contains two points separated by the Jordan polygon `P`. -/
def WindingSeparated (P : Pick.LatticePolygon) (δ : List (ℤ × ℤ)) (p q : ℝ × ℝ) : Prop :=
  p ∈ PathTrace δ ∧ q ∈ PathTrace δ ∧ P.winding p ≠ P.winding q

/-- The polygon determined by a list already known to have circuit length.
It is independent of the normalized height and of the sign certificate. -/
def signedCircuitPolygon (γ : List (ℤ × ℤ)) (hγ : 5 ≤ γ.length) : Pick.LatticePolygon :=
  closedListPolygon γ.dropLast (by rw [List.length_dropLast]; omega)

/-- The fixed-list event in which a negative circuit and a positive path are
separated in winding. This event is proved empty below. -/
def negativeCircuitPositiveWindingEvent (γ : List (ℤ × ℤ)) (hγ : 5 ≤ γ.length)
    (δ : List (ℤ × ℤ)) (p q : ℝ × ℝ) : Set Environment :=
  {ω | ∃ _ : SignedAgreementCircuit (normalizedHeight ω) (-1) γ,
    SignedAgreementPath (normalizedHeight ω) 1 δ ∧
      WindingSeparated (signedCircuitPolygon γ hγ) δ p q}

/-- The dual fixed-list event with a positive circuit and a negative path. -/
def positiveCircuitNegativeWindingEvent (γ : List (ℤ × ℤ)) (hγ : 5 ≤ γ.length)
    (δ : List (ℤ × ℤ)) (p q : ℝ × ℝ) : Set Environment :=
  {ω | ∃ _ : SignedAgreementCircuit (normalizedHeight ω) 1 γ,
    SignedAgreementPath (normalizedHeight ω) (-1) δ ∧
      WindingSeparated (signedCircuitPolygon γ hγ) δ p q}

/-- Opposite signs make the negative-circuit/positive-path event impossible. -/
theorem negativeCircuitPositiveWindingEvent_eq_empty
    (γ : List (ℤ × ℤ)) (hγ : 5 ≤ γ.length) (δ : List (ℤ × ℤ)) (p q : ℝ × ℝ) :
    negativeCircuitPositiveWindingEvent γ hγ δ p q = ∅ := by
  ext ω
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨C, pδ, hp, hq, hw⟩
  exact hw (winding_eq_of_negativeCircuit_positivePath C pδ hp hq)

/-- Opposite signs also make the positive-circuit/negative-path event impossible. -/
theorem positiveCircuitNegativeWindingEvent_eq_empty
    (γ : List (ℤ × ℤ)) (hγ : 5 ≤ γ.length) (δ : List (ℤ × ℤ)) (p q : ℝ × ℝ) :
    positiveCircuitNegativeWindingEvent γ hγ δ p q = ∅ := by
  ext ω
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨C, pδ, hp, hq, hw⟩
  exact hw (winding_eq_of_positiveCircuit_negativePath C pδ hp hq)

/-- Exact mass consequence on every actual both-zero-winding finite torus
lift: the impossible joint event has zero measure. -/
theorem zeroWindingProbability_negativeCircuitPositiveWindingEvent
    (k : ℕ) (γ : List (ℤ × ℤ)) (hγ : 5 ≤ γ.length) (δ : List (ℤ × ℤ)) (p q : ℝ × ℝ) :
    (zeroWindingProbability k : Measure Environment)
      (negativeCircuitPositiveWindingEvent γ hγ δ p q) = 0 := by
  rw [negativeCircuitPositiveWindingEvent_eq_empty, measure_empty]

/-- The same exact zero-mass conclusion in the dual sign orientation. -/
theorem zeroWindingProbability_positiveCircuitNegativeWindingEvent
    (k : ℕ) (γ : List (ℤ × ℤ)) (hγ : 5 ≤ γ.length) (δ : List (ℤ × ℤ)) (p q : ℝ × ℝ) :
    (zeroWindingProbability k : Measure Environment)
      (positiveCircuitNegativeWindingEvent γ hγ δ p q) = 0 := by
  rw [positiveCircuitNegativeWindingEvent_eq_empty, measure_empty]

/-- The obstruction persists after conditioning on any event `E`, including a
remote revealed event. No positivity or independence of `E` is needed for
this deterministic disjointness conclusion. -/
theorem cond_zeroWindingProbability_negativeCircuitPositiveWindingEvent
    (k : ℕ) (E : Set Environment) (γ : List (ℤ × ℤ)) (hγ : 5 ≤ γ.length)
    (δ : List (ℤ × ℤ)) (p q : ℝ × ℝ) :
    ((zeroWindingProbability k : Measure Environment)[|E])
      (negativeCircuitPositiveWindingEvent γ hγ δ p q) = 0 := by
  rw [negativeCircuitPositiveWindingEvent_eq_empty, measure_empty]

/-- The arbitrary-conditioning obstruction in the dual sign orientation. -/
theorem cond_zeroWindingProbability_positiveCircuitNegativeWindingEvent
    (k : ℕ) (E : Set Environment) (γ : List (ℤ × ℤ)) (hγ : 5 ≤ γ.length)
    (δ : List (ℤ × ℤ)) (p q : ℝ × ℝ) :
    ((zeroWindingProbability k : Measure Environment)[|E])
      (positiveCircuitNegativeWindingEvent γ hγ δ p q) = 0 := by
  rw [positiveCircuitNegativeWindingEvent_eq_empty, measure_empty]

end SquareIce.PartialCircuitBlocking
