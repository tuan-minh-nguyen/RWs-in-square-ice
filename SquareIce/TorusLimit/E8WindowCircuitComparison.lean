import SquareIce.TorusLimit.E8WindowAssociation

/-!
# Comparison of negative open edge events

A candidate circuit may use negative open edges and prescribed edges
in the explored region. We prove a comparison under the actual law with
both windings zero and a homogeneous positive boundary.
-/

open scoped ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume ProjectedSignedLaw Lemma18_5Transport

variable {L : ℕ} [NeZero L]

/-- Some set in the family consists of negative open or prescribed edges. -/
def negativeOpenFamilyEvent (F : Set (Finset (Vertex L))) (J : Finset (Vertex L)) :
    Set (TorusSignedState L) :=
  {z | ∃ K ∈ F, ∀ q ∈ K, q ∈ J ∨ (OrderDual.ofDual z.2.2) q = true}

omit [NeZero L] in
theorem negativeOpenFamilyEvent_decreasing (F : Set (Finset (Vertex L))) (J : Finset (Vertex L))
    ⦃s t : TorusSignedState L⦄ (hst : EvenSignedLE s t) (ht : t ∈ negativeOpenFamilyEvent F J) :
    s ∈ negativeOpenFamilyEvent F J := by
  obtain ⟨K, hK, ht⟩ := ht
  refine ⟨K, hK, fun q hq => (ht q hq).imp_right ?_⟩
  intro hopen
  have hle : (OrderDual.ofDual t.2.2) q ≤ (OrderDual.ofDual s.2.2) q := hst.2.2 q
  rw [hopen] at hle
  exact le_antisymm (by simp) hle

theorem mem_e8SignedEvent_negativeOpenFamilyEvent_iff (F : Set (Finset (Vertex L)))
    (J : Finset (Vertex L)) (a : State L) :
    a ∈ e8SignedEvent (negativeOpenFamilyEvent F J) ↔
      ∃ K ∈ F, ∀ q ∈ K, q ∈ J ∨ q ∈ spinSignedOpenEdges (torusSpin a.1) a.2 false := by
  change (∃ K ∈ F, ∀ q ∈ K, q ∈ J ∨ decide (q ∈ spinSignedOpenEdges (torusSpin a.1) a.2 false) = true) ↔ _
  simp only [decide_eq_true_eq]

theorem spinEvenEndpoints_inside_or_marked {D : PolarDomain L} {q : Vertex L}
    (hq : D.InsideSquare q ∨ D.CrossingSquare q) :
    ((spinEvenEndpoints L q).1 ∈ D.interior ∨ D.boundarySign (spinEvenEndpoints L q).1 ≠ none) ∧
    ((spinEvenEndpoints L q).2 ∈ D.interior ∨ D.boundarySign (spinEvenEndpoints L q).2 ≠ none) := by
  classical
  have endpoint {x y : Lattice} (hxy : Adjacent x y) (hx : D.Inside x) :
      vertexMod L y ∈ D.interior ∨ D.boundarySign (vertexMod L y) ≠ none := by
    by_cases hy : D.Inside y
    · exact Or.inl hy
    · exact Or.inr (D.adjacent_boundary x y hxy hx hy)
  let z := vertexRep L q
  have hdiag := oddDiagonal_adjacent_evenDiagonal z
  change (vertexMod L (evenDiagonal z).1 ∈ D.interior ∨
      D.boundarySign (vertexMod L (evenDiagonal z).1) ≠ none) ∧
    (vertexMod L (evenDiagonal z).2 ∈ D.interior ∨
      D.boundarySign (vertexMod L (evenDiagonal z).2) ≠ none)
  by_cases h : D.Inside (oddDiagonal z).1
  · exact ⟨endpoint hdiag.1.1 h, endpoint hdiag.1.2 h⟩
  · have h' : D.Inside (oddDiagonal z).2 := by
      rcases hq with hi | hc
      · exact hi.2
      · exact not_not.mp (mt hc.mpr h)
    exact ⟨endpoint hdiag.2.1 h', endpoint hdiag.2.2 h'⟩

/-- Only the open status of edges outside the prescribed set is read
from the state. -/
theorem isE8WindowInteriorEvent_negativeOpenFamilyEvent {D : PolarDomain L} (hL : Even L)
    (F : Set (Finset (Vertex L))) (J : Finset (Vertex L))
    (hF : ∀ K ∈ F, ∀ q ∈ K, q ∉ J → D.InsideSquare q ∨ D.CrossingSquare q) :
    IsE8WindowInteriorEvent D (e8SignedEvent (negativeOpenFamilyEvent F J)) := by
  classical
  intro a b _ _ hspin he
  rw [mem_e8SignedEvent_negativeOpenFamilyEvent_iff, mem_e8SignedEvent_negativeOpenFamilyEvent_iff]
  apply exists_congr
  intro K
  apply and_congr_right
  intro hK
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  by_cases hJ : q ∈ J
  · simp [hJ]
  · have hi := hF K hK q hq hJ
    have hv := spinEvenEndpoints_inside_or_marked hi
    have h₁ := hspin _ (evenFace_spinEvenEndpoints_fst hL q) hv.1
    have h₂ := hspin _ (evenFace_spinEvenEndpoints_snd hL q) hv.2
    simp only [hJ, false_or, spinSignedOpenEdges, Finset.mem_filter, he q hi, h₁, h₂]

/-- Under the homogeneous positive boundary, adding prescribed edges to
the candidates and conditioning on fixed negative open edges both
increase the conditional circuit probability. -/
theorem zeroWindingPMF_window_negativeOpenFamily_comparison [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) (hc : 1 ≤ c) (hC : CrossingBoundaryConnected D)
    (F : Set (Finset (Vertex L))) (J H : Finset (Vertex L))
    (hF : ∀ K ∈ F, ∀ q ∈ K, D.InsideSquare q ∨ D.CrossingSquare q)
    (hH : ∀ q ∈ H, D.InsideSquare q ∨ D.CrossingSquare q) :
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let Q : Set (ZeroWindingState L) := includeZeroWinding ⁻¹' {a | E8WindowBoundary D a}
    let U := includeZeroWinding ⁻¹' e8SignedEvent (negativeOpenFamilyEvent F ∅)
    let V := includeZeroWinding ⁻¹' e8SignedEvent (negativeOpenFamilyEvent F J)
    let B := includeZeroWinding ⁻¹' e8SignedEvent (negativeOpenFamilyEvent {H} ∅)
    0 < p (Q ∩ B) → p (Q ∩ U) / p Q ≤ p (Q ∩ (V ∩ B)) / p (Q ∩ B) := by
  dsimp only
  intro hpos
  have hU := isE8WindowInteriorEvent_negativeOpenFamilyEvent hL F ∅ (fun K hK q hq _ => hF K hK q hq)
  have hB := isE8WindowInteriorEvent_negativeOpenFamilyEvent (D := D) hL {H} ∅ (by
    rintro K hK q hq _
    exact hH q ((Set.mem_singleton_iff.mp hK) ▸ hq))
  have hcomparison := zeroWindingPMF_window_decreasing_comparison hL hD hC c hc
    (negativeOpenFamilyEvent_decreasing F ∅) (negativeOpenFamilyEvent_decreasing {H} ∅) hU hB hpos
  apply hcomparison.trans
  apply ENNReal.div_le_div_right (measure_mono _)
  intro a ha
  refine ⟨ha.1, ?_, ha.2.2⟩
  have haU := ha.2.1
  change includeZeroWinding a ∈ e8SignedEvent (negativeOpenFamilyEvent F ∅) at haU
  change includeZeroWinding a ∈ e8SignedEvent (negativeOpenFamilyEvent F J)
  rw [mem_e8SignedEvent_negativeOpenFamilyEvent_iff] at haU ⊢
  obtain ⟨K, hK, h⟩ := haU
  exact ⟨K, hK, fun q hq => Or.inr ((h q hq).resolve_left (Finset.notMem_empty q))⟩

end SquareIce.TorusLimit.DKKLMAuxiliary
