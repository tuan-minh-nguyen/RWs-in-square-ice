import SquareIce.TorusLimit.E8WindowExchange
import SquareIce.TorusLimit.DKKLMPolarWeight

/-!
# Weighted exchange with a homogeneous E8 boundary

The even diagonal in a square crossed by the boundary is open. Its
contribution to the weight is one. Other squares inherit their factors
from the state contributing their heights and open edge.
-/

open scoped BigOperators NNReal
open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

variable {L : ℕ} [NeZero L]

/-- The homogeneous height boundary with open even diagonals across
squares whose odd diagonal has one endpoint inside and one outside. -/
def E8WindowBoundary (D : PolarDomain L) (a : State L) : Prop :=
  E8HomogeneousBoundary D (gaugeHeight a.1) ∧ ∀ q, D.CrossingSquare q → q ∈ a.2

/-- Exchange the interior height and open edges, keeping the exterior
height and open edges of the first state. -/
noncomputable def windowSpliceState {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a b : State L) (ha : E8WindowBoundary D a) (hb : E8WindowBoundary D b) : State L := by
  classical
  exact (windowSplice hD a.1 b.1 ha.1 hb.1,
    Finset.univ.filter fun q => if D.InsideSquare q then q ∈ b.2 else q ∈ a.2)

theorem mem_windowSpliceState_edges {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    {a b : State L} (ha : E8WindowBoundary D a) (hb : E8WindowBoundary D b)
    (q : Vertex L) [Decidable (D.InsideSquare q)] :
    q ∈ (windowSpliceState hD a b ha hb).2 ↔ if D.InsideSquare q then q ∈ b.2 else q ∈ a.2 := by
  classical
  by_cases hq : D.InsideSquare q <;> simp [windowSpliceState, hq]

theorem gaugeHeight_windowSpliceState {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    {a b : State L} (ha : E8WindowBoundary D a) (hb : E8WindowBoundary D b) :
    gaugeHeight (windowSpliceState hD a b ha hb).1 = windowSpliceHeight D a.1 b.1 :=
  gaugeHeight_windowSplice hD a.1 b.1 ha.1 hb.1

theorem gaugeHeight_windowSpliceState_outside {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    {a b : State L} (ha : E8WindowBoundary D a) (hb : E8WindowBoundary D b)
    {x : Lattice} (hx : ¬ D.Inside x) :
    gaugeHeight (windowSpliceState hD a b ha hb).1 x = gaugeHeight a.1 x := by
  rw [gaugeHeight_windowSpliceState hD ha hb, windowSpliceHeight_outside _ _ _ hx]

theorem windowLevel_windowSpliceState {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    {a b : State L} (ha : E8WindowBoundary D a) (hb : E8WindowBoundary D b) :
    windowLevel D (gaugeHeight (windowSpliceState hD a b ha hb).1) = windowLevel D (gaugeHeight a.1) := by
  have h := D.boundary_outside (vertexRep L (vertexMod L D.plusFace)) (by
    rw [vertexMod_vertexRep, D.plus_sign]
    decide)
  exact gaugeHeight_windowSpliceState_outside hD ha hb h

omit [NeZero L] in
private theorem not_inside_crossingSquare {D : PolarDomain L} {q : Vertex L}
    (h : D.CrossingSquare q) : ¬ D.InsideSquare q := fun hi => (h.mp hi.1) hi.2

theorem e8WindowBoundary_windowSpliceState {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    {a b : State L} (ha : E8WindowBoundary D a) (hb : E8WindowBoundary D b) :
    E8WindowBoundary D (windowSpliceState hD a b ha hb) := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [windowLevel_windowSpliceState hD ha hb]
    exact ha.1.level_dvd
  · intro v hv
    have hout := D.boundary_outside (vertexRep L v) (by rwa [vertexMod_vertexRep])
    rw [gaugeHeight_windowSpliceState_outside hD ha hb hout, windowLevel_windowSpliceState hD ha hb]
    exact ha.1.level_eq v hv
  · intro q hq
    rw [mem_windowSpliceState_edges hD ha hb, if_neg (not_inside_crossingSquare hq)]
    exact ha.2 q hq

theorem zeroWindingEvent_windowSpliceState_iff {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    {a b : State L} (ha : E8WindowBoundary D a) (hb : E8WindowBoundary D b) :
    windowSpliceState hD a b ha hb ∈ zeroWindingEvent L ↔ a ∈ zeroWindingEvent L :=
  zeroWinding_windowSplice_iff hD a.1 b.1 ha.1 hb.1

/-- The homogeneous boundary together with any prescribed open edges. -/
def e8OpenBoundaryEvent (D : PolarDomain L) (K : Set (Vertex L)) : Set (State L) :=
  {a | E8WindowBoundary D a ∧ ∀ q ∈ K, q ∈ a.2}

omit [NeZero L] in
@[simp] theorem e8OpenBoundaryEvent_empty (D : PolarDomain L) :
    e8OpenBoundaryEvent D ∅ = {a | E8WindowBoundary D a} := by
  ext a
  simp [e8OpenBoundaryEvent]

/-- An edge required open in both states stays open for either choice
in the exchange. -/
theorem windowSpliceState_mem_e8OpenBoundaryEvent {D : PolarDomain L} {K : Set (Vertex L)}
    (hD : InteriorInFundamentalSquare D) {a b : State L}
    (ha : a ∈ e8OpenBoundaryEvent D K) (hb : b ∈ e8OpenBoundaryEvent D K) :
    windowSpliceState hD a b ha.1 hb.1 ∈ e8OpenBoundaryEvent D K := by
  classical
  refine ⟨e8WindowBoundary_windowSpliceState hD ha.1 hb.1, fun q hq => ?_⟩
  rw [mem_windowSpliceState_edges hD ha.1 hb.1]
  split
  · exact hb.2 q hq
  · exact ha.2 q hq

omit [NeZero L] in
theorem oddFace_oddDiagonal (x : Lattice) : OddFace (oddDiagonal x).1 ∧ OddFace (oddDiagonal x).2 := by
  by_cases hx : EvenFace x
  · simp only [oddDiagonal, if_pos hx]
    exact ⟨oddFace_of_even_adjacent (Or.inl rfl) hx, oddFace_of_even_adjacent
      (Or.inr (Or.inr (Or.inl rfl))) hx⟩
  · simp only [oddDiagonal, if_neg hx]
    have ho : OddFace x := Int.not_even_iff_odd.mp hx
    exact ⟨ho, oddFace_of_diagonal (Or.inl rfl) ho⟩

omit [NeZero L] in
theorem oddDiagonal_adjacent_evenDiagonal (x : Lattice) :
    (Adjacent (oddDiagonal x).1 (evenDiagonal x).1 ∧ Adjacent (oddDiagonal x).1 (evenDiagonal x).2) ∧
      (Adjacent (oddDiagonal x).2 (evenDiagonal x).1 ∧ Adjacent (oddDiagonal x).2 (evenDiagonal x).2) := by
  by_cases hx : EvenFace x
  · simp only [oddDiagonal, evenDiagonal, if_pos hx]
    exact ⟨⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl (by abel)))⟩,
      ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inl (by abel)⟩⟩
  · simp only [oddDiagonal, evenDiagonal, if_neg hx]
    exact ⟨⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩,
      ⟨Or.inr (Or.inr (Or.inr (by abel))), Or.inr (Or.inl (by abel))⟩⟩

omit [NeZero L] in
theorem outside_of_adjacent_odd {D : PolarDomain L} {x y : Lattice}
    (hxy : Adjacent x y) (hOdd : OddFace x) (hx : ¬ D.Inside x) : ¬ D.Inside y := by
  intro hy
  exact not_evenFace_of_oddFace hOdd (D.boundary_even x (D.adjacent_boundary y x (adjacent_symm hxy) hy hx))

theorem evenAgreements_iff_gaugeHeight (a : State L) (q : Vertex L) :
    q ∈ evenAgreements a.1.1.1 ↔ gaugeHeight a.1 (evenDiagonal (vertexRep L q)).1 =
      gaugeHeight a.1 (evenDiagonal (vertexRep L q)).2 := by
  simp [evenAgreements, gaugeHeight]

private theorem oddAgreements_iff_gaugeHeight (a : State L) (q : Vertex L) :
    q ∈ oddAgreements a.1.1.1 ↔ gaugeHeight a.1 (oddDiagonal (vertexRep L q)).1 =
      gaugeHeight a.1 (oddDiagonal (vertexRep L q)).2 := by
  simp [oddAgreements, gaugeHeight]

private noncomputable def windowSquareWeight (c : ℝ≥0) (a : State L) (q : Vertex L) : ℝ≥0 :=
  auxiliarySquareWeight c (evenAgreements a.1.1.1) (oddAgreements a.1.1.1) a.2 q

private theorem stateWeight_eq_prod_windowSquareWeight (c : ℝ≥0) (a : State L) :
    stateWeight c a = ∏ q, windowSquareWeight c a q := auxiliaryWeight_eq_prod c _ _ _

private theorem windowSquareWeight_splice_inside {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) {a b : State L} (ha : E8WindowBoundary D a) (hb : E8WindowBoundary D b)
    {q : Vertex L} (hq : D.InsideSquare q) :
    windowSquareWeight c (windowSpliceState hD a b ha hb) q = windowSquareWeight c b q := by
  classical
  let z := vertexRep L q
  have hs := oddDiagonal_adjacent_evenDiagonal z
  have h₁ := windowSpliceHeight_sub_of_adjacent_inside hD a.1 b.1 ha.1 hb.1 hs.1.1 hq.1
  have h₂ := windowSpliceHeight_sub_of_adjacent_inside hD a.1 b.1 ha.1 hb.1 hs.1.2 hq.1
  have h₃ := windowSpliceHeight_sub_of_adjacent_inside hD a.1 b.1 ha.1 hb.1 hs.2.1 hq.2
  have he : windowSpliceHeight D a.1 b.1 (evenDiagonal z).1 =
      windowSpliceHeight D a.1 b.1 (evenDiagonal z).2 ↔
      gaugeHeight b.1 (evenDiagonal z).1 = gaugeHeight b.1 (evenDiagonal z).2 := by omega
  have ho : windowSpliceHeight D a.1 b.1 (oddDiagonal z).1 =
      windowSpliceHeight D a.1 b.1 (oddDiagonal z).2 ↔
      gaugeHeight b.1 (oddDiagonal z).1 = gaugeHeight b.1 (oddDiagonal z).2 := by omega
  simp only [windowSquareWeight, auxiliarySquareWeight, evenAgreements_iff_gaugeHeight,
    oddAgreements_iff_gaugeHeight, gaugeHeight_windowSpliceState hD ha hb, he, ho,
    mem_windowSpliceState_edges hD ha hb, if_pos hq, z]

private theorem windowSquareWeight_splice_outside {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) {a b : State L} (ha : E8WindowBoundary D a) (hb : E8WindowBoundary D b)
    {q : Vertex L} (h₁ : ¬ D.Inside (oddDiagonal (vertexRep L q)).1)
    (h₂ : ¬ D.Inside (oddDiagonal (vertexRep L q)).2) :
    windowSquareWeight c (windowSpliceState hD a b ha hb) q = windowSquareWeight c a q := by
  classical
  let z := vertexRep L q
  have he₁ := outside_of_adjacent_odd (oddDiagonal_adjacent_evenDiagonal z).1.1 (oddFace_oddDiagonal z).1 h₁
  have he₂ := outside_of_adjacent_odd (oddDiagonal_adjacent_evenDiagonal z).1.2 (oddFace_oddDiagonal z).1 h₁
  dsimp only [z] at he₁ he₂
  have hn : ¬ D.InsideSquare q := fun hi => h₁ hi.1
  simp only [windowSquareWeight, auxiliarySquareWeight, evenAgreements_iff_gaugeHeight, oddAgreements_iff_gaugeHeight,
    gaugeHeight_windowSpliceState_outside hD ha hb h₁, gaugeHeight_windowSpliceState_outside hD ha hb h₂,
    gaugeHeight_windowSpliceState_outside hD ha hb he₁, gaugeHeight_windowSpliceState_outside hD ha hb he₂,
    mem_windowSpliceState_edges hD ha hb, if_neg hn]

private theorem windowSquareWeight_crossing {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) {a : State L} (ha : E8WindowBoundary D a)
    {q : Vertex L} (hq : D.CrossingSquare q) :
    windowSquareWeight c a q = 1 := by
  classical
  let z := vertexRep L q
  have h := oddDiagonal_adjacent_evenDiagonal z
  have hOdd := oddFace_oddDiagonal z
  have he : gaugeHeight a.1 (evenDiagonal z).1 = gaugeHeight a.1 (evenDiagonal z).2 := by
    by_cases h₁ : D.Inside (oddDiagonal z).1
    · have h₂ := hq.mp h₁
      exact gaugeHeight_eq_of_outside_adjacent_inside hD a.1 ha.1 h.1.1 h.1.2 h₁
        (outside_of_adjacent_odd h.2.1 hOdd.2 h₂) (outside_of_adjacent_odd h.2.2 hOdd.2 h₂)
    · have h₂ : D.Inside (oddDiagonal z).2 := not_not.mp (mt hq.mpr h₁)
      exact gaugeHeight_eq_of_outside_adjacent_inside hD a.1 ha.1 h.2.1 h.2.2 h₂
        (outside_of_adjacent_odd h.1.1 hOdd.1 h₁) (outside_of_adjacent_odd h.1.2 hOdd.1 h₁)
  simp [windowSquareWeight, auxiliarySquareWeight, ha.2 q hq, (evenAgreements_iff_gaugeHeight a q).mpr he]

/-- The two exchanges preserve the product of the actual E8 weights. -/
theorem stateWeight_mul_windowSpliceState {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) {a b : State L} (ha : E8WindowBoundary D a) (hb : E8WindowBoundary D b) :
    stateWeight c (windowSpliceState hD a b ha hb) * stateWeight c (windowSpliceState hD b a hb ha) =
      stateWeight c a * stateWeight c b := by
  classical
  simp only [stateWeight_eq_prod_windowSquareWeight, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q _
  have cross (hq : D.CrossingSquare q) :
      windowSquareWeight c (windowSpliceState hD a b ha hb) q *
          windowSquareWeight c (windowSpliceState hD b a hb ha) q =
        windowSquareWeight c a q * windowSquareWeight c b q := by
    rw [windowSquareWeight_crossing hD c ha hq, windowSquareWeight_crossing hD c hb hq,
      windowSquareWeight_crossing hD c (e8WindowBoundary_windowSpliceState hD ha hb) hq,
      windowSquareWeight_crossing hD c (e8WindowBoundary_windowSpliceState hD hb ha) hq]
  by_cases h₁ : D.Inside (oddDiagonal (vertexRep L q)).1 <;>
    by_cases h₂ : D.Inside (oddDiagonal (vertexRep L q)).2
  · rw [windowSquareWeight_splice_inside hD c ha hb ⟨h₁, h₂⟩,
      windowSquareWeight_splice_inside hD c hb ha ⟨h₁, h₂⟩, mul_comm]
  · exact cross (iff_of_true h₁ h₂)
  · exact cross (iff_of_false h₁ (not_not_intro h₂))
  · rw [windowSquareWeight_splice_outside hD c ha hb h₁ h₂,
      windowSquareWeight_splice_outside hD c hb ha h₁ h₂]

end SquareIce.TorusLimit.DKKLMAuxiliary
