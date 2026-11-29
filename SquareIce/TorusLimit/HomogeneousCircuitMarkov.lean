import SquareIce.TorusLimit.DKKLMPolarMarkov
import SquareIce.TorusLimit.WiredRadiusCalibration
import SquareIce.TorusLimit.DKKLMOddGraphs

/-!
# Homogeneous-boundary exchange on the both-zero-winding carrier

A polar boundary has two levels differing by two. The one-sign circuit
boundary used after (330) instead has one level, divisible by four, on every
marked boundary face. This file supplies that missing deterministic exchange
on the actual `ZeroWindingState` carrier. It does not assert an RSW or circuit
lower bound.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous

open InfiniteVolume

variable {L : ℕ}

/-- One positive height level on every marked face of a geometric polar
window. The window's two sign labels are only geometric bookkeeping here. -/
structure BoundaryHeight (D : PolarDomain L) (h : Lattice → ℤ) : Prop where
  level_dvd : (4 : ℤ) ∣ h D.plusFace
  level_eq : ∀ x, D.boundarySign (vertexMod L x) ≠ none → h x = h D.plusFace

lemma level_at_minus {D : PolarDomain L} {h : Lattice → ℤ}
    (hh : BoundaryHeight D h) : h D.minusFace = h D.plusFace :=
  hh.level_eq D.minusFace (D.minus_sign.trans_ne (by decide))

lemma polarAlign_eq_translate {D : PolarDomain L} {h k : Lattice → ℤ}
    (hh : BoundaryHeight D h) (hk : BoundaryHeight D k) (r : ℤ) :
    polarAlign D h k r = h D.plusFace + (r - k D.plusFace) := by
  unfold polarAlign
  rw [if_pos (by rw [level_at_minus hh, level_at_minus hk]; ring)]

lemma polarAlign_boundary_of_homogeneous {D : PolarDomain L} {h k : Lattice → ℤ}
    (hh : BoundaryHeight D h) (hk : BoundaryHeight D k) {x : Lattice}
    (hx : D.boundarySign (vertexMod L x) ≠ none) : polarAlign D h k (k x) = h x := by
  rw [polarAlign_eq_translate hh hk, hk.level_eq x hx, hh.level_eq x hx]
  ring

lemma evenSpin_polarAlign_of_homogeneous {D : PolarDomain L} {h k : Lattice → ℤ}
    (hh : BoundaryHeight D h) (hk : BoundaryHeight D k) {x : Lattice}
    (hx : Even (k x)) : evenSpin (fun y => polarAlign D h k (k y)) x = evenSpin k x := by
  obtain ⟨a, ha⟩ := hh.level_dvd
  obtain ⟨b, hb⟩ := hk.level_dvd
  obtain ⟨r, hr⟩ := hx
  change signPow (polarAlign D h k (k x) / 2) = signPow (k x / 2)
  rw [polarAlign_eq_translate hh hk]
  have he : ((h D.plusFace + (k x - k D.plusFace)) / 2) % 2 = (k x / 2) % 2 := by
    omega
  rcases Int.even_or_odd (k x / 2) with hs | hs
  · rw [signPow_of_even hs, signPow_of_even (Int.even_iff.mpr (he.trans (Int.even_iff.mp hs)))]
  · rw [signPow_of_odd hs, signPow_of_odd (Int.odd_iff.mpr (he.trans (Int.odd_iff.mp hs)))]

lemma oneLipschitz_polarSpliceHeight_of_homogeneous {D : PolarDomain L} {h k : Lattice → ℤ}
    (hh : OneLipschitz h) (hk : OneLipschitz k)
    (hp : BoundaryHeight D h) (kp : BoundaryHeight D k) :
    OneLipschitz (polarSpliceHeight D h k) := by
  intro x y hxy
  have mixed (x y : Lattice) (hxy : Adjacent x y) (hx : D.Inside x) (hy : ¬ D.Inside y) :
      |polarSpliceHeight D h k x - polarSpliceHeight D h k y| = 1 := by
    have hyb := D.adjacent_boundary x y hxy hx hy
    rw [polarSpliceHeight_inside h k hx, polarSpliceHeight_outside h k hy,
      ← polarAlign_boundary_of_homogeneous hp kp hyb, polarAlign_abs_sub]
    exact hk x y hxy
  by_cases hx : D.Inside x <;> by_cases hy : D.Inside y
  · rw [polarSpliceHeight_inside h k hx, polarSpliceHeight_inside h k hy, polarAlign_abs_sub]
    exact hk x y hxy
  · exact mixed x y hxy hx hy
  · rw [abs_sub_comm]
    exact mixed y x (adjacent_symm hxy) hy hx
  · rw [polarSpliceHeight_outside h k hx, polarSpliceHeight_outside h k hy]
    exact hh x y hxy

lemma boundaryHeight_polarSpliceHeight {D : PolarDomain L} {h k : Lattice → ℤ}
    (hp : BoundaryHeight D h) : BoundaryHeight D (polarSpliceHeight D h k) := by
  have hp' := polarSpliceHeight_boundary h k (D.plus_sign.trans_ne (by decide))
  refine ⟨?_, ?_⟩
  · rw [hp']
    exact hp.level_dvd
  · intro x hx
    rw [polarSpliceHeight_boundary h k hx, hp']
    exact hp.level_eq x hx

variable [NeZero L]

private lemma even_twoGaugeHeight (a : ZeroWindingEnvironment L × Bool) {x : Lattice}
    (hx : EvenFace x) : Even (twoGaugeHeight a x) := by
  have h := even_height (zeroWindingHeight a.1).1.2.1 (zeroWindingHeight a.1).1.2.2 hx
  rcases a with ⟨ω, g⟩
  cases g
  · simpa only [twoGaugeHeight_apply_false] using h
  · rw [twoGaugeHeight_apply_true]
    exact h.add (by decide)

private lemma polarSpliceHeight_period (D : PolarDomain L)
    (a b : ZeroWindingEnvironment L × Bool) (x v : Lattice) (hv : vertexMod L v = 0)
    (ha : twoGaugeHeight a (x + v) = twoGaugeHeight a x)
    (hb : twoGaugeHeight b (x + v) = twoGaugeHeight b x) :
    polarSpliceHeight D (twoGaugeHeight a) (twoGaugeHeight b) (x + v) =
      polarSpliceHeight D (twoGaugeHeight a) (twoGaugeHeight b) x := by
  classical
  have hmem : D.Inside (x + v) ↔ D.Inside x := by simp [PolarDomain.Inside, hv]
  simp [polarSpliceHeight, hmem, ha, hb]

private noncomputable def spliceTorusHeight {D : PolarDomain L}
    (a b : ZeroWindingEnvironment L × Bool)
    (ha : BoundaryHeight D (twoGaugeHeight a)) (hb : BoundaryHeight D (twoGaugeHeight b)) :
    TorusHeight L := by
  let f := polarSpliceHeight D (twoGaugeHeight a) (twoGaugeHeight b)
  let h : NormalizedHeight := ⟨fun x => f x - twoGaugeOffset a.2, by
    dsimp only [f]
    rw [polarSpliceHeight_outside _ _ D.origin_outside, twoGaugeHeight_zero, sub_self], by
    intro x y hxy
    rw [sub_sub_sub_cancel_right]
    exact oneLipschitz_polarSpliceHeight_of_homogeneous (oneLipschitz_twoGaugeHeight a)
      (oneLipschitz_twoGaugeHeight b) ha hb x y hxy⟩
  refine ⟨h, fun x => ⟨?_, ?_⟩⟩
  · change f (x + ((L : ℤ), 0)) - twoGaugeOffset a.2 = f x - twoGaugeOffset a.2
    dsimp only [f]
    rw [polarSpliceHeight_period D a b _ _ (by simp [vertexMod])
      (twoGaugeHeight_horizontal_period a x) (twoGaugeHeight_horizontal_period b x)]
  · change f (x + (0, (L : ℤ))) - twoGaugeOffset a.2 = f x - twoGaugeOffset a.2
    dsimp only [f]
    rw [polarSpliceHeight_period D a b _ _ (by simp [vertexMod])
      (twoGaugeHeight_vertical_period a x) (twoGaugeHeight_vertical_period b x)]

/-- Exchange interior heights on a homogeneous positive boundary. -/
noncomputable def splice {D : PolarDomain L} (a b : ZeroWindingEnvironment L × Bool)
    (ha : BoundaryHeight D (twoGaugeHeight a)) (hb : BoundaryHeight D (twoGaugeHeight b)) :
    ZeroWindingEnvironment L × Bool :=
  (zeroWindingEnvironmentOfHeight L (spliceTorusHeight a b ha hb), a.2)

lemma twoGaugeHeight_splice {D : PolarDomain L} (a b : ZeroWindingEnvironment L × Bool)
    (ha : BoundaryHeight D (twoGaugeHeight a)) (hb : BoundaryHeight D (twoGaugeHeight b)) :
    twoGaugeHeight (splice a b ha hb) = polarSpliceHeight D (twoGaugeHeight a) (twoGaugeHeight b) := by
  funext x
  exact (congrArg (fun h : TorusHeight L => h.1.1 x + twoGaugeOffset a.2)
    (zeroWindingHeight_environmentOfHeight L (spliceTorusHeight a b ha hb))).trans
      (sub_add_cancel _ _)

lemma evenSpin_splice_inside {D : PolarDomain L} (a b : ZeroWindingEnvironment L × Bool)
    (ha : BoundaryHeight D (twoGaugeHeight a)) (hb : BoundaryHeight D (twoGaugeHeight b))
    {x : Lattice} (hx : EvenFace x) (hi : D.Inside x) :
    evenSpin (twoGaugeHeight (splice a b ha hb)) x = evenSpin (twoGaugeHeight b) x := by
  rw [twoGaugeHeight_splice]
  change signPow (polarSpliceHeight D (twoGaugeHeight a) (twoGaugeHeight b) x / 2) = _
  rw [polarSpliceHeight_inside _ _ hi]
  exact evenSpin_polarAlign_of_homogeneous ha hb (even_twoGaugeHeight b hx)

end SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous

namespace SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous

open InfiniteVolume

variable {L : ℕ} [NeZero L]

/-- A one-level height boundary together with the canonical crossing-square
open-edge condition. -/
def Boundary (D : PolarDomain L) (a : ZeroWindingState L) : Prop :=
  BoundaryHeight D (twoGaugeHeight a.1) ∧ PolarBoundaryEdges D a

/-- Exchange interior heights and interior auxiliary edges. -/
noncomputable def spliceState {D : PolarDomain L} (a b : ZeroWindingState L)
    (ha : Boundary D a) (hb : Boundary D b) : ZeroWindingState L := by
  classical
  exact (splice a.1 b.1 ha.1 hb.1,
    Finset.univ.filter fun x => if D.InsideSquare x then x ∈ b.2 else x ∈ a.2)

lemma mem_spliceState_edges {D : PolarDomain L} {a b : ZeroWindingState L}
    (ha : Boundary D a) (hb : Boundary D b) (x : Vertex L) [Decidable (D.InsideSquare x)] :
    x ∈ (spliceState a b ha hb).2 ↔ if D.InsideSquare x then x ∈ b.2 else x ∈ a.2 := by
  classical
  by_cases hx : D.InsideSquare x <;> simp [spliceState, hx]

lemma twoGaugeHeight_spliceState {D : PolarDomain L} {a b : ZeroWindingState L}
    (ha : Boundary D a) (hb : Boundary D b) :
    twoGaugeHeight (spliceState a b ha hb).1 =
      polarSpliceHeight D (twoGaugeHeight a.1) (twoGaugeHeight b.1) :=
  twoGaugeHeight_splice a.1 b.1 ha.1 hb.1

private lemma odd_faces_of_oddDiagonal (x : Lattice) :
    OddFace (oddDiagonal x).1 ∧ OddFace (oddDiagonal x).2 := by
  by_cases hx : EvenFace x
  · simp only [oddDiagonal, if_pos hx]
    exact ⟨oddFace_of_even_adjacent (Or.inl rfl) hx,
      oddFace_of_even_adjacent (Or.inr (Or.inr (Or.inl rfl))) hx⟩
  · simp only [oddDiagonal, if_neg hx]
    have ho : OddFace x := Int.not_even_iff_odd.mp hx
    exact ⟨ho, oddFace_of_diagonal (Or.inl rfl) ho⟩

private lemma adjacent_diagonals (x : Lattice) :
    (Adjacent (evenDiagonal x).1 (oddDiagonal x).1 ∧
      Adjacent (evenDiagonal x).1 (oddDiagonal x).2) ∧
    (Adjacent (evenDiagonal x).2 (oddDiagonal x).1 ∧
      Adjacent (evenDiagonal x).2 (oddDiagonal x).2) := by
  by_cases hx : EvenFace x
  · simp only [evenDiagonal, oddDiagonal, if_pos hx]
    exact ⟨⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩,
      ⟨Or.inr (Or.inr (Or.inr (by abel))), Or.inr (Or.inl (by abel))⟩⟩
  · simp only [evenDiagonal, oddDiagonal, if_neg hx]
    exact ⟨⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl (by abel)))⟩,
      ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inl (by abel)⟩⟩

omit [NeZero L] in
private lemma even_endpoint_outside {D : PolarDomain L} {e o : Lattice}
    (h : Adjacent e o) (ho : OddFace o) (hout : ¬ D.Inside o) : ¬ D.Inside e := by
  intro hi
  exact not_evenFace_of_oddFace ho (D.boundary_even o (D.adjacent_boundary e o h hi hout))

omit [NeZero L] in
private lemma even_endpoints_outside_left {D : PolarDomain L} {x : Vertex L}
    (ho : ¬ D.Inside (oddDiagonal (vertexRep L x)).1) :
    ¬ D.Inside (evenDiagonal (vertexRep L x)).1 ∧
      ¬ D.Inside (evenDiagonal (vertexRep L x)).2 :=
  ⟨even_endpoint_outside (adjacent_diagonals _).1.1 (odd_faces_of_oddDiagonal _).1 ho,
    even_endpoint_outside (adjacent_diagonals _).2.1 (odd_faces_of_oddDiagonal _).1 ho⟩

omit [NeZero L] in
private lemma even_endpoints_outside_right {D : PolarDomain L} {x : Vertex L}
    (ho : ¬ D.Inside (oddDiagonal (vertexRep L x)).2) :
    ¬ D.Inside (evenDiagonal (vertexRep L x)).1 ∧
      ¬ D.Inside (evenDiagonal (vertexRep L x)).2 :=
  ⟨even_endpoint_outside (adjacent_diagonals _).1.2 (odd_faces_of_oddDiagonal _).2 ho,
    even_endpoint_outside (adjacent_diagonals _).2.2 (odd_faces_of_oddDiagonal _).2 ho⟩

omit [NeZero L] in
private lemma even_endpoints_outside {D : PolarDomain L} {x : Vertex L}
    (hx : ¬ D.InsideSquare x) :
    ¬ D.Inside (evenDiagonal (vertexRep L x)).1 ∧
      ¬ D.Inside (evenDiagonal (vertexRep L x)).2 := by
  classical
  rw [PolarDomain.InsideSquare, not_and_or] at hx
  exact hx.elim even_endpoints_outside_left even_endpoints_outside_right

private lemma mem_evenAgreements_iff_twoGaugeHeight (a : ZeroWindingEnvironment L × Bool)
    (x : Vertex L) : x ∈ evenAgreements a.1.1 ↔
      twoGaugeHeight a (evenDiagonal (vertexRep L x)).1 =
        twoGaugeHeight a (evenDiagonal (vertexRep L x)).2 := by
  classical
  simp [evenAgreements, twoGaugeHeight, zeroWindingHeight]

private lemma mem_oddAgreements_iff_twoGaugeHeight (a : ZeroWindingEnvironment L × Bool)
    (x : Vertex L) : x ∈ oddAgreements a.1.1 ↔
      twoGaugeHeight a (oddDiagonal (vertexRep L x)).1 =
        twoGaugeHeight a (oddDiagonal (vertexRep L x)).2 := by
  classical
  simp [oddAgreements, twoGaugeHeight, zeroWindingHeight]

omit [NeZero L] in
private lemma not_inside_crossing {D : PolarDomain L} {x : Vertex L}
    (hx : D.CrossingSquare x) : ¬ D.InsideSquare x := fun hi => (hx.mp hi.1) hi.2

lemma boundary_spliceState {D : PolarDomain L} {a b : ZeroWindingState L}
    (ha : Boundary D a) (hb : Boundary D b) : Boundary D (spliceState a b ha hb) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [twoGaugeHeight_spliceState]
    exact boundaryHeight_polarSpliceHeight ha.1
  · intro x hx
    have ho := even_endpoints_outside (not_inside_crossing hx)
    simp only [mem_spliceState_edges ha hb, if_neg (not_inside_crossing hx),
      mem_evenAgreements_iff_twoGaugeHeight, twoGaugeHeight_spliceState,
      polarSpliceHeight_outside _ _ ho.1, polarSpliceHeight_outside _ _ ho.2]
    exact (ha.2 x hx).trans (mem_evenAgreements_iff_twoGaugeHeight _ _)

omit [NeZero L] in
private lemma spliceHeight_eq_align_of_adjacent_inside {D : PolarDomain L} {h k : Lattice → ℤ}
    (hh : BoundaryHeight D h) (hk : BoundaryHeight D k) {x y : Lattice}
    (hxy : Adjacent y x) (hy : D.Inside y) :
    polarSpliceHeight D h k x = polarAlign D h k (k x) := by
  by_cases hx : D.Inside x
  · exact polarSpliceHeight_inside h k hx
  · have he := D.adjacent_boundary y x hxy hy hx
    rw [polarSpliceHeight_outside h k hx, polarAlign_boundary_of_homogeneous hh hk he]

lemma zeroWindingSquareWeight_splice_inside {D : PolarDomain L} (c : ℝ≥0)
    {a b : ZeroWindingState L} (ha : Boundary D a) (hb : Boundary D b) {x : Vertex L}
    (hi : D.InsideSquare x) : zeroWindingSquareWeight c (spliceState a b ha hb) x =
      zeroWindingSquareWeight c b x := by
  classical
  have h₁ := spliceHeight_eq_align_of_adjacent_inside ha.1 hb.1
    (adjacent_symm (adjacent_diagonals (vertexRep L x)).1.1) hi.1
  have h₂ := spliceHeight_eq_align_of_adjacent_inside ha.1 hb.1
    (adjacent_symm (adjacent_diagonals (vertexRep L x)).2.1) hi.1
  simp only [zeroWindingSquareWeight, auxiliarySquareWeight,
    mem_spliceState_edges ha hb, if_pos hi, mem_evenAgreements_iff_twoGaugeHeight,
    mem_oddAgreements_iff_twoGaugeHeight, twoGaugeHeight_spliceState, h₁, h₂,
    polarSpliceHeight_inside _ _ hi.1, polarSpliceHeight_inside _ _ hi.2, polarAlign_eq_iff]

lemma zeroWindingSquareWeight_splice_outside {D : PolarDomain L} (c : ℝ≥0)
    {a b : ZeroWindingState L} (ha : Boundary D a) (hb : Boundary D b) {x : Vertex L}
    (ho₁ : ¬ D.Inside (oddDiagonal (vertexRep L x)).1)
    (ho₂ : ¬ D.Inside (oddDiagonal (vertexRep L x)).2) :
    zeroWindingSquareWeight c (spliceState a b ha hb) x = zeroWindingSquareWeight c a x := by
  classical
  have ho := even_endpoints_outside_left ho₁
  have hx : ¬ D.InsideSquare x := fun h => ho₁ h.1
  simp only [zeroWindingSquareWeight, auxiliarySquareWeight,
    mem_spliceState_edges ha hb, if_neg hx, mem_evenAgreements_iff_twoGaugeHeight,
    mem_oddAgreements_iff_twoGaugeHeight, twoGaugeHeight_spliceState,
    polarSpliceHeight_outside _ _ ho.1, polarSpliceHeight_outside _ _ ho.2,
    polarSpliceHeight_outside _ _ ho₁, polarSpliceHeight_outside _ _ ho₂]

/-- The actual product of the two state weights is invariant under the
homogeneous interior exchange. -/
theorem stateWeight_mul_splice {D : PolarDomain L} (c : ℝ≥0)
    {a b : ZeroWindingState L} (ha : Boundary D a) (hb : Boundary D b) :
    stateWeight c (includeZeroWinding (spliceState a b ha hb)) *
        stateWeight c (includeZeroWinding (spliceState b a hb ha)) =
      stateWeight c (includeZeroWinding a) * stateWeight c (includeZeroWinding b) := by
  classical
  simp only [zeroWindingStateWeight_eq_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x _
  by_cases h₁ : D.Inside (oddDiagonal (vertexRep L x)).1 <;>
    by_cases h₂ : D.Inside (oddDiagonal (vertexRep L x)).2
  · rw [zeroWindingSquareWeight_splice_inside c ha hb ⟨h₁, h₂⟩,
      zeroWindingSquareWeight_splice_inside c hb ha ⟨h₁, h₂⟩, mul_comm]
  · have hx : D.CrossingSquare x := iff_of_true h₁ h₂
    simp only [zeroWindingSquareWeight_crossing c ha.2 hx, zeroWindingSquareWeight_crossing c hb.2 hx,
      zeroWindingSquareWeight_crossing c (boundary_spliceState ha hb).2 hx,
      zeroWindingSquareWeight_crossing c (boundary_spliceState hb ha).2 hx]
  · have hx : D.CrossingSquare x := iff_of_false h₁ (not_not_intro h₂)
    simp only [zeroWindingSquareWeight_crossing c ha.2 hx, zeroWindingSquareWeight_crossing c hb.2 hx,
      zeroWindingSquareWeight_crossing c (boundary_spliceState ha hb).2 hx,
      zeroWindingSquareWeight_crossing c (boundary_spliceState hb ha).2 hx]
  · rw [zeroWindingSquareWeight_splice_outside c ha hb h₁ h₂,
      zeroWindingSquareWeight_splice_outside c hb ha h₁ h₂]

end SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous

namespace SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous

open InfiniteVolume

variable {L : ℕ} [NeZero L]

private lemma spliceState_height_outside {D : PolarDomain L} {a b : ZeroWindingState L}
    (ha : Boundary D a) (hb : Boundary D b) {x : Lattice} (hx : ¬ D.Inside x) :
    twoGaugeHeight (spliceState a b ha hb).1 x = twoGaugeHeight a.1 x := by
  rw [twoGaugeHeight_spliceState, polarSpliceHeight_outside _ _ hx]

private lemma spliceState_splice {D : PolarDomain L} {a b : ZeroWindingState L}
    (ha : Boundary D a) (hb : Boundary D b) :
    spliceState (spliceState a b ha hb) (spliceState b a hb ha)
      (boundary_spliceState ha hb) (boundary_spliceState hb ha) = a := by
  classical
  have hp := D.boundary_outside D.plusFace (D.plus_sign.trans_ne (by decide))
  have hm := D.boundary_outside D.minusFace (D.minus_sign.trans_ne (by decide))
  apply Prod.ext
  · apply twoGaugeHeight_injective
    funext x
    by_cases hx : D.Inside x
    · rw [twoGaugeHeight_spliceState, polarSpliceHeight_inside _ _ hx]
      have halign (r : ℤ) :
          polarAlign D (twoGaugeHeight (spliceState a b ha hb).1)
              (twoGaugeHeight (spliceState b a hb ha).1) r =
            polarAlign D (twoGaugeHeight a.1) (twoGaugeHeight b.1) r := by
        unfold polarAlign
        rw [spliceState_height_outside ha hb hp, spliceState_height_outside ha hb hm,
          spliceState_height_outside hb ha hp, spliceState_height_outside hb ha hm]
      rw [halign, twoGaugeHeight_spliceState, polarSpliceHeight_inside _ _ hx, polarAlign_cancel]
    · rw [twoGaugeHeight_spliceState, polarSpliceHeight_outside _ _ hx,
        spliceState_height_outside ha hb hx]
  · ext x
    by_cases hx : D.InsideSquare x
    · simp only [mem_spliceState_edges, if_pos hx]
    · simp only [mem_spliceState_edges, if_neg hx]

/-- The homogeneous exchange is an involution on pairs of actual states
satisfying the boundary condition. -/
noncomputable def exchange (D : PolarDomain L) :
    ({a : ZeroWindingState L // Boundary D a} × {a : ZeroWindingState L // Boundary D a}) ≃
      ({a : ZeroWindingState L // Boundary D a} × {a : ZeroWindingState L // Boundary D a}) where
  toFun p := (⟨spliceState p.1.1 p.2.1 p.1.2 p.2.2, boundary_spliceState p.1.2 p.2.2⟩,
    ⟨spliceState p.2.1 p.1.1 p.2.2 p.1.2, boundary_spliceState p.2.2 p.1.2⟩)
  invFun p := (⟨spliceState p.1.1 p.2.1 p.1.2 p.2.2, boundary_spliceState p.1.2 p.2.2⟩,
    ⟨spliceState p.2.1 p.1.1 p.2.2 p.1.2, boundary_spliceState p.2.2 p.1.2⟩)
  left_inv p := Prod.ext (Subtype.ext (spliceState_splice p.1.2 p.2.2))
    (Subtype.ext (spliceState_splice p.2.2 p.1.2))
  right_inv p := Prod.ext (Subtype.ext (spliceState_splice p.1.2 p.2.2))
    (Subtype.ext (spliceState_splice p.2.2 p.1.2))

lemma interiorEvent_spliceState_mem_iff {D : PolarDomain L} {U : Set (ZeroWindingState L)}
    (hU : IsPolarInteriorEvent D U) {a b : ZeroWindingState L}
    (ha : Boundary D a) (hb : Boundary D b) : spliceState a b ha hb ∈ U ↔ b ∈ U := by
  classical
  apply hU
  · intro x hx he
    exact evenSpin_splice_inside a.1 b.1 ha.1 hb.1 he hx
  · intro x hx
    rw [mem_spliceState_edges ha hb, if_pos hx]

lemma exteriorEvent_spliceState_mem_iff {D : PolarDomain L} {V : Set (ZeroWindingState L)}
    (hV : IsPolarExteriorEvent D V) {a b : ZeroWindingState L}
    (ha : Boundary D a) (hb : Boundary D b) : spliceState a b ha hb ∈ V ↔ a ∈ V := by
  classical
  apply hV
  · intro x hx
    exact spliceState_height_outside ha hb hx
  · intro x hx
    rw [mem_spliceState_edges ha hb, if_neg hx]

private lemma zeroWindingPMF_mul_splice [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (c : ℝ≥0) (hc : 1 ≤ c) {a b : ZeroWindingState L}
    (ha : Boundary D a) (hb : Boundary D b) :
    zeroWindingPMF L c hc (spliceState a b ha hb) *
        zeroWindingPMF L c hc (spliceState b a hb ha) =
      zeroWindingPMF L c hc a * zeroWindingPMF L c hc b := by
  simp only [zeroWindingPMF_apply, div_eq_mul_inv]
  calc
    _ = ((stateWeight c (includeZeroWinding (spliceState a b ha hb)) *
          stateWeight c (includeZeroWinding (spliceState b a hb ha)) : ℝ≥0) : ℝ≥0∞) *
        ((zeroWindingNormalizer L c : ℝ≥0∞)⁻¹ * (zeroWindingNormalizer L c : ℝ≥0∞)⁻¹) := by
      rw [ENNReal.coe_mul]
      ac_rfl
    _ = ((stateWeight c (includeZeroWinding a) * stateWeight c (includeZeroWinding b) : ℝ≥0) : ℝ≥0∞) *
        ((zeroWindingNormalizer L c : ℝ≥0∞)⁻¹ * (zeroWindingNormalizer L c : ℝ≥0∞)⁻¹) := by
      rw [stateWeight_mul_splice c ha hb]
    _ = _ := by
      rw [ENNReal.coe_mul]
      ac_rfl

noncomputable instance boundaryFintype (D : PolarDomain L) :
    Fintype {a : ZeroWindingState L // Boundary D a} := by
  classical
  exact Subtype.fintype _

private lemma pmfToOuterMeasure_inter_boundary (D : PolarDomain L)
    (μ : PMF (ZeroWindingState L)) (E : Set (ZeroWindingState L)) :
    μ.toOuterMeasure ({a | Boundary D a} ∩ E) =
      ∑ a : {a : ZeroWindingState L // Boundary D a}, E.indicator μ a.1 := by
  rw [PMF.toOuterMeasure_apply, ← Set.indicator_indicator, ← tsum_subtype]
  change (∑' a : {a : ZeroWindingState L // Boundary D a}, E.indicator μ a.1) = _
  rw [tsum_fintype]

private lemma mul_pmfToOuterMeasure_inter_boundary (D : PolarDomain L)
    (μ : PMF (ZeroWindingState L)) (U V : Set (ZeroWindingState L)) :
    μ.toOuterMeasure ({a | Boundary D a} ∩ U) * μ.toOuterMeasure ({a | Boundary D a} ∩ V) =
      ∑ p : {a : ZeroWindingState L // Boundary D a} × {a : ZeroWindingState L // Boundary D a},
        U.indicator μ p.1.1 * V.indicator μ p.2.1 := by
  rw [pmfToOuterMeasure_inter_boundary, pmfToOuterMeasure_inter_boundary,
    Finset.sum_mul_sum, Fintype.sum_prod_type]

/-- One-sign homogeneous-boundary Markov factorization on the actual
normalized both-zero-winding auxiliary law. -/
theorem zeroWindingPMF_markov [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c) {U V : Set (ZeroWindingState L)}
    (hU : IsPolarInteriorEvent D U) (hV : IsPolarExteriorEvent D V) :
    let P : Set (ZeroWindingState L) := {a | Boundary D a}
    let μ := (zeroWindingPMF L c hc).toOuterMeasure
    μ (P ∩ U) * μ (P ∩ V) = μ P * μ (P ∩ (U ∩ V)) := by
  classical
  let p := zeroWindingPMF L c hc
  let P : Set (ZeroWindingState L) := {a | Boundary D a}
  let F := {a : ZeroWindingState L // Boundary D a}
  change p.toOuterMeasure (P ∩ U) * p.toOuterMeasure (P ∩ V) = _
  calc
    _ = ∑ q : F × F, U.indicator p q.1.1 * V.indicator p q.2.1 :=
      mul_pmfToOuterMeasure_inter_boundary D p U V
    _ = ∑ q : F × F, U.indicator p (exchange D q).1.1 * V.indicator p (exchange D q).2.1 :=
      (Equiv.sum_comp (exchange D) (fun q : F × F => U.indicator p q.1.1 * V.indicator p q.2.1)).symm
    _ = ∑ q : F × F, Set.univ.indicator p q.1.1 * (U ∩ V).indicator p q.2.1 := by
      apply Finset.sum_congr rfl
      intro q _
      change U.indicator p (spliceState q.1.1 q.2.1 q.1.2 q.2.2) *
        V.indicator p (spliceState q.2.1 q.1.1 q.2.2 q.1.2) = _
      simp only [Set.indicator_apply, Set.mem_univ, Set.mem_inter_iff,
        interiorEvent_spliceState_mem_iff hU q.1.2 q.2.2,
        exteriorEvent_spliceState_mem_iff hV q.2.2 q.1.2, if_true]
      have hw := zeroWindingPMF_mul_splice c hc q.1.2 q.2.2
      by_cases hu : q.2.1 ∈ U <;> by_cases hv : q.2.1 ∈ V <;>
        simp [hu, hv, p, hw]
    _ = _ := by simpa only [Set.inter_univ] using
      (mul_pmfToOuterMeasure_inter_boundary D p Set.univ (U ∩ V)).symm

/-- Exact conditional independence from a positive-mass exterior event. -/
theorem zeroWindingPMF_conditional [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c) {U V : Set (ZeroWindingState L)}
    (hU : IsPolarInteriorEvent D U) (hV : IsPolarExteriorEvent D V)
    (hP : 0 < (zeroWindingPMF L c hc).toOuterMeasure {a | Boundary D a})
    (hPV : 0 < (zeroWindingPMF L c hc).toOuterMeasure ({a | Boundary D a} ∩ V)) :
    let P : Set (ZeroWindingState L) := {a | Boundary D a}
    let μ := (zeroWindingPMF L c hc).toOuterMeasure
    μ (P ∩ (U ∩ V)) / μ (P ∩ V) = μ (P ∩ U) / μ P := by
  let μ := (zeroWindingPMF L c hc).toOuterMeasure
  have hfinite (S : Set (ZeroWindingState L)) : μ S ≠ ∞ := by
    apply ne_of_lt
    calc
      μ S ≤ μ Set.univ := measure_mono (Set.subset_univ S)
      _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
      _ < ∞ := ENNReal.one_lt_top
  apply (ENNReal.div_eq_div_iff hP.ne' (hfinite _) hPV.ne' (hfinite _)).mpr
  exact (zeroWindingPMF_markov D c hc hU hV).symm.trans (mul_comm _ _)

end SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous

namespace SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous

open InfiniteVolume

variable {L : ℕ} [NeZero L]

private lemma twoGaugeHeight_eq_of_vertexMod_eq' (a : ZeroWindingEnvironment L × Bool)
    {x y : Lattice} (hxy : vertexMod L x = vertexMod L y) :
    twoGaugeHeight a x = twoGaugeHeight a y :=
  congrArg (· + twoGaugeOffset a.2)
    (torusHeight_apply_of_vertexMod_eq L (h := zeroWindingHeight a.1) hxy)

private lemma twoGaugeHeight_eq_of_mem_signedAgreementPath'
    (a : ZeroWindingEnvironment L × Bool) {s : ℤ} {γ : List Lattice}
    (hγ : SignedAgreementPath (twoGaugeHeight a) s γ) {x y : Lattice}
    (hx : x ∈ γ) (hy : y ∈ γ) : twoGaugeHeight a x = twoGaugeHeight a y := by
  have hne : γ ≠ [] := List.ne_nil_of_mem hx
  have hp : SignedAgreementPath (zeroWindingHeight a.1).1.1 (if a.2 then -s else s) γ := by
    refine ⟨List.forall_iff_forall_mem.mpr ?_, ?_⟩
    · intro v hv
      refine ⟨evenFace_mem_signedAgreementPath hγ hv, ?_⟩
      have hs := evenSpin_mem_signedAgreementPath hγ hv
      rw [evenSpin_twoGaugeHeight] at hs
      cases hg : a.2
      · simpa [hg] using hs
      · have hv' : -evenSpin (zeroWindingHeight a.1).1.1 v = s := by simpa [hg] using hs
        simpa [hg] using congrArg Neg.neg hv'
    · simpa only [agreementDiagonal_twoGaugeHeight] using hγ.2
  have h := height_eq_of_mem_signedAgreementPath (zeroWindingHeight a.1).1.2.1
    (zeroWindingHeight a.1).1.2.2 hp hne hx hy
  exact congrArg (· + twoGaugeOffset a.2) h

/-- An actual positive signed agreement path through the marked face and
through a representative of every marked boundary face gives exactly the
homogeneous positive-boundary height premise. -/
theorem boundaryHeight_of_positiveSignedPath (D : PolarDomain L)
    (a : ZeroWindingEnvironment L × Bool) {γ : List Lattice}
    (hγ : SignedAgreementPath (twoGaugeHeight a) 1 γ)
    (hp : D.plusFace ∈ γ)
    (hplus : ∀ x, D.boundarySign (vertexMod L x) ≠ none →
      ∃ y ∈ γ, vertexMod L x = vertexMod L y) :
    BoundaryHeight D (twoGaugeHeight a) := by
  refine ⟨?_, ?_⟩
  · have he := even_twoGaugeHeight a (evenFace_mem_signedAgreementPath hγ hp)
    have hs := evenSpin_mem_signedAgreementPath hγ hp
    change signPow (twoGaugeHeight a D.plusFace / 2) = 1 at hs
    have hhalf : Even (twoGaugeHeight a D.plusFace / 2) := by
      rcases Int.even_or_odd (twoGaugeHeight a D.plusFace / 2) with hh | hh
      · exact hh
      · rw [signPow_of_odd hh] at hs
        norm_num at hs
    obtain ⟨k, hk⟩ := hhalf
    obtain ⟨j, hj⟩ := he
    exact ⟨k, by omega⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hplus x hx
    exact (twoGaugeHeight_eq_of_vertexMod_eq' a hxy).trans
      (twoGaugeHeight_eq_of_mem_signedAgreementPath' a hγ hy hp)

lemma Boundary.of_agree_outside {D : PolarDomain L} {a b : ZeroWindingState L}
    (ha : Boundary D a)
    (hh : ∀ x, ¬ D.Inside x → twoGaugeHeight b.1 x = twoGaugeHeight a.1 x)
    (hw : ∀ x, ¬ D.InsideSquare x → (x ∈ b.2 ↔ x ∈ a.2)) : Boundary D b := by
  have hp := hh D.plusFace (D.boundary_outside _ (D.plus_sign.trans_ne (by decide)))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hp]
    exact ha.1.level_dvd
  · intro x hx
    rw [hh x (D.boundary_outside x hx), hp]
    exact ha.1.level_eq x hx
  · intro x hx
    have hnot : ¬ D.InsideSquare x := fun hi => (hx.mp hi.1) hi.2
    have he := even_endpoints_outside hnot
    rw [hw x hnot, mem_evenAgreements_iff_twoGaugeHeight, hh _ he.1, hh _ he.2,
      ← mem_evenAgreements_iff_twoGaugeHeight]
    exact ha.2 x hx

/-- The homogeneous conditional identity on one actual full exterior fibre. -/
theorem zeroWindingPMF_conditional_fibre [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c) {U : Set (ZeroWindingState L)}
    (hU : IsPolarInteriorEvent D U) {a : ZeroWindingState L} (ha : Boundary D a)
    (hF : 0 < (zeroWindingPMF L c hc).toOuterMeasure (polarExteriorFibre D a)) :
    let P : Set (ZeroWindingState L) := {b | Boundary D b}
    let μ := (zeroWindingPMF L c hc).toOuterMeasure
    μ (U ∩ polarExteriorFibre D a) / μ (polarExteriorFibre D a) = μ (P ∩ U) / μ P := by
  let F := polarExteriorFibre D a
  let P : Set (ZeroWindingState L) := {b | Boundary D b}
  have hFP : F ⊆ P := fun _ hb => ha.of_agree_outside hb.1 hb.2
  have hPF : P ∩ F = F := Set.inter_eq_right.mpr hFP
  have hP : 0 < (zeroWindingPMF L c hc).toOuterMeasure P := hF.trans_le (measure_mono hFP)
  have hPFpos : 0 < (zeroWindingPMF L c hc).toOuterMeasure (P ∩ F) := by rw [hPF]; exact hF
  have hid := zeroWindingPMF_conditional D c hc hU (isPolarExteriorEvent_fibre D a) hP hPFpos
  let μ := (zeroWindingPMF L c hc).toOuterMeasure
  change μ (P ∩ (U ∩ F)) / μ (P ∩ F) = μ (P ∩ U) / μ P at hid
  rw [Set.inter_left_comm P U F, hPF] at hid
  exact hid

/-- The same one-sign identity on the original E8 law, retaining the
literal both-zero-winding conditioning event and image carrier. -/
theorem e8PMF_conditional_bothZero [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c) {U V : Set (ZeroWindingState L)}
    (hU : IsPolarInteriorEvent D U) (hV : IsPolarExteriorEvent D V) :
    let P : Set (ZeroWindingState L) := {a | Boundary D a}
    let μ := ((e8PMF L c hc).filter (zeroWindingEvent L)
      (zeroWindingEvent_meets_support L c hc)).toOuterMeasure
    0 < μ (includeZeroWinding '' P) → 0 < μ (includeZeroWinding '' (P ∩ V)) →
      μ (includeZeroWinding '' (P ∩ (U ∩ V))) / μ (includeZeroWinding '' (P ∩ V)) =
        μ (includeZeroWinding '' (P ∩ U)) / μ (includeZeroWinding '' P) := by
  dsimp only
  simp only [e8PMF_filter_zeroWindingEvent_image]
  exact zeroWindingPMF_conditional D c hc hU hV

end SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous

namespace SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous

open InfiniteVolume

/-- A small nonvacuity check, not an instance of the DKKLM explored family. -/
private def toyBoundarySign (u : Vertex 2) : Option Bool :=
  if u = vertexMod 2 (0, 0) then some true
  else if u = vertexMod 2 (1, 1) then some false else none

/-- An empty-interior two-torus window with two marked even faces. -/
def toyDomain : PolarDomain 2 where
  interior := ∅
  boundarySign := toyBoundarySign
  plusFace := (0, 0)
  minusFace := (1, 1)
  plus_sign := by decide
  minus_sign := by decide
  origin_outside := by simp
  boundary_outside := by simp
  boundary_even := by
    intro x hx
    by_cases h0 : vertexMod 2 x = vertexMod 2 (0, 0)
    · apply (OddSpinCompletion.evenFace_iff_of_vertexMod_eq (by decide) h0).mpr
      norm_num [EvenFace, Int.even_iff]
    · have hm : vertexMod 2 x = vertexMod 2 (1, 1) := by
        by_contra hm
        simp [toyBoundarySign, h0, hm] at hx
      apply (OddSpinCompletion.evenFace_iff_of_vertexMod_eq (by decide) hm).mpr
      norm_num [EvenFace, Int.even_iff]
  adjacent_boundary := by simp

local instance toyZeroWindingNonempty : Nonempty (ZeroWindingEnvironment 2) :=
  zeroWindingEnvironment_nonempty 0

/-- The actual flat-odd environment with its zero gauge. -/
noncomputable def toyGauge : ZeroWindingEnvironment 2 × Bool :=
  (zeroWindingEnvironmentOfHeight 2 (flatOddTorusHeight 1), false)

/-- Its induced open set is exactly the even agreement set. -/
noncomputable def toyState : ZeroWindingState 2 :=
  (toyGauge, evenAgreements toyGauge.1.1)

lemma twoGaugeHeight_toyGauge : twoGaugeHeight toyGauge = flatOddHeight := by
  funext x
  simp [toyGauge, twoGaugeHeight, zeroWindingHeight_environmentOfHeight, twoGaugeOffset]
  rfl

lemma toyBoundaryHeight : BoundaryHeight toyDomain (twoGaugeHeight toyGauge) := by
  refine ⟨?_, ?_⟩
  · change (4 : ℤ) ∣ twoGaugeHeight toyGauge (0, 0)
    simp only [twoGaugeHeight_toyGauge]
    norm_num [flatOddHeight_apply, EvenFace, Int.even_iff]
  · intro x hx
    simp only [twoGaugeHeight_toyGauge, flatOddHeight_apply,
      if_pos (toyDomain.boundary_even x hx)]
    norm_num [toyDomain, flatOddHeight_apply, EvenFace, Int.even_iff]

lemma toyState_pmf_one_ne_zero : zeroWindingPMF 2 1 le_rfl toyState ≠ 0 := by
  rw [zeroWindingPMF_one_apply, if_pos (show toyState.2 = evenAgreements toyState.1.1.1 from rfl)]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top)

lemma boundary_toyState : Boundary toyDomain toyState :=
  ⟨toyBoundaryHeight,
    polarBoundaryEdges_of_zeroWindingPMF_one_ne_zero toyDomain toyState toyState_pmf_one_ne_zero⟩

/-- The one-level boundary event has strictly positive mass in at least one
actual weighted both-zero-winding instance. -/
theorem zeroWindingPMF_toyBoundary_pos :
    0 < (zeroWindingPMF 2 1 le_rfl).toOuterMeasure {a | Boundary toyDomain a} := by
  have hatom : 0 < zeroWindingPMF 2 1 le_rfl toyState :=
    lt_of_le_of_ne bot_le (Ne.symm toyState_pmf_one_ne_zero)
  have hsingle : zeroWindingPMF 2 1 le_rfl toyState ≤
      (zeroWindingPMF 2 1 le_rfl).toOuterMeasure {a | Boundary toyDomain a} := by
    calc
      zeroWindingPMF 2 1 le_rfl toyState =
          (zeroWindingPMF 2 1 le_rfl).toOuterMeasure {toyState} :=
        (PMF.toOuterMeasure_apply_singleton _ _).symm
      _ ≤ _ := measure_mono (Set.singleton_subset_iff.mpr boundary_toyState)
  exact hatom.trans_le hsingle

end SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous
