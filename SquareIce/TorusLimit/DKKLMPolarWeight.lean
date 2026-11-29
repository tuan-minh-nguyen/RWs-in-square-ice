import SquareIce.TorusLimit.DKKLMPolarDomain

/-!
# Weights under exchange across a polar boundary

We write the auxiliary weight as a product over unit squares. The exchange
preserves the weight on each side and each square crossed by the boundary
has weight one. All exchanged states have both windings zero.
-/

open scoped BigOperators NNReal
open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

/-- The contribution of one square to the auxiliary weight. `A` and `C`
record even and odd agreements, respectively, and `B` records open edges. -/
noncomputable def auxiliarySquareWeight {α : Type*} [DecidableEq α]
    (c : ℝ≥0) (A C B : Finset α) (x : α) : ℝ≥0 :=
  if x ∈ B then if x ∈ A then 1 else 0
  else if x ∈ C then if x ∈ A then c - 1 else 1 else 0

theorem auxiliaryWeight_eq_prod {α : Type*} [Fintype α] [DecidableEq α]
    (c : ℝ≥0) (A C B : Finset α) :
    auxiliaryWeight c A C B = ∏ x : α, auxiliarySquareWeight c A C B x := by
  classical
  by_cases hadm : Admissible A C B
  · have hlocal (x : α) : auxiliarySquareWeight c A C B x =
        if x ∈ A \ B then c - 1 else 1 := by
      by_cases hb : x ∈ B
      · simp [auxiliarySquareWeight, hb, hadm.1 hb]
      · have hc : x ∈ C := by
          have hx : x ∈ B ∪ C := by rw [hadm.2]; exact Finset.mem_univ x
          exact (Finset.mem_union.mp hx).resolve_left hb
        simp [auxiliarySquareWeight, hb, hc, Finset.mem_sdiff]
    simp only [auxiliaryWeight, if_pos hadm, hlocal, Finset.prod_ite, Finset.prod_const_one,
      mul_one, Finset.prod_const]
    congr 1
    congr 1
    ext x
    simp
  · rw [auxiliaryWeight, if_neg hadm]
    symm
    by_cases hsub : B ⊆ A
    · have hcover : B ∪ C ≠ Finset.univ := fun h => hadm ⟨hsub, h⟩
      obtain ⟨x, hx⟩ : ∃ x, x ∉ B ∪ C := by
        by_contra! h
        exact hcover (Finset.eq_univ_iff_forall.mpr h)
      rw [Finset.mem_union, not_or] at hx
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [auxiliarySquareWeight, hx.1, hx.2])
    · obtain ⟨x, hxB, hxA⟩ : ∃ x, x ∈ B ∧ x ∉ A := by
        by_contra! h
        exact hsub (fun x hx => h x hx)
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [auxiliarySquareWeight, hxB, hxA])

variable {L : ℕ}

private theorem odd_faces_of_oddDiagonal (x : Lattice) :
    OddFace (oddDiagonal x).1 ∧ OddFace (oddDiagonal x).2 := by
  by_cases hx : EvenFace x
  · simp only [oddDiagonal, if_pos hx]
    exact ⟨oddFace_of_even_adjacent (Or.inl rfl) hx,
      oddFace_of_even_adjacent (Or.inr (Or.inr (Or.inl rfl))) hx⟩
  · simp only [oddDiagonal, if_neg hx]
    have ho : OddFace x := Int.not_even_iff_odd.mp hx
    exact ⟨ho, oddFace_of_diagonal (Or.inl rfl) ho⟩

private theorem adjacent_diagonals (x : Lattice) :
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

/-- The square belongs to the interior when both faces of its odd
diagonal belong to the interior. -/
def PolarDomain.InsideSquare (D : PolarDomain L) (x : Vertex L) : Prop :=
  D.Inside (oddDiagonal (vertexRep L x)).1 ∧ D.Inside (oddDiagonal (vertexRep L x)).2

/-- Its odd diagonal crosses the boundary when exactly one odd face is inside. -/
def PolarDomain.CrossingSquare (D : PolarDomain L) (x : Vertex L) : Prop :=
  D.Inside (oddDiagonal (vertexRep L x)).1 ↔ ¬ D.Inside (oddDiagonal (vertexRep L x)).2

private theorem even_endpoint_outside {D : PolarDomain L} {e o : Lattice}
    (h : Adjacent e o) (ho : OddFace o) (hout : ¬ D.Inside o) : ¬ D.Inside e := by
  intro hi
  exact not_evenFace_of_oddFace ho (D.boundary_even o (D.adjacent_boundary e o h hi hout))

private theorem even_endpoints_outside_left {D : PolarDomain L} {x : Vertex L}
    (ho : ¬ D.Inside (oddDiagonal (vertexRep L x)).1) :
    ¬ D.Inside (evenDiagonal (vertexRep L x)).1 ∧ ¬ D.Inside (evenDiagonal (vertexRep L x)).2 :=
  ⟨even_endpoint_outside (adjacent_diagonals _).1.1 (odd_faces_of_oddDiagonal _).1 ho,
    even_endpoint_outside (adjacent_diagonals _).2.1 (odd_faces_of_oddDiagonal _).1 ho⟩

private theorem even_endpoints_outside_right {D : PolarDomain L} {x : Vertex L}
    (ho : ¬ D.Inside (oddDiagonal (vertexRep L x)).2) :
    ¬ D.Inside (evenDiagonal (vertexRep L x)).1 ∧ ¬ D.Inside (evenDiagonal (vertexRep L x)).2 :=
  ⟨even_endpoint_outside (adjacent_diagonals _).1.2 (odd_faces_of_oddDiagonal _).2 ho,
    even_endpoint_outside (adjacent_diagonals _).2.2 (odd_faces_of_oddDiagonal _).2 ho⟩

private theorem even_endpoints_outside {D : PolarDomain L} {x : Vertex L}
    (hx : ¬ D.InsideSquare x) :
    ¬ D.Inside (evenDiagonal (vertexRep L x)).1 ∧ ¬ D.Inside (evenDiagonal (vertexRep L x)).2 := by
  classical
  rw [PolarDomain.InsideSquare, not_and_or] at hx
  exact hx.elim even_endpoints_outside_left even_endpoints_outside_right

variable [NeZero L]

/-- The contribution of a square on the actual both-zero-winding state space. -/
noncomputable def zeroWindingSquareWeight (c : ℝ≥0) (a : ZeroWindingState L) (x : Vertex L) : ℝ≥0 :=
  auxiliarySquareWeight c (evenAgreements a.1.1.1) (oddAgreements a.1.1.1) a.2 x

theorem zeroWindingStateWeight_eq_prod (c : ℝ≥0) (a : ZeroWindingState L) :
    stateWeight c (includeZeroWinding a) = ∏ x : Vertex L, zeroWindingSquareWeight c a x :=
  auxiliaryWeight_eq_prod c _ _ _

private theorem mem_evenAgreements_iff_twoGaugeHeight (a : ZeroWindingEnvironment L × Bool)
    (x : Vertex L) : x ∈ evenAgreements a.1.1 ↔
      twoGaugeHeight a (evenDiagonal (vertexRep L x)).1 =
        twoGaugeHeight a (evenDiagonal (vertexRep L x)).2 := by
  classical
  simp [evenAgreements, twoGaugeHeight, zeroWindingHeight]

private theorem mem_oddAgreements_iff_twoGaugeHeight (a : ZeroWindingEnvironment L × Bool)
    (x : Vertex L) : x ∈ oddAgreements a.1.1 ↔
      twoGaugeHeight a (oddDiagonal (vertexRep L x)).1 =
        twoGaugeHeight a (oddDiagonal (vertexRep L x)).2 := by
  classical
  simp [oddAgreements, twoGaugeHeight, zeroWindingHeight]

/-- A boundary edge is open across a square with one odd face inside and
one outside exactly when its even endpoint heights agree. -/
def PolarBoundaryEdges (D : PolarDomain L) (a : ZeroWindingState L) : Prop :=
  ∀ x, D.CrossingSquare x → (x ∈ a.2 ↔ x ∈ evenAgreements a.1.1.1)

/-- The two-level height condition and the open-edge condition on the
boundary of a polar domain. -/
def PolarBoundary (D : PolarDomain L) (a : ZeroWindingState L) : Prop :=
  PolarBoundaryHeight D (twoGaugeHeight a.1) ∧ PolarBoundaryEdges D a

/-- The polar boundary condition is preserved when every exterior height
and exterior auxiliary edge is preserved. -/
theorem PolarBoundary.of_agree_outside {D : PolarDomain L} {a b : ZeroWindingState L}
    (ha : PolarBoundary D a)
    (hh : ∀ x, ¬ D.Inside x → twoGaugeHeight b.1 x = twoGaugeHeight a.1 x)
    (hw : ∀ x, ¬ D.InsideSquare x → (x ∈ b.2 ↔ x ∈ a.2)) : PolarBoundary D b := by
  have hp := hh D.plusFace (D.boundary_outside _ (D.plus_sign.trans_ne (by decide)))
  have hm := hh D.minusFace (D.boundary_outside _ (D.minus_sign.trans_ne (by decide)))
  refine ⟨⟨hp ▸ ha.1.plus_dvd, ?_, ?_, ?_⟩, ?_⟩
  · rw [hp, hm]
    exact ha.1.gap
  · intro x hx
    rw [hh x (D.boundary_outside x (hx.trans_ne (by decide))), hp]
    exact ha.1.plus_eq x hx
  · intro x hx
    rw [hh x (D.boundary_outside x (hx.trans_ne (by decide))), hm]
    exact ha.1.minus_eq x hx
  · intro x hx
    have hnot : ¬ D.InsideSquare x := fun hi => (hx.mp hi.1) hi.2
    have he := even_endpoints_outside hnot
    rw [hw x hnot, mem_evenAgreements_iff_twoGaugeHeight, hh _ he.1, hh _ he.2,
      ← mem_evenAgreements_iff_twoGaugeHeight]
    exact ha.2 x hx

/-- At square ice, the boundary-edge requirement follows from the support
of the actual normalized law. -/
theorem polarBoundaryEdges_of_zeroWindingPMF_one_ne_zero [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (a : ZeroWindingState L) (ha : zeroWindingPMF L 1 le_rfl a ≠ 0) :
    PolarBoundaryEdges D a := by
  classical
  have hb : a.2 = evenAgreements a.1.1.1 := by
    by_contra hn
    exact ha (by simp [zeroWindingPMF_one_apply, hn])
  intro x _
  rw [hb]

/-- Exchange the interior of two states under their respective signed
boundary conditions. The open edges outside the interior come from `a`. -/
noncomputable def polarSpliceState {D : PolarDomain L} (a b : ZeroWindingState L)
    (ha : PolarBoundary D a) (hb : PolarBoundary D b) : ZeroWindingState L := by
  classical
  exact (polarSplice a.1 b.1 ha.1 hb.1,
    Finset.univ.filter fun x => if D.InsideSquare x then x ∈ b.2 else x ∈ a.2)

theorem mem_polarSpliceState_edges {D : PolarDomain L} {a b : ZeroWindingState L}
    (ha : PolarBoundary D a) (hb : PolarBoundary D b) (x : Vertex L) [Decidable (D.InsideSquare x)] :
    x ∈ (polarSpliceState a b ha hb).2 ↔ if D.InsideSquare x then x ∈ b.2 else x ∈ a.2 := by
  classical
  by_cases hx : D.InsideSquare x <;> simp [polarSpliceState, hx]

theorem twoGaugeHeight_polarSpliceState {D : PolarDomain L} {a b : ZeroWindingState L}
    (ha : PolarBoundary D a) (hb : PolarBoundary D b) :
    twoGaugeHeight (polarSpliceState a b ha hb).1 =
      polarSpliceHeight D (twoGaugeHeight a.1) (twoGaugeHeight b.1) :=
  twoGaugeHeight_polarSplice a.1 b.1 ha.1 hb.1

omit [NeZero L] in
private theorem not_inside_crossing {D : PolarDomain L} {x : Vertex L}
    (hx : D.CrossingSquare x) : ¬ D.InsideSquare x := fun hi => (hx.mp hi.1) hi.2

theorem polarBoundary_polarSpliceState {D : PolarDomain L} {a b : ZeroWindingState L}
    (ha : PolarBoundary D a) (hb : PolarBoundary D b) : PolarBoundary D (polarSpliceState a b ha hb) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [twoGaugeHeight_polarSpliceState]
    exact polarBoundaryHeight_polarSpliceHeight ha.1
  · intro x hx
    have ho := even_endpoints_outside (not_inside_crossing hx)
    simp only [mem_polarSpliceState_edges ha hb, if_neg (not_inside_crossing hx),
      mem_evenAgreements_iff_twoGaugeHeight, twoGaugeHeight_polarSpliceState,
      polarSpliceHeight_outside _ _ ho.1, polarSpliceHeight_outside _ _ ho.2]
    exact (ha.2 x hx).trans (mem_evenAgreements_iff_twoGaugeHeight _ _)

omit [NeZero L] in
private theorem polarSpliceHeight_eq_align_of_adjacent_inside {D : PolarDomain L} {h k : Lattice → ℤ}
    (hh : PolarBoundaryHeight D h) (hk : PolarBoundaryHeight D k) {x y : Lattice}
    (hxy : Adjacent y x) (hy : D.Inside y) :
    polarSpliceHeight D h k x = polarAlign D h k (k x) := by
  by_cases hx : D.Inside x
  · exact polarSpliceHeight_inside h k hx
  · have he := D.adjacent_boundary y x hxy hy hx
    rw [polarSpliceHeight_outside h k hx, polarAlign_boundary hh hk he]

theorem zeroWindingSquareWeight_polarSplice_inside {D : PolarDomain L} (c : ℝ≥0)
    {a b : ZeroWindingState L} (ha : PolarBoundary D a) (hb : PolarBoundary D b) {x : Vertex L}
    (hi : D.InsideSquare x) : zeroWindingSquareWeight c (polarSpliceState a b ha hb) x =
      zeroWindingSquareWeight c b x := by
  classical
  have h₁ := polarSpliceHeight_eq_align_of_adjacent_inside ha.1 hb.1
    (adjacent_symm (adjacent_diagonals (vertexRep L x)).1.1) hi.1
  have h₂ := polarSpliceHeight_eq_align_of_adjacent_inside ha.1 hb.1
    (adjacent_symm (adjacent_diagonals (vertexRep L x)).2.1) hi.1
  simp only [zeroWindingSquareWeight, auxiliarySquareWeight,
    mem_polarSpliceState_edges ha hb, if_pos hi, mem_evenAgreements_iff_twoGaugeHeight,
    mem_oddAgreements_iff_twoGaugeHeight, twoGaugeHeight_polarSpliceState, h₁, h₂,
    polarSpliceHeight_inside _ _ hi.1, polarSpliceHeight_inside _ _ hi.2, polarAlign_eq_iff]

theorem zeroWindingSquareWeight_polarSplice_outside {D : PolarDomain L} (c : ℝ≥0)
    {a b : ZeroWindingState L} (ha : PolarBoundary D a) (hb : PolarBoundary D b) {x : Vertex L}
    (ho₁ : ¬ D.Inside (oddDiagonal (vertexRep L x)).1)
    (ho₂ : ¬ D.Inside (oddDiagonal (vertexRep L x)).2) :
    zeroWindingSquareWeight c (polarSpliceState a b ha hb) x = zeroWindingSquareWeight c a x := by
  classical
  have ho := even_endpoints_outside_left ho₁
  have hx : ¬ D.InsideSquare x := fun h => ho₁ h.1
  simp only [zeroWindingSquareWeight, auxiliarySquareWeight,
    mem_polarSpliceState_edges ha hb, if_neg hx, mem_evenAgreements_iff_twoGaugeHeight,
    mem_oddAgreements_iff_twoGaugeHeight, twoGaugeHeight_polarSpliceState,
    polarSpliceHeight_outside _ _ ho.1, polarSpliceHeight_outside _ _ ho.2,
    polarSpliceHeight_outside _ _ ho₁, polarSpliceHeight_outside _ _ ho₂]

theorem zeroWindingSquareWeight_crossing {D : PolarDomain L} (c : ℝ≥0) {a : ZeroWindingState L}
    (ha : PolarBoundaryEdges D a) {x : Vertex L} (hx : D.CrossingSquare x) :
    zeroWindingSquareWeight c a x = 1 := by
  classical
  by_cases he : x ∈ evenAgreements a.1.1.1
  · simp [zeroWindingSquareWeight, auxiliarySquareWeight, (ha x hx).mpr he, he]
  · have hh : x ∈ evenAgreements a.1.1.1 ∪ oddAgreements a.1.1.1 := by
      rw [evenAgreements_union_oddAgreements]
      exact Finset.mem_univ x
    have ho := (Finset.mem_union.mp hh).resolve_left he
    have hb : x ∉ a.2 := fun hb => he ((ha x hx).mp hb)
    simp [zeroWindingSquareWeight, auxiliarySquareWeight, he, ho, hb]

/-- The product of the two actual state weights is invariant under
exchange of the interiors. -/
theorem stateWeight_mul_polarSplice {D : PolarDomain L} (c : ℝ≥0) {a b : ZeroWindingState L}
    (ha : PolarBoundary D a) (hb : PolarBoundary D b) :
    stateWeight c (includeZeroWinding (polarSpliceState a b ha hb)) *
        stateWeight c (includeZeroWinding (polarSpliceState b a hb ha)) =
      stateWeight c (includeZeroWinding a) * stateWeight c (includeZeroWinding b) := by
  classical
  simp only [zeroWindingStateWeight_eq_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x _
  by_cases h₁ : D.Inside (oddDiagonal (vertexRep L x)).1 <;>
    by_cases h₂ : D.Inside (oddDiagonal (vertexRep L x)).2
  · rw [zeroWindingSquareWeight_polarSplice_inside c ha hb ⟨h₁, h₂⟩,
      zeroWindingSquareWeight_polarSplice_inside c hb ha ⟨h₁, h₂⟩, mul_comm]
  · have hx : D.CrossingSquare x := iff_of_true h₁ h₂
    simp only [zeroWindingSquareWeight_crossing c ha.2 hx, zeroWindingSquareWeight_crossing c hb.2 hx,
      zeroWindingSquareWeight_crossing c (polarBoundary_polarSpliceState ha hb).2 hx,
      zeroWindingSquareWeight_crossing c (polarBoundary_polarSpliceState hb ha).2 hx]
  · have hx : D.CrossingSquare x := iff_of_false h₁ (not_not_intro h₂)
    simp only [zeroWindingSquareWeight_crossing c ha.2 hx, zeroWindingSquareWeight_crossing c hb.2 hx,
      zeroWindingSquareWeight_crossing c (polarBoundary_polarSpliceState ha hb).2 hx,
      zeroWindingSquareWeight_crossing c (polarBoundary_polarSpliceState hb ha).2 hx]
  · rw [zeroWindingSquareWeight_polarSplice_outside c ha hb h₁ h₂,
      zeroWindingSquareWeight_polarSplice_outside c hb ha h₁ h₂]

end SquareIce.TorusLimit.DKKLMAuxiliary
