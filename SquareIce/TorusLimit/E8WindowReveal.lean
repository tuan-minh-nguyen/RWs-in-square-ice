import SquareIce.TorusLimit.E8WindowWeight
import SquareIce.TorusLimit.DKKLMReveal

/-!
# The connected homogeneous boundary reveal

On the support of the weighted E8 law, an open even diagonal makes its
endpoint heights equal. The connected reveal fixes one common height
with positive even spin on the marked boundary.
-/

open scoped NNReal ENNReal
open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

variable {L : ℕ} [NeZero L]

/-- Every marked face is connected to the distinguished boundary face
by even diagonals of crossing squares. -/
def CrossingBoundaryConnected (D : PolarDomain L) : Prop :=
  ∀ v : Vertex L, D.boundarySign v ≠ none →
    Relation.EqvGen (fun x y => ∃ q : Vertex L, D.CrossingSquare q ∧
      x = (spinEvenEndpoints L q).1 ∧ y = (spinEvenEndpoints L q).2) (vertexMod L D.plusFace) v

theorem crossingSquare_evenEndpoints_marked {D : PolarDomain L} {q : Vertex L}
    (hq : D.CrossingSquare q) :
    D.boundarySign (spinEvenEndpoints L q).1 ≠ none ∧
      D.boundarySign (spinEvenEndpoints L q).2 ≠ none := by
  classical
  let z := vertexRep L q
  have hdiag := oddDiagonal_adjacent_evenDiagonal z
  have ho := oddFace_oddDiagonal z
  by_cases h : D.Inside (oddDiagonal z).1
  · have hn := hq.mp h
    exact ⟨D.adjacent_boundary _ _ hdiag.1.1 h (outside_of_adjacent_odd hdiag.2.1 ho.2 hn),
      D.adjacent_boundary _ _ hdiag.1.2 h (outside_of_adjacent_odd hdiag.2.2 ho.2 hn)⟩
  · have hi : D.Inside (oddDiagonal z).2 := not_not.mp (mt hq.mpr h)
    exact ⟨D.adjacent_boundary _ _ hdiag.2.1 hi (outside_of_adjacent_odd hdiag.1.1 ho.1 h),
      D.adjacent_boundary _ _ hdiag.2.2 hi (outside_of_adjacent_odd hdiag.1.2 ho.1 h)⟩

private theorem vertexRep_vertexMod_eq_of_inside {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    {z : Lattice} (hz : D.Inside z) (h₁ : 0 ≤ z.1 ∧ z.1 ≤ (L : ℤ))
    (h₂ : 0 ≤ z.2 ∧ z.2 ≤ (L : ℤ)) : vertexRep L (vertexMod L z) = z := by
  have hx (x : ℤ) (hb : 0 ≤ x ∧ x ≤ (L : ℤ)) (hpos : 0 < x % (L : ℤ)) : x % (L : ℤ) = x := by
    apply Int.emod_eq_of_lt hb.1
    apply lt_of_le_of_ne hb.2
    intro he
    rw [he, Int.emod_self] at hpos
    exact (lt_irrefl _ hpos)
  have h := hD _ hz
  apply Prod.ext
  · change (((z.1 : ZMod L).val : ℤ)) = z.1
    have hp := h.1
    change 0 < (((z.1 : ZMod L).val : ℤ)) at hp
    rw [ZMod.val_intCast] at hp ⊢
    exact hx z.1 h₁ hp
  · change (((z.2 : ZMod L).val : ℤ)) = z.2
    have hp := h.2.2.1
    change 0 < (((z.2 : ZMod L).val : ℤ)) at hp
    rw [ZMod.val_intCast] at hp ⊢
    exact hx z.2 h₂ hp

private theorem oddDiagonal_vertexRep_bounds (q : Vertex L) :
    let InClosedSquare (x : Lattice) :=
      (0 ≤ x.1 ∧ x.1 ≤ (L : ℤ)) ∧ (0 ≤ x.2 ∧ x.2 ≤ (L : ℤ))
    InClosedSquare (oddDiagonal (vertexRep L q)).1 ∧ InClosedSquare (oddDiagonal (vertexRep L q)).2 := by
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
  · simp only [oddDiagonal, if_pos h, Prod.fst_add, Prod.snd_add]
    omega
  · simp only [oddDiagonal, if_neg h, Prod.fst_add, Prod.snd_add]
    omega

theorem crossingSquare_evenEndpoints_representatives {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D) {q : Vertex L} (hq : D.CrossingSquare q) :
    vertexRep L (spinEvenEndpoints L q).1 = (evenDiagonal (vertexRep L q)).1 ∧
      vertexRep L (spinEvenEndpoints L q).2 = (evenDiagonal (vertexRep L q)).2 := by
  classical
  have hstep {x y : Lattice} (hxy : Adjacent x y) (hx : D.Inside x)
      (h₁ : 0 ≤ x.1 ∧ x.1 ≤ (L : ℤ)) (h₂ : 0 ≤ x.2 ∧ x.2 ≤ (L : ℤ)) :
      vertexRep L (vertexMod L y) = y := by
    have h := (representatives_of_adjacent_inside hD hxy hx).1
    rw [vertexRep_vertexMod_eq_of_inside hD hx h₁ h₂, sub_self, eq_comm, sub_eq_zero] at h
    exact h.symm
  let z := vertexRep L q
  have hdiag := oddDiagonal_adjacent_evenDiagonal z
  have hcoord := oddDiagonal_vertexRep_bounds q
  by_cases h : D.Inside (oddDiagonal z).1
  · exact ⟨hstep hdiag.1.1 h hcoord.1.1 hcoord.1.2, hstep hdiag.1.2 h hcoord.1.1 hcoord.1.2⟩
  · have hi : D.Inside (oddDiagonal z).2 := not_not.mp (mt hq.mpr h)
    exact ⟨hstep hdiag.2.1 hi hcoord.2.1 hcoord.2.2, hstep hdiag.2.2 hi hcoord.2.1 hcoord.2.2⟩

/-- Fix positive even spins on the marked boundary and open the even
diagonals of its crossing squares. -/
noncomputable def homogeneousWindowReveal (D : PolarDomain L) : EvenSpinReveal L := by
  classical
  exact {
    spinSupport := Finset.univ.filter fun v => D.boundarySign v ≠ none
    edgeSupport := Finset.univ.filter D.CrossingSquare
    spinValue := fun _ => true
    edgeValue := fun _ => true
    spin_even := fun v hv => D.boundary_even (vertexRep L v) (by
      rw [vertexMod_vertexRep]
      exact (Finset.mem_filter.mp hv).2)
    endpoints_mem := fun q hq => by
      obtain ⟨h₁, h₂⟩ := crossingSquare_evenEndpoints_marked (Finset.mem_filter.mp hq).2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩⟩ }

theorem torusSpin_true_iff_four_dvd (a : E8Environment L × Bool) {v : Vertex L}
    (hv : EvenFace (vertexRep L v)) : torusSpin a v = true ↔ (4 : ℤ) ∣ gaugeHeight a (vertexRep L v) := by
  rw [torusSpin, decide_eq_true_eq, faceSpin, if_pos hv, evenSpin]
  let k := gaugeHeight a (vertexRep L v)
  obtain ⟨w, hw⟩ := even_gaugeHeight a hv
  change k = w + w at hw
  change signPow (k / 2) = 1 ↔ 4 ∣ k
  constructor
  · intro h
    rcases Int.even_or_odd (k / 2) with he | ho
    · obtain ⟨z, hz⟩ := he
      exact ⟨z, by omega⟩
    · rw [signPow_of_odd ho] at h
      norm_num at h
  · rintro ⟨z, hz⟩
    exact signPow_of_even ⟨z, by omega⟩

private theorem openEdges_subset_evenAgreements_of_support [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) {a : State L} (ha : a ∈ (e8PMF L c hc).support) :
    a.2 ⊆ evenAgreements a.1.1.1 := by
  classical
  by_contra hn
  have hbad : ¬ Admissible (evenAgreements a.1.1.1) (oddAgreements a.1.1.1) a.2 := fun h => hn h.1
  exact ((PMF.mem_support_iff _ a).mp ha) (by simp [e8PMF_apply, stateWeight, auxiliaryWeight, hbad])

/-- A reveal of positive spins at the marked faces and open edges joining
them in the fundamental square. Its edges include the crossing diagonals. -/
structure IsHomogeneousOpenReveal (D : PolarDomain L) (R : EvenSpinReveal L) : Prop where
  marked : ∀ v : Vertex L, v ∈ R.spinSupport ↔ D.boundarySign v ≠ none
  positive : ∀ v ∈ R.spinSupport, R.spinValue v = true
  open_edges : ∀ q ∈ R.edgeSupport, R.edgeValue q = true
  crossing : ∀ q, D.CrossingSquare q → q ∈ R.edgeSupport
  representatives : ∀ q ∈ R.edgeSupport,
    vertexRep L (spinEvenEndpoints L q).1 = (evenDiagonal (vertexRep L q)).1 ∧
      vertexRep L (spinEvenEndpoints L q).2 = (evenDiagonal (vertexRep L q)).2
  connected : ∀ v : Vertex L, D.boundarySign v ≠ none →
    Relation.EqvGen (fun x y => ∃ q ∈ R.edgeSupport,
      x = (spinEvenEndpoints L q).1 ∧ y = (spinEvenEndpoints L q).2) (vertexMod L D.plusFace) v

private theorem event_iff_of_evenAgreements
    {D : PolarDomain L} {R : EvenSpinReveal L} (hR : IsHomogeneousOpenReveal D R)
    {a : State L}
    (hAgree : ∀ q ∈ R.edgeSupport, toSpinState a ∈ R.event → q ∈ evenAgreements a.1.1.1) :
    a ∈ e8OpenBoundaryEvent D R.edgeSupport ↔ toSpinState a ∈ R.event := by
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun q hq' => ?_⟩
    · change torusSpin a.1 v = R.spinValue v
      rw [hR.positive v hv, torusSpin_true_iff_four_dvd a.1 (R.spin_even v hv),
        h.1.1.level_eq v ((hR.marked v).mp hv)]
      exact h.1.1.level_dvd
    · change decide (q ∈ a.2) = R.edgeValue q
      rw [hR.open_edges q hq']
      exact decide_eq_true (h.2 q hq')
  · intro hr
    have hopen (q : Vertex L) (hq : q ∈ R.edgeSupport) : q ∈ a.2 := by
      have h := hr.2 q hq
      change decide (q ∈ a.2) = R.edgeValue q at h
      rw [hR.open_edges q hq] at h
      exact of_decide_eq_true h
    let f (v : Vertex L) := gaugeHeight a.1 (vertexRep L v)
    have hstep {x y : Vertex L} (h : ∃ q ∈ R.edgeSupport,
        x = (spinEvenEndpoints L q).1 ∧ y = (spinEvenEndpoints L q).2) : f x = f y := by
      obtain ⟨q, hq, rfl, rfl⟩ := h
      dsimp only [f]
      have he := hR.representatives q hq
      rw [he.1, he.2]
      exact (evenAgreements_iff_gaugeHeight a q).mp (hAgree q hq hr)
    have hpath (x y : Vertex L) (h : Relation.EqvGen (fun z w => ∃ q ∈ R.edgeSupport,
        z = (spinEvenEndpoints L q).1 ∧ w = (spinEvenEndpoints L q).2) x y) :
        f x = f y := by
      induction h with
      | rel _ _ h => exact hstep h
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hp := (hR.marked _).mpr (D.plus_sign.trans_ne (by decide))
    have hs := (hr.1 _ hp).trans (hR.positive _ hp)
    exact ⟨⟨⟨(torusSpin_true_iff_four_dvd a.1 (R.spin_even _ hp)).mp hs,
      fun v hv => (hpath _ _ (hR.connected v hv)).symm⟩,
      fun q hq => hopen q (hR.crossing q hq)⟩, hopen⟩

/-- The connected reveal is the homogeneous boundary with its prescribed
open edges on the support of the weighted E8 law. -/
theorem IsHomogeneousOpenReveal.event_iff [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} {R : EvenSpinReveal L} (hR : IsHomogeneousOpenReveal D R)
    (c : ℝ≥0) (hc : 1 ≤ c) {a : State L} (ha : a ∈ (e8PMF L c hc).support) :
    a ∈ e8OpenBoundaryEvent D R.edgeSupport ↔ toSpinState a ∈ R.event := by
  apply event_iff_of_evenAgreements hR
  intro q hq hr
  have hopen : q ∈ a.2 := of_decide_eq_true ((hr.2 q hq).trans (hR.open_edges q hq))
  exact openEdges_subset_evenAgreements_of_support c hc ha hopen

/-- On even periods the agreement condition also follows directly from
the two fixed positive spins, for every actual state. -/
theorem IsHomogeneousOpenReveal.event_iff_of_even {D : PolarDomain L} {R : EvenSpinReveal L}
    (hR : IsHomogeneousOpenReveal D R) (hL : Even L) (a : State L) :
    a ∈ e8OpenBoundaryEvent D R.edgeSupport ↔ toSpinState a ∈ R.event := by
  apply event_iff_of_evenAgreements hR
  intro q hq hr
  obtain ⟨h₁, h₂⟩ := R.endpoints_mem q hq
  exact (mem_evenAgreements_iff_torusSpin hL a.1 q).mpr
    (((hr.1 _ h₁).trans (hR.positive _ h₁)).trans ((hr.1 _ h₂).trans (hR.positive _ h₂)).symm)

/-- The canonical reveal from the crossing squares is a homogeneous
open reveal when its edges connect the boundary. -/
theorem isHomogeneousOpenReveal_homogeneousWindowReveal {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D) (hC : CrossingBoundaryConnected D) :
    IsHomogeneousOpenReveal D (homogeneousWindowReveal D) := by
  classical
  have hm (v : Vertex L) : v ∈ (homogeneousWindowReveal D).spinSupport ↔ D.boundarySign v ≠ none := by
    simp [homogeneousWindowReveal]
  have hq (q : Vertex L) : q ∈ (homogeneousWindowReveal D).edgeSupport ↔ D.CrossingSquare q := by
    simp [homogeneousWindowReveal]
  refine ⟨hm, fun _ _ => rfl, fun _ _ => rfl, fun q => (hq q).mpr,
    fun q h => crossingSquare_evenEndpoints_representatives hD ((hq q).mp h), ?_⟩
  intro v hv
  exact (hC v hv).mono fun _ _ ⟨q, h, hx, hy⟩ => ⟨q, (hq q).mpr h, hx, hy⟩

/-- The additional prescribed edges are redundant for the canonical
crossing-square reveal. -/
theorem e8OpenBoundaryEvent_homogeneousWindowReveal (D : PolarDomain L) :
    e8OpenBoundaryEvent D (homogeneousWindowReveal D).edgeSupport = {a | E8WindowBoundary D a} := by
  classical
  ext a
  exact ⟨fun h => h.1, fun h => ⟨h, fun q hq => h.2 q (by
    simpa [homogeneousWindowReveal] using hq)⟩⟩

/-- On the weighted E8 support, the canonical reveal is the homogeneous
height and edge event. -/
theorem e8WindowBoundary_iff_homogeneousWindowReveal [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D) (hC : CrossingBoundaryConnected D)
    (c : ℝ≥0) (hc : 1 ≤ c) {a : State L} (ha : a ∈ (e8PMF L c hc).support) :
    E8WindowBoundary D a ↔ toSpinState a ∈ (homogeneousWindowReveal D).event := by
  have h := (isHomogeneousOpenReveal_homogeneousWindowReveal hD hC).event_iff c hc ha
  simpa only [e8OpenBoundaryEvent_homogeneousWindowReveal, Set.mem_ofPred_eq] using h

end SquareIce.TorusLimit.DKKLMAuxiliary
