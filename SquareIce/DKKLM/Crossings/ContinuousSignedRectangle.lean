import SquareIce.Components.Annuli.ActualContinuousArmStatistics
import SquareIce.TorusLimit.SourceJordanArm
import SquareIce.Components.Crossings.OrderedRectangleCrossings
import SquareIce.DKKLM.Crossings.RectanglePathOrder

set_option autoImplicit false
set_option warningAsError true

/-!
# From signed traces to lattice paths

A continuous path in the trace of a finite signed agreement graph joins
vertices in the same graph component. We prove this by separating the
finite union of edges of the initial component from the other edges.
The resulting lattice path uses only the vertices of the given graph.
-/

open Set

namespace SquareIce

private theorem isClosed_latticeEdgeTrace {G : Set ((ℤ × ℤ) × (ℤ × ℤ))}
    (hG : G.Finite) : IsClosed (latticeEdgeTrace G) := by
  have heq : latticeEdgeTrace G = ⋃ e ∈ G, segment ℝ (Pick.toReal e.1) (Pick.toReal e.2) := by
    ext z
    simp only [latticeEdgeTrace, mem_ofPred_eq, mem_iUnion, exists_prop]
    rfl
  rw [heq]
  apply hG.isClosed_biUnion
  intro e _
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

private theorem SignedAgreementPath.append_singleton
    {height : ℤ × ℤ → ℤ} {sign : ℤ} {p : List (ℤ × ℤ)} {u v : ℤ × ℤ}
    (hp : SignedAgreementPath height sign p) (hu : p.getLast? = some u)
    (huv : (u, v) ∈ signedContinuousAgreementEdges height sign) :
    SignedAgreementPath height sign (p ++ [v]) := by
  refine ⟨List.forall_iff_forall_mem.mpr ?_, hp.2.append (List.isChain_singleton v) ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact (List.forall_iff_forall_mem.mp hp.1) z hz
    · rw [List.mem_singleton] at hz
      subst z
      exact ⟨evenFace_of_diagonal huv.1.1 huv.1.2.1, huv.1.2.2.symm.trans huv.2⟩
  · intro z hz w hw
    simp only [hu, List.head?_cons, Option.mem_some] at hz hw
    subst z
    subst w
    exact huv.1

/-- Two even vertices connected by a continuous path in a finite graph
of signed edges are connected by a signed lattice path with the same endpoints. -/
theorem exists_signedAgreementPath_of_continuous_finset_trace
    {height : ℤ × ℤ → ℤ} {sign : ℤ} {u v : ℤ × ℤ}
    (hu : EvenFace u) (hv : EvenFace v) (D : Finset (ℤ × ℤ))
    (γ : Path (Pick.toReal u) (Pick.toReal v))
    (hγ : range γ ⊆ latticeEdgeTrace
      {e | e.1 ∈ D ∧ e.2 ∈ D ∧ e ∈ signedContinuousAgreementEdges height sign}) :
    ∃ p : List (ℤ × ℤ), p.head? = some u ∧ p.getLast? = some v ∧
      SignedAgreementPath height sign p ∧ ∀ z ∈ p, z ∈ D := by
  let G : Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
    {e | e.1 ∈ D ∧ e.2 ∈ D ∧ e ∈ signedContinuousAgreementEdges height sign}
  let rel (a b : ℤ × ℤ) := (a, b) ∈ G
  let reach (a : ℤ × ℤ) := Relation.ReflTransGen rel u a
  let H : Set ((ℤ × ℤ) × (ℤ × ℤ)) := {e ∈ G | reach e.1}
  let N : Set ((ℤ × ℤ) × (ℤ × ℤ)) := {e ∈ G | ¬ reach e.1}
  let A := latticeEdgeTrace H
  let B := latticeEdgeTrace N
  have hG : G.Finite := (D ×ˢ D).finite_toSet.subset
    (fun e h => Finset.mem_product.mpr ⟨h.1, h.2.1⟩)
  have hA : IsClosed A := isClosed_latticeEdgeTrace (hG.subset (fun _ h => h.1))
  have hB : IsClosed B := isClosed_latticeEdgeTrace (hG.subset (fun _ h => h.1))
  have hstep {e : (ℤ × ℤ) × (ℤ × ℤ)} (he : e ∈ G) : reach e.1 ↔ reach e.2 := by
    refine ⟨fun h => h.tail he, fun h => h.tail ?_⟩
    exact ⟨he.2.1, he.1, agreementDiagonal_symm he.2.2.1, he.2.2.1.2.2.symm.trans he.2.2.2⟩
  have hdisj : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨e, he, hz⟩ ⟨f, hf, hz'⟩
    have heA : AgreementDiagonal height e.1 e.2 := he.1.2.2.1
    have hfA : AgreementDiagonal height f.1 f.2 := hf.1.2.2.1
    rcases common_endpoint_of_even_diagonal_segment_intersection heA.1 heA.2.1 hfA.1 hfA.2.1
        ⟨hz, hz'⟩ with heq | heq | heq | heq
    · exact hf.2 (heq ▸ he.2)
    · exact hf.2 ((hstep hf.1).mpr (heq ▸ he.2))
    · exact hf.2 (heq ▸ (hstep he.1).mp he.2)
    · exact hf.2 ((hstep hf.1).mpr (heq ▸ (hstep he.1).mp he.2))
  have hcover : range γ ⊆ A ∪ B := by
    intro z hz
    obtain ⟨e, he, hp⟩ := hγ hz
    by_cases hreach : reach e.1
    · exact Or.inl ⟨e, ⟨he, hreach⟩, hp⟩
    · exact Or.inr ⟨e, ⟨he, hreach⟩, hp⟩
  have hends (w : ℤ × ℤ) (hw : EvenFace w) (hwr : Pick.toReal w ∈ range γ) :
      ∃ e ∈ G, (w = e.1 ∨ w = e.2) ∧
        Pick.toReal w ∈ segment ℝ (Pick.toReal e.1) (Pick.toReal e.2) := by
    obtain ⟨e, he, hp⟩ := hγ hwr
    exact ⟨e, he,
      eq_endpoint_of_even_mem_diagonal_segment he.2.2.1.1 he.2.2.1.2.1 hw hp, hp⟩
  have hur : Pick.toReal u ∈ range γ := ⟨0, γ.source⟩
  have hvr : Pick.toReal v ∈ range γ := ⟨1, γ.target⟩
  obtain ⟨e, he, heu, heSeg⟩ := hends u hu hur
  have heu' : reach e.1 := by
    rcases heu with h | h
    · exact h ▸ Relation.ReflTransGen.refl
    · exact (hstep he).mpr (h ▸ Relation.ReflTransGen.refl)
  have huA : Pick.toReal u ∈ A := ⟨e, ⟨he, heu'⟩, heSeg⟩
  have hvReach : reach v := by
    by_contra hv'
    obtain ⟨f, hf, hfv, hfSeg⟩ := hends v hv hvr
    have hf' : ¬ reach f.1 := fun hr => hv' (hfv.elim (fun h => h.symm ▸ hr)
      (fun h => h.symm ▸ (hstep hf).mp hr))
    have hvB : Pick.toReal v ∈ B := ⟨f, ⟨hf, hf'⟩, hfSeg⟩
    have hsub' : range γ ⊆ Bᶜ ∪ Aᶜ := by
      intro z _
      by_cases hz : z ∈ B
      · exact Or.inr (fun hzA => Set.disjoint_left.mp hdisj hzA hz)
      · exact Or.inl hz
    obtain ⟨z, hzr, hzB, hzA⟩ := isPreconnected_range γ.continuous Bᶜ Aᶜ
      hB.isOpen_compl hA.isOpen_compl hsub'
      ⟨Pick.toReal u, hur, fun h => Set.disjoint_left.mp hdisj huA h⟩
      ⟨Pick.toReal v, hvr, fun h => Set.disjoint_left.mp hdisj h hvB⟩
    exact (hcover hzr).elim hzA hzB
  have huData : u ∈ D ∧ evenSpin height u = sign := by
    rcases heu with h | h
    · exact h.symm ▸ ⟨he.1, he.2.2.2⟩
    · exact h.symm ▸ ⟨he.2.1, he.2.2.1.2.2.symm.trans he.2.2.2⟩
  have hw (z : ℤ × ℤ) (hz : reach z) :
      ∃ p : List (ℤ × ℤ), p.head? = some u ∧ p.getLast? = some z ∧
        SignedAgreementPath height sign p ∧ ∀ w ∈ p, w ∈ D := by
    induction hz with
    | refl =>
      exact ⟨[u], rfl, rfl, ⟨by simpa using And.intro hu huData.2, List.isChain_singleton u⟩,
        by simpa using huData.1⟩
    | @tail z w _ hz ih =>
      obtain ⟨p, hp, hz', hpSign, hpD⟩ := ih
      have hne : p ≠ [] := by rintro rfl; simp at hp
      refine ⟨p ++ [w], by simpa only [List.head?_append_of_ne_nil p hne] using hp,
        by simp only [List.getLast?_append_cons, List.getLast?_singleton],
        hpSign.append_singleton hz' hz.2.2, ?_⟩
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hpD a ha
      · rw [List.mem_singleton] at ha
        exact ha.symm ▸ hz.2.1
  exact hw v hvReach

namespace OrderedRectangleCrossings

/-- Progress in the direction of a rectangle crossing, for real points. -/
def realCrossingProgress (d : Fin 4) (z : ℝ × ℝ) : ℝ :=
  if d = 0 ∨ d = 2 then z.1 else -z.2

/-- The side order of real points in a crossing rectangle. -/
def realCrossingOrder (d : Fin 4) (z : ℝ × ℝ) : ℝ :=
  if d = 0 ∨ d = 2 then -z.2 else z.1

@[simp] theorem realCrossingProgress_toReal (d : Fin 4) (z : ℤ × ℤ) :
    realCrossingProgress d (Pick.toReal z) = (crossingProgress d z : ℝ) := by
  by_cases hd : d = 0 ∨ d = 2 <;> simp [realCrossingProgress, crossingProgress, Pick.toReal, hd]

@[simp] theorem realCrossingOrder_toReal (d : Fin 4) (z : ℤ × ℤ) :
    realCrossingOrder d (Pick.toReal z) = (crossingOrder d z : ℝ) := by
  by_cases hd : d = 0 ∨ d = 2 <;> simp [realCrossingOrder, crossingOrder, Pick.toReal, hd]

private theorem abs_progress_sub_le_dist (d : Fin 4) (u v : ℝ × ℝ) :
    |realCrossingProgress d u - realCrossingProgress d v| ≤ dist u v := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  by_cases hd : d = 0 ∨ d = 2
  · simpa only [realCrossingProgress, if_pos hd] using (le_max_left |u.1 - v.1| |u.2 - v.2|)
  · simpa only [realCrossingProgress, if_neg hd, neg_sub_neg, abs_sub_comm u.2 v.2] using
      (le_max_right |u.1 - v.1| |u.2 - v.2|)

private theorem abs_order_sub_le_dist (d : Fin 4) (u v : ℝ × ℝ) :
    |realCrossingOrder d u - realCrossingOrder d v| ≤ dist u v := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  by_cases hd : d = 0 ∨ d = 2
  · simpa only [realCrossingOrder, if_pos hd, neg_sub_neg, abs_sub_comm u.2 v.2] using
      (le_max_right |u.1 - v.1| |u.2 - v.2|)
  · simpa only [realCrossingOrder, if_neg hd] using (le_max_left |u.1 - v.1| |u.2 - v.2|)

private theorem diagonal_progress_step (d : Fin 4) {u v : ℤ × ℤ}
    (h : DiagonalAdjacent u v) :
    crossingProgress d v - crossingProgress d u = 1 ∨
      crossingProgress d v - crossingProgress d u = -1 := by
  rw [diagonalAdjacent_iff_coords] at h
  by_cases hd : d = 0 ∨ d = 2 <;> simp only [crossingProgress, hd, if_true, if_false] <;> omega

private theorem diagonal_dist_eq_one {u v : ℤ × ℤ} (h : DiagonalAdjacent u v) :
    dist (Pick.toReal u) (Pick.toReal v) = 1 := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have hf := diagonal_progress_step 0 h
  have hs := diagonal_progress_step 1 h
  norm_num [crossingProgress] at hf hs
  have hf' : (v.1 : ℝ) - u.1 = 1 ∨ (v.1 : ℝ) - u.1 = -1 := by exact_mod_cast hf
  have hs' : -(v.2 : ℝ) - (-(u.2 : ℝ)) = 1 ∨ -(v.2 : ℝ) - (-(u.2 : ℝ)) = -1 := by
    exact_mod_cast hs
  change max |(u.1 : ℝ) - v.1| |(u.2 : ℝ) - v.2| = 1
  have hx : |(u.1 : ℝ) - v.1| = 1 := by
    rcases hf' with h₁ | h₁
    · rw [show (u.1 : ℝ) - v.1 = -1 by linarith]
      norm_num
    · rw [show (u.1 : ℝ) - v.1 = 1 by linarith]
      norm_num
  have hy : |(u.2 : ℝ) - v.2| = 1 := by
    rcases hs' with h₂ | h₂
    · rw [show (u.2 : ℝ) - v.2 = 1 by linarith]
      norm_num
    · rw [show (u.2 : ℝ) - v.2 = -1 by linarith]
      norm_num
  rw [hx, hy, max_self]

/-- At an integer progress value, a point of a signed trace is an even
vertex. Diagonal edges have unit progress increments. -/
theorem exists_evenFace_of_mem_signedTrace_integer_progress
    {height : ℤ × ℤ → ℤ} {sign a : ℤ} {z : ℝ × ℝ}
    (d : Fin 4) (hz : z ∈ latticeEdgeTrace (signedContinuousAgreementEdges height sign))
    (ha : realCrossingProgress d z = (a : ℝ)) :
    ∃ u : ℤ × ℤ, EvenFace u ∧ Pick.toReal u = z := by
  obtain ⟨⟨u, v⟩, he, hp⟩ := hz
  change z ∈ segment ℝ (Pick.toReal u) (Pick.toReal v) at hp
  rw [segment_eq_image'] at hp
  obtain ⟨t, ht, htEq⟩ := hp
  have hlin : (crossingProgress d u : ℝ) +
      t * ((crossingProgress d v : ℝ) - crossingProgress d u) = (a : ℝ) := by
    have h := congrArg (realCrossingProgress d) htEq
    rw [ha] at h
    by_cases hd : d = 0 ∨ d = 2
    · simp only [realCrossingProgress, if_pos hd] at h
      change (u.1 : ℝ) + t * ((v.1 : ℝ) - u.1) = (a : ℝ) at h
      simpa only [crossingProgress, if_pos hd] using h
    · simp only [realCrossingProgress, if_neg hd] at h
      change -((u.2 : ℝ) + t * ((v.2 : ℝ) - u.2)) = (a : ℝ) at h
      simp only [crossingProgress, if_neg hd, Int.cast_neg]
      linarith
  have ht01 : t = 0 ∨ t = 1 := by
    rcases diagonal_progress_step d he.1.1 with h | h
    · have h' : (crossingProgress d v : ℝ) - crossingProgress d u = 1 := by exact_mod_cast h
      rw [h', mul_one] at hlin
      have hlo : crossingProgress d u ≤ a := by
        exact_mod_cast (show (crossingProgress d u : ℝ) ≤ a by linarith [ht.1])
      have hhi : a ≤ crossingProgress d u + 1 := by
        exact_mod_cast (show (a : ℝ) ≤ (crossingProgress d u : ℝ) + 1 by linarith [ht.2])
      have heq : a = crossingProgress d u ∨ a = crossingProgress d u + 1 := by omega
      rcases heq with h | h
      · left; push_cast [h] at hlin; linarith
      · right; push_cast [h] at hlin; linarith
    · have h' : (crossingProgress d v : ℝ) - crossingProgress d u = -1 := by exact_mod_cast h
      rw [h', mul_neg, mul_one] at hlin
      have hlo : crossingProgress d u - 1 ≤ a := by
        exact_mod_cast (show (crossingProgress d u : ℝ) - 1 ≤ a by linarith [ht.2])
      have hhi : a ≤ crossingProgress d u := by
        exact_mod_cast (show (a : ℝ) ≤ (crossingProgress d u : ℝ) by linarith [ht.1])
      have heq : a = crossingProgress d u ∨ a = crossingProgress d u - 1 := by omega
      rcases heq with h | h
      · left; push_cast [h] at hlin; linarith
      · right; push_cast [h] at hlin; linarith
  rcases ht01 with rfl | rfl
  · exact ⟨u, he.1.2.1, by simpa only [zero_smul, add_zero] using htEq⟩
  · have hsum : Pick.toReal u + (Pick.toReal v - Pick.toReal u) = Pick.toReal v := by abel
    exact ⟨v, evenFace_of_diagonal he.1.1 he.1.2.1, by
      simpa only [one_smul, hsum] using htEq⟩

private def faceAtProgressOrder (d : Fin 4) (v : ℤ × ℤ) : ℤ × ℤ :=
  if d = 0 ∨ d = 2 then (v.1, -v.2) else (v.2, -v.1)

private theorem progressOrder_faceAt (d : Fin 4) (v : ℤ × ℤ) :
    crossingProgress d (faceAtProgressOrder d v) = v.1 ∧
      crossingOrder d (faceAtProgressOrder d v) = v.2 := by
  by_cases hd : d = 0 ∨ d = 2 <;>
    simp [faceAtProgressOrder, crossingProgress, crossingOrder, hd]

private theorem faceAt_progressOrder (d : Fin 4) (v : ℤ × ℤ) :
    faceAtProgressOrder d (crossingProgress d v, crossingOrder d v) = v := by
  by_cases hd : d = 0 ∨ d = 2 <;>
    simp [faceAtProgressOrder, crossingProgress, crossingOrder, hd]

/-- A signed continuous crossing with integral progress endpoints has a
signed lattice crossing with the same endpoints. One unit is added on
each transverse side to retain the endpoints of all retained edges. -/
theorem exists_signedAgreementPath_in_integralRectangle_of_continuous
    {height : ℤ × ℤ → ℤ} {sign a b : ℤ} {l u : ℝ} {p q : ℝ × ℝ} (d : Fin 4)
    (γ : Path p q) (hp : realCrossingProgress d p = (a : ℝ))
    (hq : realCrossingProgress d q = (b : ℝ))
    (hside : ∀ t ∈ Ioo (0 : ℝ) 1,
      realCrossingProgress d (γ.extend t) ∈ Ioo (a : ℝ) (b : ℝ) ∧
        realCrossingOrder d (γ.extend t) ∈ Icc l u)
    (hsigned : range γ ⊆ latticeEdgeTrace (signedContinuousAgreementEdges height sign)) :
    ∃ (v w : ℤ × ℤ) (π : List (ℤ × ℤ)), Pick.toReal v = p ∧ Pick.toReal w = q ∧
      π.head? = some v ∧ π.getLast? = some w ∧ SignedAgreementPath height sign π ∧
      ∀ z ∈ π, crossingProgress d z ∈ Icc a b ∧ (crossingOrder d z : ℝ) ∈ Icc (l - 1) (u + 1) := by
  classical
  obtain ⟨v, hv, hvp⟩ := exists_evenFace_of_mem_signedTrace_integer_progress d
    (hsigned ⟨0, γ.source⟩) hp
  obtain ⟨w, hw, hwq⟩ := exists_evenFace_of_mem_signedTrace_integer_progress d
    (hsigned ⟨1, γ.target⟩) hq
  let lower : ℤ := ⌈l - 1⌉
  let upper : ℤ := ⌊u + 1⌋
  let D := ((Finset.Icc a b) ×ˢ (Finset.Icc lower upper)).image (faceAtProgressOrder d)
  have hD (z : ℤ × ℤ) : z ∈ D ↔
      crossingProgress d z ∈ Icc a b ∧ (crossingOrder d z : ℝ) ∈ Icc (l - 1) (u + 1) := by
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hx
      obtain ⟨h₁, h₂⟩ := progressOrder_faceAt d x
      rw [h₁, h₂]
      exact ⟨Finset.mem_Icc.mp hx₁,
        Int.ceil_le.mp (Finset.mem_Icc.mp hx₂).1, Int.le_floor.mp (Finset.mem_Icc.mp hx₂).2⟩
    · intro hz
      exact Finset.mem_image.mpr ⟨(crossingProgress d z, crossingOrder d z),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hz.1,
          Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hz.2.1, Int.le_floor.mpr hz.2.2⟩⟩,
        faceAt_progressOrder d z⟩
  let G : Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
    {e | e.1 ∈ D ∧ e.2 ∈ D ∧ e ∈ signedContinuousAgreementEdges height sign}
  have hclosed : IsClosed (latticeEdgeTrace G) := isClosed_latticeEdgeTrace
    ((D ×ˢ D).finite_toSet.subset (fun e h => Finset.mem_product.mpr ⟨h.1, h.2.1⟩))
  have hmid : Ioo (0 : ℝ) 1 ⊆ γ.extend ⁻¹' latticeEdgeTrace G := by
    intro t ht
    obtain ⟨hpro, hord⟩ := hside t ht
    have hγt : γ.extend t ∈ range γ := by rw [← γ.extend_range]; exact mem_range_self t
    obtain ⟨e, he, hz⟩ := hsigned hγt
    change γ.extend t ∈ segment ℝ (Pick.toReal e.1) (Pick.toReal e.2) at hz
    have hd := diagonal_dist_eq_one he.1.1
    have hd₁ : dist (γ.extend t) (Pick.toReal e.1) ≤ 1 :=
      (segment_subset_closedBall_left _ _ hz).trans hd.le
    have hd₂ : dist (γ.extend t) (Pick.toReal e.2) ≤ 1 :=
      (segment_subset_closedBall_right _ _ hz).trans hd.le
    have hkeep (z : ℤ × ℤ) (habs : dist (γ.extend t) (Pick.toReal z) ≤ 1) : z ∈ D := by
      have hpx := (abs_progress_sub_le_dist d (γ.extend t) (Pick.toReal z)).trans habs
      have hpy := (abs_order_sub_le_dist d (γ.extend t) (Pick.toReal z)).trans habs
      rw [realCrossingProgress_toReal] at hpx
      rw [realCrossingOrder_toReal] at hpy
      obtain ⟨hpx₁, hpx₂⟩ := abs_le.mp hpx
      obtain ⟨hpy₁, hpy₂⟩ := abs_le.mp hpy
      have hlo : a - 1 < crossingProgress d z := by
        exact_mod_cast (show (a : ℝ) - 1 < (crossingProgress d z : ℝ) by linarith [hpro.1])
      have hhi : crossingProgress d z < b + 1 := by
        exact_mod_cast (show (crossingProgress d z : ℝ) < (b : ℝ) + 1 by linarith [hpro.2])
      exact (hD z).mpr ⟨⟨by omega, by omega⟩, ⟨by linarith [hord.1], by linarith [hord.2]⟩⟩
    exact ⟨e, ⟨hkeep _ hd₁, hkeep _ hd₂, he⟩, hz⟩
  have hclosure := closure_minimal hmid (hclosed.preimage γ.continuous_extend)
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hclosure
  have hγD : range γ ⊆ latticeEdgeTrace G := by
    rintro z ⟨t, rfl⟩
    simpa only [Path.extend_extends'] using
      (show γ.extend (t : ℝ) ∈ latticeEdgeTrace G from hclosure t.2)
  obtain ⟨π, hp', hq', hπ, hπD⟩ := exists_signedAgreementPath_of_continuous_finset_trace
    hv hw D (γ.cast hvp hwq) (by simpa only [Path.cast_coe] using hγD)
  exact ⟨v, w, π, hvp, hwq, hp', hq', hπ, fun z hz => (hD z).mp (hπD z hz)⟩

/-- Disjoint continuous crossings of an integral strip with alternating
signs and ordered endpoints on one side give an ordered lattice family.
The transverse interval is enlarged by one unit on each side. -/
theorem hasOrderedCrossingsInRectangle_of_continuous
    {height : ℤ × ℤ → ℤ} {m : ℕ} {a b sign : ℤ} {l u : ℝ} (d : Fin 4) (hab : a ≤ b)
    {p q : Fin m → ℝ × ℝ} (γ : ∀ i, Path (p i) (q i))
    (hp : ∀ i, realCrossingProgress d (p i) = (a : ℝ))
    (hq : ∀ i, realCrossingProgress d (q i) = (b : ℝ))
    (horder : StrictMono (fun i => realCrossingOrder d (q i)) ∨
      StrictMono (fun i => realCrossingOrder d (p i)))
    (hside : ∀ i t, t ∈ Ioo (0 : ℝ) 1 →
      realCrossingProgress d ((γ i).extend t) ∈ Ioo (a : ℝ) (b : ℝ) ∧
        realCrossingOrder d ((γ i).extend t) ∈ Icc l u)
    (hsigned : ∀ i, range (γ i) ⊆ latticeEdgeTrace (signedContinuousAgreementEdges height
      (if i.val % 2 = 0 then sign else -sign)))
    (hdisj : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j)))) :
    HasOrderedCrossingsInRectangle height d (a : ℝ) (l - 1) ((b : ℝ) - a)
      (u + 1 - (l - 1)) sign m := by
  let f (z : ℝ × ℝ) := (realCrossingProgress d z, realCrossingOrder d z)
  have hf : Continuous f := by
    by_cases hd : d = 0 ∨ d = 2
    · simp only [f, realCrossingProgress, realCrossingOrder, if_pos hd]
      fun_prop
    · simp only [f, realCrossingProgress, realCrossingOrder, if_neg hd]
      fun_prop
  have hfinj : Function.Injective f := by
    intro v w h
    have hp' := congrArg Prod.fst h
    have hq' := congrArg Prod.snd h
    by_cases hd : d = 0 ∨ d = 2
    · simp only [f, realCrossingProgress, realCrossingOrder, if_pos hd, neg_inj] at hp' hq'
      exact Prod.ext hp' hq'
    · simp only [f, realCrossingProgress, realCrossingOrder, if_neg hd, neg_inj] at hp' hq'
      exact Prod.ext hq' hp'
  let δ (i : Fin m) := (γ i).map hf
  have hδ : ∀ i τ, (δ i τ).1 ∈ Icc (a : ℝ) (b : ℝ) := by
    intro i τ
    change realCrossingProgress d (γ i τ) ∈ Icc (a : ℝ) (b : ℝ)
    rcases τ.2.1.eq_or_lt with h₀ | h₀
    · have ht : τ = 0 := Subtype.ext h₀.symm
      rw [ht, (γ i).source, hp]
      exact left_mem_Icc.mpr (by exact_mod_cast hab)
    rcases τ.2.2.eq_or_lt with h₁ | h₁
    · have ht : τ = 1 := Subtype.ext h₁
      rw [ht, (γ i).target, hq]
      exact right_mem_Icc.mpr (by exact_mod_cast hab)
    · have hh := (hside i τ ⟨h₀, h₁⟩).1
      rw [Path.extend_extends' (γ i) τ] at hh
      exact ⟨hh.1.le, hh.2.le⟩
  have hδdis : Pairwise (fun i j => Disjoint (range (δ i)) (range (δ j))) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨v, hv⟩ ⟨w, hw⟩
    have heq : f (γ j w) = f (γ i v) := hw.trans hv.symm
    exact Set.disjoint_left.mp (hdisj hij) ⟨v, rfl⟩ ⟨w, hfinj heq⟩
  have hleft : StrictMono (fun i => realCrossingOrder d (p i)) := horder.elim
    (strictMono_target_iff_source_of_disjoint_horizontal_paths δ hp hq hδ hδdis).mp id
  have hι (i : Fin m) := exists_signedAgreementPath_in_integralRectangle_of_continuous d
    (γ i) (hp i) (hq i) (hside i) (hsigned i)
  choose v w π hv hw hhead hlast hπ hπMem using hι
  refine ⟨v, fun i j hij => ?_, fun i => ⟨π i, w i, hhead i, hlast i, ?_, ?_, ?_, hπ i⟩⟩
  · have hlt : realCrossingOrder d (p i) < realCrossingOrder d (p j) := hleft hij
    rw [← hv i, ← hv j, realCrossingOrder_toReal, realCrossingOrder_toReal] at hlt
    exact_mod_cast hlt
  · rw [← realCrossingProgress_toReal, hv, hp]
  · rw [add_sub_cancel, ← realCrossingProgress_toReal, hw, hq]
  · intro z hz
    obtain ⟨h₁, h₂⟩ := hπMem i z hz
    have hb : ((a : ℝ) + ((b : ℝ) - a)) = b := by ring
    have hu : l - 1 + (u + 1 - (l - 1)) = u + 1 := by ring
    rw [hb, hu]
    exact ⟨⟨by exact_mod_cast h₁.1, by exact_mod_cast h₁.2⟩, h₂⟩

end OrderedRectangleCrossings
end SquareIce
