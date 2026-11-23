import SquareIce.Components.CircuitGeometry
import SquareIce.Probability.Rademacher
import SquareIce.Components.SignLaw

/-!
# Finite packing for actual short rectangle crossings

The east rectangle is `x + [n,2n] × [-24n,24n]`.  A short crossing is an
actual signed agreement path from its left side to its right side, contained
in the rectangle.  Every such path meets an explicit vertical interior line.
Pairwise-disjoint crossings therefore have distinct vertices on that line,
so at most `48*n+1` of them exist.  This deterministic estimate is not the
DKKLM exponential tail, and it assumes no independence.
-/

open scoped BigOperators
open Classical
namespace SquareIce

/-- The lattice points of the continuum `crossingRectangleE x n`. -/
noncomputable def eastRectangleLattice (x : ℤ × ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (x.1 + (n : ℤ)) (x.1 + 2 * (n : ℤ))) ×ˢ
    (Finset.Icc (x.2 - 24 * (n : ℤ)) (x.2 + 24 * (n : ℤ)))

/-- The discrete rectangle is exactly the integer-point membership predicate of
the previously formalized continuum rectangle. -/
lemma integerToPlane_mem_crossingRectangleE_iff {x u : ℤ × ℤ} {n : ℕ} :
    Components.integerToPlane u ∈ crossingRectangleE x n ↔
      u ∈ eastRectangleLattice x n := by
  rw [crossingRectangleE, mem_translatedRectangle]
  simp only [eastRectangleLattice, Finset.mem_product, Finset.mem_Icc,
    Components.integerToPlane]
  norm_cast

/-- The vertical integer line at relative abscissa `n + n/2`, intersected with
`crossingRectangleE x n`. -/
noncomputable def eastMiddleLine (x : ℤ × ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  ({x.1 + (n : ℤ) + ((n / 2 : ℕ) : ℤ)} : Finset ℤ) ×ˢ
    (Finset.Icc (x.2 - 24 * (n : ℤ)) (x.2 + 24 * (n : ℤ)))

@[simp] lemma mem_eastMiddleLine {x u : ℤ × ℤ} {n : ℕ} :
    u ∈ eastMiddleLine x n ↔
      u.1 = x.1 + (n : ℤ) + ((n / 2 : ℕ) : ℤ) ∧
      x.2 - 24 * (n : ℤ) ≤ u.2 ∧ u.2 ≤ x.2 + 24 * (n : ℤ) := by
  rw [eastMiddleLine, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]

lemma eastMiddleLine_subset_eastRectangleLattice (x : ℤ × ℤ) (n : ℕ) :
    eastMiddleLine x n ⊆ eastRectangleLattice x n := by
  intro u hu
  rw [mem_eastMiddleLine] at hu
  have hdiv : n / 2 ≤ n := Nat.div_le_self n 2
  have hdivZ : ((n / 2 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hdiv
  simp only [eastRectangleLattice, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, hu.2⟩
  · rw [hu.1]
    omega
  · rw [hu.1]
    omega

@[simp] lemma card_eastMiddleLine (x : ℤ × ℤ) (n : ℕ) :
    (eastMiddleLine x n).card = 48 * n + 1 := by
  simp only [eastMiddleLine, Finset.card_product, Int.card_Icc,
    Finset.card_singleton, one_mul]
  rw [show x.2 + 24 * (n : ℤ) + 1 - (x.2 - 24 * (n : ℤ)) =
    ((48 * n + 1 : ℕ) : ℤ) by omega]
  exact Int.toNat_natCast _

lemma diagonalAdjacent_fst {u v : ℤ × ℤ} (huv : DiagonalAdjacent u v) :
    v.1 = u.1 + 1 ∨ v.1 = u.1 - 1 := by
  rcases huv with h | h | h | h <;> subst v <;> simp

/-- Discrete intermediate value for an actual diagonal path.  Weak
inequalities also cover the degenerate rectangle `n = 0`. -/
lemma exists_fst_eq_of_isChain {k : ℤ} :
    ∀ {γ : List (ℤ × ℤ)}, γ.IsChain DiagonalAdjacent →
      ∀ (hne : γ ≠ []), (γ.head hne).1 ≤ k → k ≤ (γ.getLast hne).1 →
        ∃ u ∈ γ, u.1 = k := by
  intro γ
  induction γ with
  | nil => intro _ hne; exact (hne rfl).elim
  | cons a l ih =>
      intro hchain hne ha hlast
      simp only [List.head_cons] at ha
      by_cases hak : a.1 = k
      · exact ⟨a, by simp, hak⟩
      have ha' : a.1 < k := by omega
      cases l with
      | nil => simp at ha' hlast hak; omega
      | cons b l =>
          by_cases hbk : b.1 = k
          · exact ⟨b, by simp, hbk⟩
          have hab : DiagonalAdjacent a b := (List.isChain_cons_cons.mp hchain).1
          have hb : b.1 < k := by
            rcases diagonalAdjacent_fst hab with h | h <;> omega
          have hlast' : k ≤ ((b :: l).getLast (by simp)).1 := by
            simpa only [List.getLast_cons_cons] using hlast
          obtain ⟨u, hu, huk⟩ := ih (List.isChain_cons_cons.mp hchain).2
            (by simp) (by simpa using hb.le) hlast'
          exact ⟨u, by simp [hu], huk⟩

/-- A left-to-right path in the actual signed agreement graph, contained in
`crossingRectangleE x n`.  Nodup makes it self-avoiding as in DKKLM. -/
def EastShortCrossing (h : ℤ × ℤ → ℤ) (κ : ℤ) (x : ℤ × ℤ) (n : ℕ)
    (γ : List (ℤ × ℤ)) : Prop :=
  SignedAgreementPath h κ γ ∧ γ.Nodup ∧
    (∀ u ∈ γ, u ∈ eastRectangleLattice x n) ∧
    ∃ hne : γ ≠ [],
      (γ.head hne).1 = x.1 + (n : ℤ) ∧
      (γ.getLast hne).1 = x.1 + 2 * (n : ℤ)

lemma eastShortCrossing_nonempty {h : ℤ × ℤ → ℤ} {κ : ℤ} {x : ℤ × ℤ} {n : ℕ}
    {γ : List (ℤ × ℤ)} (C : EastShortCrossing h κ x n γ) : γ ≠ [] :=
  C.2.2.2.choose

lemma eastShortCrossing_head {h : ℤ × ℤ → ℤ} {κ : ℤ} {x : ℤ × ℤ} {n : ℕ}
    {γ : List (ℤ × ℤ)} (C : EastShortCrossing h κ x n γ) :
    (γ.head (eastShortCrossing_nonempty C)).1 = x.1 + (n : ℤ) := by
  obtain ⟨hne, hhead, hlast⟩ := C.2.2.2
  simpa only [Subsingleton.elim hne (eastShortCrossing_nonempty C)] using hhead

lemma eastShortCrossing_last {h : ℤ × ℤ → ℤ} {κ : ℤ} {x : ℤ × ℤ} {n : ℕ}
    {γ : List (ℤ × ℤ)} (C : EastShortCrossing h κ x n γ) :
    (γ.getLast (eastShortCrossing_nonempty C)).1 = x.1 + 2 * (n : ℤ) := by
  obtain ⟨hne, hhead, hlast⟩ := C.2.2.2
  simpa only [Subsingleton.elim hne (eastShortCrossing_nonempty C)] using hlast

/-- Every actual left-to-right short crossing meets the vertical interior line. -/
theorem eastShortCrossing_meets_middleLine {h : ℤ × ℤ → ℤ} {κ : ℤ} {x : ℤ × ℤ}
    {n : ℕ} {γ : List (ℤ × ℤ)} (C : EastShortCrossing h κ x n γ) :
    ∃ u ∈ γ, u ∈ eastMiddleLine x n := by
  obtain ⟨hne, hhead, hlast⟩ := C.2.2.2
  have hdiv : n / 2 ≤ n := Nat.div_le_self n 2
  have hdivZ : ((n / 2 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hdiv
  have hheadle : (γ.head hne).1 ≤ x.1 + (n : ℤ) + ((n / 2 : ℕ) : ℤ) := by
    rw [hhead]
    omega
  have hlastge : x.1 + (n : ℤ) + ((n / 2 : ℕ) : ℤ) ≤ (γ.getLast hne).1 := by
    rw [hlast]
    omega
  have hchain : γ.IsChain DiagonalAdjacent :=
    C.1.2.imp (fun _ _ hab => hab.1)
  obtain ⟨u, hu, huk⟩ := exists_fst_eq_of_isChain hchain hne hheadle hlastge
  have huR := C.2.2.1 u hu
  simp only [eastRectangleLattice, Finset.mem_product, Finset.mem_Icc] at huR
  exact ⟨u, hu, mem_eastMiddleLine.mpr ⟨huk, huR.2⟩⟩

/-- A short crossing with either selected sign.  Forgetting the sign and the
cyclic order makes the DKKLM alternating-crossing event weaker, not stronger. -/
def SomeEastShortCrossing (h : ℤ × ℤ → ℤ) (x : ℤ × ℤ) (n : ℕ)
    (γ : List (ℤ × ℤ)) : Prop := ∃ κ, EastShortCrossing h κ x n γ

/-- The subtype of actual either-sign short crossings. -/
abbrev EastShortCrossingPath (h : ℤ × ℤ → ℤ) (x : ℤ × ℤ) (n : ℕ) :=
  {γ : List (ℤ × ℤ) // SomeEastShortCrossing h x n γ}

namespace EastShortCrossingPath

variable {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ} {n : ℕ}

/-- A selected sign carried by the crossing. -/
noncomputable def sign (γ : EastShortCrossingPath h x n) : ℤ :=
  Classical.choose γ.2

lemma crossing (γ : EastShortCrossingPath h x n) :
    EastShortCrossing h γ.sign x n γ.1 := Classical.choose_spec γ.2

/-- The selected sign of an actual nonempty crossing is unique. -/
lemma sign_eq_of_crossing (γ : EastShortCrossingPath h x n) {κ : ℤ}
    (C : EastShortCrossing h κ x n γ.1) : γ.sign = κ := by
  have hne := eastShortCrossing_nonempty C
  have hu := List.head_mem hne
  exact (evenSpin_mem_signedAgreementPath γ.crossing.1 hu).symm.trans
    (evenSpin_mem_signedAgreementPath C.1 hu)

lemma sign_eq_one_or_neg_one (γ : EastShortCrossingPath h x n) :
    γ.sign = 1 ∨ γ.sign = -1 := by
  have hne := eastShortCrossing_nonempty γ.crossing
  have hu := List.head_mem hne
  rw [← evenSpin_mem_signedAgreementPath γ.crossing.1 hu]
  exact evenSpin_eq_or h _

/-- A canonical middle-line vertex of a crossing. -/
noncomputable def middleVertex (γ : EastShortCrossingPath h x n) : ℤ × ℤ :=
  Classical.choose (eastShortCrossing_meets_middleLine γ.crossing)

lemma middleVertex_mem_path (γ : EastShortCrossingPath h x n) :
    γ.middleVertex ∈ γ.1 :=
  (Classical.choose_spec (eastShortCrossing_meets_middleLine γ.crossing)).1

lemma middleVertex_mem_line (γ : EastShortCrossingPath h x n) :
    γ.middleVertex ∈ eastMiddleLine x n :=
  (Classical.choose_spec (eastShortCrossing_meets_middleLine γ.crossing)).2

end EastShortCrossingPath

/-- Vertex-disjointness of a finite family of actual short crossings. -/
def PairwiseDisjointCrossingFamily {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ} {n : ℕ}
    (F : Finset (EastShortCrossingPath h x n)) : Prop :=
  ∀ γ ∈ F, ∀ δ ∈ F, γ ≠ δ → γ.1.Disjoint δ.1

/-- The middle-vertex map is injective on every pairwise-disjoint family. -/
theorem middleVertex_injOn_of_pairwiseDisjoint {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ}
    {n : ℕ} {F : Finset (EastShortCrossingPath h x n)}
    (hF : PairwiseDisjointCrossingFamily F) :
    Set.InjOn (fun γ : EastShortCrossingPath h x n => γ.middleVertex) F := by
  intro γ hγ δ hδ heq
  change γ.middleVertex = δ.middleVertex at heq
  by_contra hne
  have hd : γ.1.Disjoint δ.1 := hF γ hγ δ hδ hne
  have hgm : γ.middleVertex ∈ γ.1 := γ.middleVertex_mem_path
  have hdm : γ.middleVertex ∈ δ.1 := by
    rw [heq]
    exact δ.middleVertex_mem_path
  exact (List.disjoint_left.mp hd hgm) hdm

/-- Exact finite packing bound: a pairwise-disjoint family in the `n` by `48n`
rectangle has at most `48*n+1` left-to-right paths. -/
theorem card_pairwiseDisjointCrossingFamily_le {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ}
    {n : ℕ} {F : Finset (EastShortCrossingPath h x n)}
    (hF : PairwiseDisjointCrossingFamily F) : F.card ≤ 48 * n + 1 := by
  rw [← card_eastMiddleLine x n]
  exact Finset.card_le_card_of_injOn
    (fun γ : EastShortCrossingPath h x n => γ.middleVertex)
    (fun γ _hγ => γ.middleVertex_mem_line)
    (middleVertex_injOn_of_pairwiseDisjoint hF)

/-- The event that at least `m` pairwise-disjoint actual short crossings exist.
No independence or sign-alternation assumption is hidden in this definition. -/
def DisjointEastCrossingCountAtLeast (h : ℤ × ℤ → ℤ) (x : ℤ × ℤ) (n m : ℕ) :
    Prop := ∃ F : Finset (EastShortCrossingPath h x n),
      PairwiseDisjointCrossingFamily F ∧ m ≤ F.card

theorem not_disjointEastCrossingCountAtLeast {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ}
    {n m : ℕ} (hm : 48 * n + 1 < m) :
    ¬ DisjointEastCrossingCountAtLeast h x n m := by
  rintro ⟨F, hF, hmF⟩
  have hcard := card_pairwiseDisjointCrossingFamily_le hF
  omega

/-- Consequently the exceeding-count event has probability zero under every
finite uniform law.  The nontrivial input is the actual path-packing theorem,
not a model-specific independence assumption. -/
theorem expect_disjointEastCrossingCountAtLeast_eq_zero {Ω : Type*} [Fintype Ω]
    (h : Ω → ℤ × ℤ → ℤ) (x : ℤ × ℤ) {n m : ℕ} (hm : 48 * n + 1 < m) :
    (𝔼 ω : Ω, if DisjointEastCrossingCountAtLeast (h ω) x n m then (1 : ℝ) else 0) = 0 := by
  rw [Fintype.expect_eq_sum_div_card]
  have hsum : (∑ _ω : Ω, if DisjointEastCrossingCountAtLeast (h _ω) x n m
      then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro ω _hω
    rw [if_neg (not_disjointEastCrossingCountAtLeast hm)]
  rw [hsum, zero_div]

/-- The same probability-zero conclusion on an actual finite conditioned
square-ice height ensemble, with its integrated uniform law. -/
theorem conditional_disjointEastCrossingCountAtLeast_expect_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {seeds : ι → ℤ × ℤ}
    (E : HeightEnsemble seeds) (g : ℤ × ℤ → ℤ) (x : ℤ × ℤ) {n m : ℕ}
    (hm : 48 * n + 1 < m) :
    (𝔼 h : (E.condition g).Config,
      if DisjointEastCrossingCountAtLeast h.1.1 x n m then (1 : ℝ) else 0) = 0 := by
  exact expect_disjointEastCrossingCountAtLeast_eq_zero
    (fun h : (E.condition g).Config => h.1.1) x hm

/-- A linearly ordered family of disjoint actual crossings whose selected
signs alternate.  Dropping the cyclic-order and outermost-sign conditions only
enlarges the class, which is safe for upper tails. -/
def AlternatingEastCrossingList {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ} {n : ℕ}
    (l : List (EastShortCrossingPath h x n)) : Prop :=
  l.Pairwise (fun γ δ => γ.1.Disjoint δ.1) ∧
    (l.map EastShortCrossingPath.sign).IsChain (fun κ τ => τ = -κ)

/-- At least `m` disjoint actual short crossings with linearly alternating
selected signs. -/
def AlternatingEastCrossingCountAtLeast (h : ℤ × ℤ → ℤ) (x : ℤ × ℤ) (n m : ℕ) :
    Prop := ∃ l : List (EastShortCrossingPath h x n),
      AlternatingEastCrossingList l ∧ m ≤ l.length

/-- Forget the ordering of an alternating family while retaining its exact
cardinality and disjointness. -/
theorem disjointEastCrossingCountAtLeast_of_alternating
    {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ} {n m : ℕ}
    (A : AlternatingEastCrossingCountAtLeast h x n m) :
    DisjointEastCrossingCountAtLeast h x n m := by
  obtain ⟨l, ⟨hpair, halt⟩, hm⟩ := A
  have hne : l.Pairwise (fun γ δ => γ ≠ δ) := hpair.imp (by
    intro γ δ hd heq
    subst δ
    have hmem := List.head_mem (eastShortCrossing_nonempty γ.crossing)
    exact (List.disjoint_left.mp hd hmem) hmem)
  have hnodup : l.Nodup := List.nodup_iff_pairwise_ne.mpr hne
  refine ⟨l.toFinset, ?_, ?_⟩
  · intro γ hγ δ hδ hγδ
    let _ : Std.Symm (fun γ δ : EastShortCrossingPath h x n => γ.1.Disjoint δ.1) :=
      ⟨fun _ _ hd => hd.symm⟩
    exact hpair.forall (List.mem_toFinset.mp hγ) (List.mem_toFinset.mp hδ) hγδ
  · rw [List.toFinset_card_of_nodup hnodup]
    exact hm

theorem not_alternatingEastCrossingCountAtLeast {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ}
    {n m : ℕ} (hm : 48 * n + 1 < m) :
    ¬ AlternatingEastCrossingCountAtLeast h x n m := fun A =>
  not_disjointEastCrossingCountAtLeast hm
    (disjointEastCrossingCountAtLeast_of_alternating A)

/-- Uniform finite-law form for the actual sign-alternating crossing event. -/
theorem expect_alternatingEastCrossingCountAtLeast_eq_zero {Ω : Type*} [Fintype Ω]
    (h : Ω → ℤ × ℤ → ℤ) (x : ℤ × ℤ) {n m : ℕ} (hm : 48 * n + 1 < m) :
    (𝔼 ω : Ω,
      if AlternatingEastCrossingCountAtLeast (h ω) x n m then (1 : ℝ) else 0) = 0 := by
  rw [Fintype.expect_eq_sum_div_card]
  have hsum : (∑ _ω : Ω, if AlternatingEastCrossingCountAtLeast (h _ω) x n m
      then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro ω _hω
    rw [if_neg (not_alternatingEastCrossingCountAtLeast hm)]
  rw [hsum, zero_div]

end SquareIce
