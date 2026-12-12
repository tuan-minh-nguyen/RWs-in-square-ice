import SquareIce.RaySpinka.Estimates.BoundaryNesting

set_option autoImplicit false
set_option warningAsError true

/-!
# Comparing nested level boundaries with the maximal choices

For the lower estimate in Ray–Spinka, Proposition 4.1, (4.2), we only
require a sequence of nested domains with successive boundary levels
differing by two. We prove that if there are $n+1$ such boundaries in
the annulus, the maximal exploration visits at least $n$ of its own
essential boundaries in the annulus.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight FiniteColoringModel MaximalEvenDomain Coupling EvenDomainPadding

variable {D E F G I J B : Finset Lattice} {x : Height01 E} {L K R S : ℤ} {q u n : ℕ}

/-- After a boundary at level $R$, we have $n$ further boundaries
enclosing the inner box, with changes of level of absolute value two. -/
def Further (q : ℕ) (x : Height01 E) : ℕ → Finset Lattice → ℤ → Prop
  | 0, I, _ => vertexBox 0 (2 ^ q) ⊆ I
  | n + 1, I, R => ∃ J S, |S - R| = 2 ∧
      Admissible I 0 (fun v => extendHeight E x v = S) J ∧ Further q x n J S

/-- We allow any first even level. We impose no maximality condition on
the nested domains between the two boxes. -/
def NestedBoundaries (q u : ℕ) : ℕ → Height01 E → Prop
  | 0, _ => True
  | n + 1, x => ∃ I R, Even R ∧
      Admissible (vertexBox 0 (2 ^ (q + u))) 0 (fun v => extendHeight E x v = R) I ∧
      Further q x n I R

private theorem Further.box (h : Further q x n I R) : vertexBox 0 (2 ^ q) ⊆ I := by
  induction n generalizing I R with
  | zero => exact h
  | succ n ih =>
    obtain ⟨J, S, _, hj, ht⟩ := h
    exact (ih ht).trans hj.1

/-- At least one of the two nested levels differs from the current
level by at least two. We can therefore enclose the second domain by
the next maximal domain. -/
private theorem next_pair (hD : FiniteSimplyConnected D) (hDE : D ⊆ E) (hL : Even L)
    (hb : ∀ v ∈ bd D, extendHeight E x v = L)
    (hi : Admissible D 0 (fun v => extendHeight E x v = R) I) (hR : Even R)
    (hj : Admissible I 0 (fun v => extendHeight E x v = S) J) (hs : |S - R| = 2) :
    ∃ F K, Next x D L F K ∧ J ⊆ F := by
  by_cases hr : R = L
  · subst R
    exact next_enclosing hD hDE hL hb (G := J) (R := S) ⟨hj.1.trans hi.1, hj.2⟩ hs.ge
  have hd : 2 ≤ |R - L| := by
    rw [Int.even_iff] at hL hR
    have := le_abs_self (R - L)
    have := neg_le_abs (R - L)
    omega
  obtain ⟨F, K, s, hf⟩ := next_enclosing hD hDE hL hb hi hd
  exact ⟨F, K, s, hj.1.trans hf⟩

/-- Until the exploration enters the outer box, it retains the entire
first witness domain. For unequal levels we apply nesting. At equal
levels we apply maximality. -/
private theorem retain (s : Next x D L F K) (hf : ¬ F ⊆ B)
    (hi : Admissible D 0 (fun v => extendHeight E x v = R) I) (hIB : I ⊆ B) :
    I ⊆ F := by
  by_cases he : R = K
  · refine s.largest I ⟨hi.1, hi.2.1, hi.2.2.1, fun v hv => ⟨(hi.2.2.2 v hv).1, ?_⟩⟩
    dsimp only
    rw [(hi.2.2.2 v hv).2, he, s.jump]
  exact (boundary_nested hi s.level he).resolve_right fun h => hf (h.trans hIB)

private theorem enter_box {D : Finset Lattice} {L : ℤ} (hD : FiniteSimplyConnected D) (hDE : D ⊆ E) (hL : Even L)
    (hb : ∀ v ∈ bd D, extendHeight E x v = L)
    (hi : Admissible D 0 (fun v => extendHeight E x v = R) I) (hIB : I ⊆ B) (hR : Even R)
    (hj : Admissible I 0 (fun v => extendHeight E x v = S) J) (hs : |S - R| = 2) :
    ∃ F K, Entry x B D L F K ∧ J ⊆ F ∧ F ⊆ E ∧ FiniteSimplyConnected F ∧ Even K ∧
      ∀ v ∈ bd F, extendHeight E x v = K := by
  obtain ⟨F, K, s, hJF⟩ := next_pair hD hDE hL hb hi hR hj hs
  have hFE := s.level.1.trans hDE
  have hF := s.level.2.2.1
  have hK (v) (hv : v ∈ bd F) := (s.level.2.2.2 v hv).2
  by_cases hf : F ⊆ B
  · exact ⟨F, K, .hit s hf, hJF, hFE, hF, s.even, hK⟩
  have hlt : F.card < D.card :=
    next_strict hb s.level (by have := s.jump; rintro rfl; simp at this)
  obtain ⟨A, H, t, ha⟩ := enter_box hF hFE s.even hK
    ⟨retain s hf hi hIB, hi.2⟩ hIB hR hj hs
  exact ⟨A, H, .skip s hf t, ha⟩
termination_by D.card

private theorem extend_path {i : ℕ} (p : AnnulusPath q u x (fun _ => True) i D L)
    (hD : FiniteSimplyConnected D) (hDE : D ⊆ E) (hL : Even L)
    (hb : ∀ v ∈ bd D, extendHeight E x v = L)
    (hi : Admissible D 0 (fun v => extendHeight E x v = R) I) (hR : Even R)
    (h : Further q x n I R) :
    ∃ F K, AnnulusPath q u x (fun _ => True) (i + n) F K := by
  induction n generalizing D L I R i with
  | zero => exact ⟨D, L, p⟩
  | succ n ih =>
    obtain ⟨J, S, hs, hj, ht⟩ := h
    obtain ⟨F, K, s, hJF⟩ := next_pair hD hDE hL hb hi hR hj hs
    have hS : Even S := by
      rw [Int.even_iff] at hR ⊢
      rw [abs_eq (by decide : (0 : ℤ) ≤ 2)] at hs
      omega
    rw [show i + (n + 1) = i + 1 + n by omega]
    exact ih (.succ p s (ht.box.trans hJF) trivial) s.level.2.2.1 (s.level.1.trans hDE)
      s.even (fun v hv => (s.level.2.2.2 v hv).2) ⟨hJF, hj.2⟩ hS ht

theorem inAnnulus_of_nested (hE : FiniteSimplyConnected E) (he : EvenBoundary E)
    (hbox : vertexBox 0 (2 ^ (q + u)) ⊆ E)
    (h : NestedBoundaries q u (n + 2) x) : InAnnulus q u (n + 1) x := by
  obtain ⟨I, R, hR, hi, J, S, hs, hj, ht⟩ := h
  have hb (v : Lattice) (hv : v ∈ bd E) : extendHeight E x v = 0 := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    rw [extendHeight, dif_pos w.2]
    exact height_boundary_zero he x w hw
  obtain ⟨F, K, e, hJF, hFE, hF, hK, hbF⟩ := enter_box hE (Finset.Subset.refl E)
    Even.zero hb (I := I) (R := R) ⟨hi.1.trans hbox, hi.2⟩ hi.1 hR hj hs
  have hS : Even S := by
    rw [Int.even_iff] at hR ⊢
    rw [abs_eq (by decide : (0 : ℤ) ≤ 2)] at hs
    omega
  have p : AnnulusPath q u x (fun _ => True) 0 F K := .first e (ht.box.trans hJF) trivial
  have hh := extend_path p hF hFE hK hbF (I := J) (R := S) ⟨hJF, hj.2⟩ hS ht
  rw [Nat.zero_add] at hh
  exact hh

/-- We lose at most one boundary when passing to the maximal choices. -/
theorem probability_miss_le_nested [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (hE : FiniteSimplyConnected E) (he : EvenBoundary E) (q u n : ℕ)
    (hbox : vertexBox 0 (2 ^ (q + u)) ⊆ E) :
    probability (PMF.uniformOfFintype (Height01 E)) {x | NestedLoss.miss q u x} ≤
      probability (PMF.uniformOfFintype (Height01 E))
        {x | ¬ NestedBoundaries q u (n + 1) x} + 2 / (2 ^ n : ℝ) := by
  cases n with
  | zero =>
    rw [pow_zero, div_one]
    exact (probability_le_one _ _).trans (le_add_of_nonneg_of_le (probability_nonneg _ _) (by norm_num))
  | succ n =>
    refine (probability_miss_le q u n).trans (add_le_add (probability_mono ?_) ?_)
    · exact fun _ hn hh => hn (inAnnulus_of_nested hE he hbox hh)
    · rw [pow_succ, ← div_div, div_right_comm, div_self (by norm_num : (2 : ℝ) ≠ 0)]

end SquareIce.RaySpinka.SelectedZero
