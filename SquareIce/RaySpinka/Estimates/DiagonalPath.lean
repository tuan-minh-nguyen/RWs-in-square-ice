import SquareIce.RaySpinka.Estimates.CloseLoop

set_option autoImplicit false
set_option warningAsError true

/-!
# Diagonal crossings of even domains

For Ray–Spinka, Lemma 4.9, we cut an even diagonal path at its first
and last visits to the internal boundary of a domain. Each diagonal
step consists of two nearest-neighbour steps. Since the intermediate
vertex is odd, we can leave an even domain only from a boundary vertex.
-/

open SquareIce InfiniteVolume RaySpinkaGeneralHeight
namespace SquareIce.RaySpinka.SelectedZero

open FiniteHeight MaximalEvenDomain EvenDomainPadding

/-- The endpoints are joined by a diagonal path of even vertices satisfying $A$. -/
inductive DiagonalPath (A : Lattice → Prop) : Lattice → Lattice → Prop
  | nil {v : Lattice} : EvenVertex v → A v → DiagonalPath A v v
  | cons {v u w : Lattice} : EvenVertex v → A v → DiagonalAdjacent v u →
      DiagonalPath A u w → DiagonalPath A v w

namespace DiagonalPath

variable {A B : Lattice → Prop} {v u w z : Lattice} {E : Finset Lattice}

theorem start (h : DiagonalPath A v w) : A v := by
  cases h with
  | nil _ h | cons _ h _ _ => exact h

theorem start_even (h : DiagonalPath A v w) : EvenVertex v := by
  cases h with
  | nil h _ | cons h _ _ _ => exact h

private theorem append (h : DiagonalPath A v u) (k : DiagonalPath A u w) :
    DiagonalPath A v w := by
  induction h with
  | nil => exact k
  | cons hv ha e _ ih => exact .cons hv ha e (ih k)

theorem reverse (h : DiagonalPath A v w) : DiagonalPath A w v := by
  induction h with
  | nil hv ha => exact .nil hv ha
  | cons hv ha e k ih =>
    refine ih.append (.cons k.start_even k.start ?_ (.nil hv ha))
    simp only [DiagonalAdjacent, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub] at e ⊢
    omega

theorem finish (h : DiagonalPath A v w) : A w := h.reverse.start

theorem finish_even (h : DiagonalPath A v w) : EvenVertex w := h.reverse.start_even

theorem mono_even (h : DiagonalPath A v w) (hAB : ∀ i, EvenVertex i → A i → B i) :
    DiagonalPath B v w := by
  induction h with
  | nil hv ha => exact .nil hv (hAB _ hv ha)
  | cons hv ha e _ ih => exact .cons hv (hAB _ hv ha) e ih

theorem mono (h : DiagonalPath A v w) (hAB : ∀ i, A i → B i) :
    DiagonalPath B v w := h.mono_even (fun i _ => hAB i)

theorem translate (h : DiagonalPath A v w) (hz : EvenVertex z) :
    DiagonalPath (fun i => A (i + z)) (v - z) (w - z) := by
  have he (i : Lattice) (hi : EvenVertex i) : EvenVertex (i - z) := by
    simp only [EvenVertex, Int.even_iff, Prod.fst_sub, Prod.snd_sub] at hz hi ⊢
    omega
  induction h with
  | nil hv ha => exact .nil (he _ hv) (by simpa only [sub_add_cancel])
  | cons hv ha e _ ih =>
    refine .cons (he _ hv) (by simpa only [sub_add_cancel]) ?_ ih
    simp only [DiagonalAdjacent, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub] at e ⊢
    omega

private theorem intermediate (e : DiagonalAdjacent v w) :
    ∃ t, ColoringAdjacent v t ∧ ColoringAdjacent t w := by
  refine ⟨(v.1, w.2), ?_⟩
  simp only [ColoringAdjacent, east, north, DiagonalAdjacent, Prod.ext_iff, true_and, and_true,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at e ⊢
  omega

/-- When $|f| ≥ 2$ along the path, we determine its sign from one endpoint. -/
theorem side {f : Lattice → ℤ} (h : DiagonalPath A v w) (hf : IsHeight f)
    (ha : ∀ i, A i → 2 ≤ |f i|) (hw : 0 < f w) :
    DiagonalPath (fun i => 2 ≤ f i) v w := by
  have hs := (isHeight_iff_adjacent _).mp hf
  induction h with
  | nil hv h =>
    have := le_abs.mp (ha _ h)
    exact .nil hv (by omega)
  | @cons v u w hv h e _ ih =>
    have ht := ih hw
    refine .cons hv ?_ e ht
    obtain ⟨t, e₁, e₂⟩ := intermediate e
    have hu : 2 ≤ f u := ht.start
    have hb := le_abs.mp (ha _ h)
    have h₁ := abs_le.mp (hs _ _ e₁).le
    have h₂ := abs_le.mp (hs _ _ e₂).le
    omega

private theorem exit (hE : EvenBoundary E) (hv : EvenVertex v) (e : DiagonalAdjacent v w)
    (hi : v ∈ E) (ho : w ∉ E) : v ∈ bd E := by
  obtain ⟨t, e₁, e₂⟩ := intermediate e
  refine mem_bd_iff.mpr ⟨hi, t, fun ht => ?_, e₁⟩
  exact (evenVertex_iff_not_of_adjacent e₁).mp hv
    (hE ⟨t, ht⟩ (boundary_of_adjacent_outside ht ho e₂))

theorem first (h : DiagonalPath A v w) (hE : EvenBoundary E) (hi : v ∈ E) (ho : w ∉ E) :
    ∃ j ∈ bd E, DiagonalPath (fun i => i ∈ E ∧ A i) v j := by
  induction h with
  | nil => contradiction
  | @cons v u w hv ha e _ ih =>
    by_cases hu : u ∈ E
    · obtain ⟨j, hj, p⟩ := ih hu ho
      exact ⟨j, hj, .cons hv ⟨hi, ha⟩ e p⟩
    · exact ⟨v, exit hE hv e hi hu, .nil hv ⟨hi, ha⟩⟩

theorem hit (h : DiagonalPath A v w) (hE : EvenBoundary E) (hi : v ∈ E) (ho : w ∉ E) :
    ∃ i ∈ bd E, A i := by
  obtain ⟨i, hi, p⟩ := h.first hE hi ho
  exact ⟨i, hi, p.finish.2⟩

private theorem last_or_outside (h : DiagonalPath A v w) (hE : EvenBoundary E) (ho : w ∉ E) :
    (∃ j ∈ bd E, DiagonalPath (fun i => (i ∉ E ∨ i ∈ bd E) ∧ A i) j w) ∨
      DiagonalPath (fun i => i ∉ E ∧ A i) v w := by
  induction h with
  | nil hv ha => exact Or.inr (.nil hv ⟨ho, ha⟩)
  | @cons v u w hv ha e _ ih =>
    rcases ih ho with h | p
    · exact Or.inl h
    by_cases hi : v ∈ E
    · have hb := exit hE hv e hi p.start.1
      exact Or.inl ⟨v, hb, .cons hv ⟨Or.inr hb, ha⟩ e
        (p.mono (fun _ h => ⟨Or.inl h.1, h.2⟩))⟩
    · exact Or.inr (.cons hv ⟨hi, ha⟩ e p)

theorem last (h : DiagonalPath A v w) (hE : EvenBoundary E) (hi : v ∈ E) (ho : w ∉ E) :
    ∃ j ∈ bd E, DiagonalPath (fun i => (i ∉ E ∨ i ∈ bd E) ∧ A i) j w :=
  (h.last_or_outside hE ho).resolve_right (fun h => h.start.1 hi)

theorem of_walk (p : latticeGraph.Walk v w) (ha : ∀ t ∈ p.support, A (corner t)) :
    DiagonalPath A (corner v) (corner w) := by
  induction p with
  | nil => exact .nil (corner_even _) (ha _ (by simp))
  | cons e p ih =>
    refine .cons (corner_even _) (ha _ (by simp)) ((corner_adj_iff _ _).mp e) (ih ?_)
    exact fun t ht => ha t (by simp [ht])

end DiagonalPath

theorem CrossesAtTwo.path {D : Finset Lattice} {x : Height01 D} {z : Lattice} {b r : ℕ}
    (h : CrossesAtTwo x z b r) :
    ∃ i ∈ vertexBox z b, ∃ j ∉ vertexBox z (2 ^ r * b),
      DiagonalPath (fun i => i ∈ D ∧ extendHeight D x i = 2) i j := by
  obtain ⟨v, w, p, _, hi, ho, ha⟩ := h
  exact ⟨corner v, hi, corner w, ho, .of_walk p ha⟩

end SquareIce.RaySpinka.SelectedZero
