import SquareIce.Probability.RaySpinkaGenuineExplorationLawM2
import SquareIce.Components.SpinSigns

/-!
# Simple diagonal essential-child geometry

Ray--Spinka defines a level loop as a simple `×`-loop on which the height is
constant (Section 4.1, around lines 556--565 of `3color_bernoulli.tex`).  This
module keeps that closed-list geometry explicit.  The broader `LoopGeometry`
is only a cardinal separating certificate and is not by itself a simple
`×`-loop.

The two main results are the eligible-envelope and same-domain height
uniqueness statements for these source loops.  Equal-height circuits are
covered directly by their union.  Different-height circuits are disjoint;
their diagonal chains are subdivided through odd vertices, and the exact
separation fields then prove nesting.  Equal filled domains with disjoint
circuits are excluded by a shortest-path argument.

No probability law or outermost selector is changed here.
-/

open scoped BigOperators
namespace SquareIce.RaySpinka.SimpleDiagonalGeometry

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open LoopGeometry

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- The source's simple even `×`-loop, in its closed-list convention.  The
closing vertex is the only repetition, and there are four nontrivial diagonal
steps.  `5 ≤ length` counts the repeated closing occurrence. -/
structure SimpleDiagonalLoop (γ : LoopGeometry v) : Prop where
  even : γ.circuit.Forall EvenVertex
  chain : γ.circuit.IsChain DiagonalAdjacent
  closed : γ.circuit.head? = γ.circuit.getLast?
  simple : γ.circuit.dropLast.Nodup
  nontrivial : 5 ≤ γ.circuit.length

/-- An eligible child with precisely the source's simple even diagonal-loop
geometry. -/
def SimpleDiagonalChildGeometry {h : ℤ × ℤ → ℤ}
    (γ : LoopGeometry v) (parent : EssentialLoopDatum h v) : Prop :=
  EssentialChildGeometry γ parent ∧ SimpleDiagonalLoop γ

/-- The envelope statement restricted to the actual source children.  The
witness is a certified eligible `LoopGeometry`, as required by the integrated
selector; its own circuit need not be simple. -/
def SimpleDiagonalChildEnvelope {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) : Prop :=
  ∀ γ δ : LoopGeometry v,
    SimpleDiagonalChildGeometry γ parent →
      SimpleDiagonalChildGeometry δ parent →
        ∃ ε : LoopGeometry v, EssentialChildGeometry ε parent ∧
          γ.enclosed ∪ δ.enclosed ⊆ ε.enclosed

/-- The actual circuit height is determined by the common enclosed domain. -/
def SimpleDiagonalChildHeightUnique {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) : Prop :=
  ∀ γ δ : LoopGeometry v,
    SimpleDiagonalChildGeometry γ parent →
      SimpleDiagonalChildGeometry δ parent →
        γ.enclosed = δ.enclosed →
          circuitHeight γ h = circuitHeight δ h

private lemma coloringStep_symm {z w : ℤ × ℤ} (h : ColoringAdjacent z w) :
    ColoringAdjacent w z := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inr (Or.inr (Or.inl h.symm))

private lemma avoidingStep_symm {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (h : AvoidingColoringStep C z w) : AvoidingColoringStep C w z :=
  ⟨coloringStep_symm h.1, h.2.2, h.2.1⟩

private lemma avoidingReach_symm {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep C) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) w z := by
  induction h with
  | refl => exact .refl
  | tail hzw hxy ih => exact Relation.ReflTransGen.head (avoidingStep_symm hxy) ih

private lemma avoidingReach_mono {C D : List (ℤ × ℤ)}
    (hCD : ∀ z ∈ D, z ∈ C) {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep C) z w) :
    Relation.ReflTransGen (AvoidingColoringStep D) z w := by
  induction h with
  | refl => exact .refl
  | tail hab hbw ih =>
      exact ih.tail ⟨hbw.1, fun hz => hbw.2.1 (hCD _ hz),
        fun hz => hbw.2.2 (hCD _ hz)⟩

private lemma exterior_reach {v : ℤ × ℤ} {h : ℤ × ℤ → ℤ} {q : ℤ}
    (γ : CertifiedLevelLoop h v q) {z : ℤ × ℤ} (hz : z ∉ γ.enclosed) :
    Relation.ReflTransGen (AvoidingColoringStep γ.circuit) z γ.exterior := by
  by_contra hn
  exact hz ((γ.separates z).mpr (Or.inr hn))

private lemma exterior_reach_of_mem_not_circuit {v : ℤ × ℤ} {h : ℤ × ℤ → ℤ}
    {q : ℤ} (γ : CertifiedLevelLoop h v q) {z : ℤ × ℤ}
    (hz : z ∈ γ.enclosed) (hzc : z ∉ γ.circuit) :
    ¬ Relation.ReflTransGen (AvoidingColoringStep γ.circuit) z γ.exterior :=
  ((γ.separates z).mp hz).resolve_left hzc

private lemma reach_of_exterior_exterior {v : ℤ × ℤ} {h : ℤ × ℤ → ℤ} {q : ℤ}
    (γ : CertifiedLevelLoop h v q) {z w : ℤ × ℤ}
    (hz : z ∉ γ.enclosed) (hw : w ∉ γ.enclosed) :
    Relation.ReflTransGen (AvoidingColoringStep γ.circuit) z w :=
  (exterior_reach γ hz).trans (avoidingReach_symm (exterior_reach γ hw))

/-- Explicit bounded cardinal paths, used only for the shortest-path argument. -/
private inductive Steps (r : (ℤ × ℤ) → (ℤ × ℤ) → Prop) :
    ℕ → (ℤ × ℤ) → (ℤ × ℤ) → Prop where
  | refl (z) : Steps r 0 z z
  | head {n z w x} : r z w → Steps r n w x → Steps r (n + 1) z x

private lemma steps_trans {r : (ℤ × ℤ) → (ℤ × ℤ) → Prop}
    {m n : ℕ} {z w x : ℤ × ℤ}
    (p : Steps r m z w) (q : Steps r n w x) : Steps r (m + n) z x := by
  induction p with
  | refl => simpa using q
  | @head k a b c hab p ih =>
      rw [show (k + 1) + n = (k + n) + 1 by omega]
      exact Steps.head hab (ih q)

private lemma steps_toRefl {n : ℕ} {z w : ℤ × ℤ} (p : Steps ColoringAdjacent n z w) :
    Relation.ReflTransGen ColoringAdjacent z w := by
  induction p with
  | refl => exact .refl
  | head hxy _ ih => exact Relation.ReflTransGen.head hxy ih

private lemma refl_toSteps {z w : ℤ × ℤ}
    (p : Relation.ReflTransGen ColoringAdjacent z w) : ∃ n, Steps ColoringAdjacent n z w := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .refl _⟩
  | @head x y hxy hyw ih =>
      obtain ⟨n, q⟩ := ih
      exact ⟨n + 1, .head hxy q⟩

private lemma avoidingSteps_toRefl {C : List (ℤ × ℤ)} {n : ℕ} {z w : ℤ × ℤ}
    (p : Steps (AvoidingColoringStep C) n z w) : Relation.ReflTransGen (AvoidingColoringStep C) z w := by
  induction p with
  | refl => exact .refl
  | head hxy _ ih => exact Relation.ReflTransGen.head hxy ih

private lemma avoidingRefl_toSteps {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (p : Relation.ReflTransGen (AvoidingColoringStep C) z w) : ∃ n, Steps (AvoidingColoringStep C) n z w := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .refl _⟩
  | @head x y hxy hyw ih =>
      obtain ⟨n, q⟩ := ih
      exact ⟨n + 1, .head hxy q⟩

private lemma eastSteps (z : ℤ × ℤ) (n : ℕ) :
    Steps ColoringAdjacent n z (z.1 + (n : ℤ), z.2) := by
  induction n generalizing z with
  | zero => simpa using Steps.refl z
  | succ n ih =>
      have hstep : ColoringAdjacent z (z.1 + 1, z.2) :=
        Or.inl (by apply Prod.ext <;> simp [east])
      have q := ih (z.1 + 1, z.2)
      have hend : ((z.1 + 1 : ℤ) + (n : ℤ), z.2) =
          (z.1 + ((n + 1 : ℕ) : ℤ), z.2) := by
        apply Prod.ext <;> simp [Nat.cast_add, Nat.cast_one] <;> ring
      rw [← hend]
      exact .head hstep q

private lemma westSteps (z : ℤ × ℤ) (n : ℕ) :
    Steps ColoringAdjacent n z (z.1 - (n : ℤ), z.2) := by
  induction n generalizing z with
  | zero => simpa using Steps.refl z
  | succ n ih =>
      have hstep : ColoringAdjacent z (z.1 - 1, z.2) :=
        Or.inr (Or.inl (by apply Prod.ext <;> simp [east]))
      have q := ih (z.1 - 1, z.2)
      have hend : ((z.1 - 1 : ℤ) - (n : ℤ), z.2) =
          (z.1 - ((n + 1 : ℕ) : ℤ), z.2) := by
        apply Prod.ext <;> simp [Nat.cast_add, Nat.cast_one] <;> ring
      rw [← hend]
      exact .head hstep q

private lemma northSteps (z : ℤ × ℤ) (n : ℕ) :
    Steps ColoringAdjacent n z (z.1, z.2 + (n : ℤ)) := by
  induction n generalizing z with
  | zero => simpa using Steps.refl z
  | succ n ih =>
      have hstep : ColoringAdjacent z (z.1, z.2 + 1) :=
        Or.inr (Or.inr (Or.inl (by apply Prod.ext <;> simp [north])))
      have q := ih (z.1, z.2 + 1)
      have hend : (z.1, (z.2 + 1 : ℤ) + (n : ℤ)) =
          (z.1, z.2 + ((n + 1 : ℕ) : ℤ)) := by
        apply Prod.ext <;> simp [Nat.cast_add, Nat.cast_one] <;> ring
      rw [← hend]
      exact .head hstep q

private lemma southSteps (z : ℤ × ℤ) (n : ℕ) :
    Steps ColoringAdjacent n z (z.1, z.2 - (n : ℤ)) := by
  induction n generalizing z with
  | zero => simpa using Steps.refl z
  | succ n ih =>
      have hstep : ColoringAdjacent z (z.1, z.2 - 1) :=
        Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [north])))
      have q := ih (z.1, z.2 - 1)
      have hend : (z.1, (z.2 - 1 : ℤ) - (n : ℤ)) =
          (z.1, z.2 - ((n + 1 : ℕ) : ℤ)) := by
        apply Prod.ext <;> simp [Nat.cast_add, Nat.cast_one] <;> ring
      rw [← hend]
      exact .head hstep q

private lemma horizontalSteps (z : ℤ × ℤ) (x : ℤ) : ∃ n, Steps ColoringAdjacent n z (x, z.2) := by
  by_cases hx : z.1 ≤ x
  · let n := (x - z.1).toNat
    refine ⟨n, ?_⟩
    have heq : z.1 + (n : ℤ) = x := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    simpa [heq] using eastSteps z n
  · have hxz : x ≤ z.1 := by omega
    let n := (z.1 - x).toNat
    refine ⟨n, ?_⟩
    have heq : z.1 - (n : ℤ) = x := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    simpa [heq] using westSteps z n

private lemma verticalSteps (z : ℤ × ℤ) (y : ℤ) : ∃ n, Steps ColoringAdjacent n z (z.1, y) := by
  by_cases hy : z.2 ≤ y
  · let n := (y - z.2).toNat
    refine ⟨n, ?_⟩
    have heq : z.2 + (n : ℤ) = y := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    simpa [heq] using northSteps z n
  · have hyz : y ≤ z.2 := by omega
    let n := (z.2 - y).toNat
    refine ⟨n, ?_⟩
    have heq : z.2 - (n : ℤ) = y := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    simpa [heq] using southSteps z n

private lemma anySteps (z w : ℤ × ℤ) : ∃ n, Steps ColoringAdjacent n z w := by
  obtain ⟨m, p⟩ := horizontalSteps z w.1
  obtain ⟨n, q⟩ := verticalSteps (w.1, z.2) w.2
  exact ⟨m + n, steps_trans p q⟩


private lemma parent_exterior_not_mem_child {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent) :
    parent.certificate.exterior ∉ γ.enclosed := by
  intro hz
  exact parent.certificate.exterior_not_mem (hγ.1 hz)

private lemma mem_child_enclosed_iff_not_reach_parent {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent) {z : ℤ × ℤ} (hzc : z ∉ γ.circuit) :
    z ∈ γ.enclosed ↔
      ¬ Relation.ReflTransGen (AvoidingColoringStep γ.circuit)
        z parent.certificate.exterior := by
  have hpe := parent_exterior_not_mem_child hγ
  constructor
  · intro hz hp
    have hn := exterior_reach_of_mem_not_circuit γ hz hzc
    exact hn (hp.trans (exterior_reach γ hpe))
  · intro hn
    by_contra hz
    exact hn ((exterior_reach γ hz).trans
      (avoidingReach_symm (exterior_reach γ hpe)))

private lemma steps_split_avoiding (D : List (ℤ × ℤ)) {n : ℕ} {z e : ℤ × ℤ}
    (hz : z ∉ D) (p : Steps ColoringAdjacent n z e) :
    Steps (AvoidingColoringStep D) n z e ∨
      ∃ m < n, ∃ d ∈ D, Steps ColoringAdjacent m d e := by
  induction p with
  | refl => exact Or.inl (.refl _)
  | @head k x y w hxy q ih =>
      by_cases hy : y ∈ D
      · exact Or.inr ⟨k, Nat.lt_succ_self _, y, hy, q⟩
      · have hx : x ∉ D := hz
        rcases ih hy with hfree | hhit
        · exact Or.inl (.head ⟨hxy, hx, hy⟩ hfree)
        · obtain ⟨m, hm, d, hd, q'⟩ := hhit
          exact Or.inr ⟨m, by omega, d, hd, q'⟩

private lemma not_mutually_blocked (C D : List (ℤ × ℤ))
    (hdis : C.Disjoint D) {c e : ℤ × ℤ} (hcC : c ∈ C)
    (hC : ∀ w ∈ C, ¬ Relation.ReflTransGen (AvoidingColoringStep D) w e)
    (hD : ∀ w ∈ D, ¬ Relation.ReflTransGen (AvoidingColoringStep C) w e) : False := by
  let P : ℕ → Prop := fun n =>
    (∃ w ∈ C, Steps ColoringAdjacent n w e) ∨
      (∃ w ∈ D, Steps ColoringAdjacent n w e)
  have hP : ∃ n, P n := by
    obtain ⟨m, p⟩ := anySteps c e
    exact ⟨m, Or.inl ⟨c, hcC, p⟩⟩
  have hn := Nat.find_spec hP
  change (∃ w ∈ C, Steps ColoringAdjacent (Nat.find hP) w e) ∨
    (∃ w ∈ D, Steps ColoringAdjacent (Nat.find hP) w e) at hn
  rcases hn with ⟨w, hwC, hp⟩ | ⟨w, hwD, hp⟩
  · have hwD : w ∉ D := List.disjoint_left.mp hdis hwC
    rcases steps_split_avoiding D hwD hp with hfree | hhit
    · exact hC w hwC (avoidingSteps_toRefl hfree)
    · obtain ⟨m, hm, u, hu, q⟩ := hhit
      have hle : Nat.find hP ≤ m := Nat.find_le (Or.inr ⟨u, hu, q⟩)
      omega
  · have hwC : w ∉ C := List.disjoint_left.mp hdis.symm hwD
    rcases steps_split_avoiding C hwC hp with hfree | hhit
    · exact hD w hwD (avoidingSteps_toRefl hfree)
    · obtain ⟨m, hm, u, hu, q⟩ := hhit
      have hle : Nat.find hP ≤ m := Nat.find_le (Or.inl ⟨u, hu, q⟩)
      omega

private lemma diagonalAdjacent_symm {z w : ℤ × ℤ}
    (h : DiagonalAdjacent z w) : DiagonalAdjacent w z := by
  rcases h with h | h | h | h
  · right; left; rw [h]; abel
  · left; rw [h]; abel
  · right; right; right; rw [h]; abel
  · right; right; left; rw [h]; abel

private lemma not_even_add_one_zero {z : ℤ × ℤ} (hz : EvenVertex z) :
    ¬ EvenVertex (z + (1, 0)) := by
  rw [EvenVertex, Int.even_iff] at hz ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_one, Prod.snd_one,
    Prod.fst_zero, Prod.snd_zero]
  omega

private lemma not_even_sub_one_zero {z : ℤ × ℤ} (hz : EvenVertex z) :
    ¬ EvenVertex (z - (1, 0)) := by
  rw [EvenVertex, Int.even_iff] at hz ⊢
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_one, Prod.snd_one,
    Prod.fst_zero, Prod.snd_zero]
  omega

private lemma diagonalStep_avoiding {D : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (hzw : DiagonalAdjacent z w) (hz : EvenVertex z)
    (hD : D.Forall EvenVertex) (hzD : z ∉ D) (hwD : w ∉ D) :
    Relation.ReflTransGen (AvoidingColoringStep D) z w := by
  have hEvenD : ∀ d ∈ D, EvenVertex d := List.forall_iff_forall_mem.mp hD
  rcases hzw with h | h | h | h
  · subst w
    let m := z + (1, 0)
    have hm : ¬ EvenVertex m := not_even_add_one_zero hz
    have hmD : m ∉ D := fun hmD => hm (hEvenD m hmD)
    have h₁ : AvoidingColoringStep D z m :=
      ⟨Or.inl (by apply Prod.ext <;> simp [east, m]), hzD, hmD⟩
    have h₂ : AvoidingColoringStep D m (z + (1, 1)) :=
      ⟨Or.inr (Or.inr (Or.inl (by apply Prod.ext <;> simp [north, m]))), hmD, hwD⟩
    exact Relation.ReflTransGen.head h₁ (Relation.ReflTransGen.single h₂)
  · subst w
    let m := z - (1, 0)
    have hm : ¬ EvenVertex m := not_even_sub_one_zero hz
    have hmD : m ∉ D := fun hmD => hm (hEvenD m hmD)
    have h₁ : AvoidingColoringStep D z m :=
      ⟨Or.inr (Or.inl (by apply Prod.ext <;> simp [east, m])), hzD, hmD⟩
    have h₂ : AvoidingColoringStep D m (z - (1, 1)) :=
      ⟨Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [north, m]))), hmD, hwD⟩
    exact Relation.ReflTransGen.head h₁ (Relation.ReflTransGen.single h₂)
  · subst w
    let m := z + (1, 0)
    have hm : ¬ EvenVertex m := not_even_add_one_zero hz
    have hmD : m ∉ D := fun hmD => hm (hEvenD m hmD)
    have h₁ : AvoidingColoringStep D z m :=
      ⟨Or.inl (by apply Prod.ext <;> simp [east, m]), hzD, hmD⟩
    have h₂ : AvoidingColoringStep D m (z + (1, -1)) :=
      ⟨Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [north, m]))), hmD, hwD⟩
    exact Relation.ReflTransGen.head h₁ (Relation.ReflTransGen.single h₂)
  · subst w
    let m := z - (1, 0)
    have hm : ¬ EvenVertex m := not_even_sub_one_zero hz
    have hmD : m ∉ D := fun hmD => hm (hEvenD m hmD)
    have h₁ : AvoidingColoringStep D z m :=
      ⟨Or.inr (Or.inl (by apply Prod.ext <;> simp [east, m])), hzD, hmD⟩
    have h₂ : AvoidingColoringStep D m (z - (1, -1)) :=
      ⟨Or.inr (Or.inr (Or.inl (by apply Prod.ext <;> simp [north, m]))), hmD, hwD⟩
    exact Relation.ReflTransGen.head h₁ (Relation.ReflTransGen.single h₂)

private lemma head_chainReach_avoiding {L D : List (ℤ × ℤ)} (hne : L ≠ [])
    (hchain : L.IsChain DiagonalAdjacent) (hEven : L.Forall EvenVertex)
    (hD : D.Forall EvenVertex) (hdis : L.Disjoint D)
    {u : ℤ × ℤ} (hu : u ∈ L) :
    Relation.ReflTransGen (AvoidingColoringStep D) (L.head hne) u := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons a t =>
      induction t generalizing a with
      | nil =>
          simp only [List.mem_singleton] at hu
          subst u
          exact .refl
      | cons b t ih =>
          rw [List.isChain_cons_cons] at hchain
          have hEvenA : EvenVertex a := by
            exact List.forall_iff_forall_mem.mp hEven a (by simp)
          have haD : a ∉ D := List.disjoint_left.mp hdis (by simp)
          have hbD : b ∉ D := List.disjoint_left.mp hdis (by simp)
          have hstep := diagonalStep_avoiding hchain.1 hEvenA hD haD hbD
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hu
          · exact .refl
          · apply hstep.trans
            have hEvenTail : (b :: t).Forall EvenVertex :=
              List.forall_iff_forall_mem.mpr (fun x hx =>
                List.forall_iff_forall_mem.mp hEven x (by simp [hx]))
            have hdisTail : (b :: t).Disjoint D :=
              List.disjoint_left.mpr (fun x hx =>
                List.disjoint_left.mp hdis (by simp [hx]))
            exact ih b (by simp) hchain.2 hEvenTail hdisTail (by simpa using hu)

private lemma simpleLoop_reach_avoiding {γ : LoopGeometry v}
    (hγ : SimpleDiagonalLoop γ) {D : List (ℤ × ℤ)}
    (hD : D.Forall EvenVertex) (hdis : γ.circuit.Disjoint D)
    {z w : ℤ × ℤ} (hz : z ∈ γ.circuit) (hw : w ∈ γ.circuit) :
    Relation.ReflTransGen (AvoidingColoringStep D) z w := by
  have hzw := head_chainReach_avoiding γ.circuit_ne hγ.chain hγ.even hD hdis hw
  have hzz := head_chainReach_avoiding γ.circuit_ne hγ.chain hγ.even hD hdis hz
  exact (avoidingReach_symm hzz).trans hzw

private lemma circuits_not_disjoint_of_same_enclosed {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ δ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent) (hδ : EssentialChildGeometry δ parent)
    (hdom : γ.enclosed = δ.enclosed) : ¬ γ.circuit.Disjoint δ.circuit := by
  intro hdis
  let c := γ.circuit.head γ.circuit_ne
  let d := δ.circuit.head δ.circuit_ne
  have hcγ : c ∈ γ.circuit := List.head_mem γ.circuit_ne
  have hdδ : d ∈ δ.circuit := List.head_mem δ.circuit_ne
  have hcD : c ∉ δ.circuit := List.disjoint_left.mp hdis hcγ
  have hdC : d ∉ γ.circuit := List.disjoint_left.mp hdis.symm hdδ
  have hcE : c ∈ δ.enclosed := by rw [← hdom]; exact γ.circuit_subset c hcγ
  have hdE : d ∈ γ.enclosed := by rw [hdom]; exact δ.circuit_subset d hdδ
  have hc : ¬ Relation.ReflTransGen (AvoidingColoringStep δ.circuit)
      c parent.certificate.exterior := (mem_child_enclosed_iff_not_reach_parent hδ hcD).mp hcE
  have hd : ¬ Relation.ReflTransGen (AvoidingColoringStep γ.circuit)
      d parent.certificate.exterior := (mem_child_enclosed_iff_not_reach_parent hγ hdC).mp hdE
  apply not_mutually_blocked γ.circuit δ.circuit hdis hcγ
  · intro w hw
    have hwD : w ∉ δ.circuit := List.disjoint_left.mp hdis hw
    have hwE : w ∈ δ.enclosed := by rw [← hdom]; exact γ.circuit_subset w hw
    exact (mem_child_enclosed_iff_not_reach_parent hδ hwD).mp hwE
  · intro w hw
    have hwC : w ∉ γ.circuit := List.disjoint_left.mp hdis.symm hw
    have hwE : w ∈ γ.enclosed := by rw [hdom]; exact δ.circuit_subset w hw
    exact (mem_child_enclosed_iff_not_reach_parent hγ hwC).mp hwE


private lemma outside_child_reach_parent {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent) {z : ℤ × ℤ} (hz : z ∉ γ.enclosed) :
    Relation.ReflTransGen (AvoidingColoringStep γ.circuit)
      z parent.certificate.exterior :=
  (exterior_reach γ hz).trans
    (avoidingReach_symm (exterior_reach γ (parent_exterior_not_mem_child hγ)))

private lemma exists_circuit_suffix {C D : List (ℤ × ℤ)} {z e : ℤ × ℤ}
    (hnC : ¬ Relation.ReflTransGen (AvoidingColoringStep C) z e)
    (p : Relation.ReflTransGen (AvoidingColoringStep D) z e) :
    ∃ c ∈ C, Relation.ReflTransGen (AvoidingColoringStep D) c e := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl =>
      by_cases hz : e ∈ C
      · exact ⟨e, hz, .refl⟩
      · exact (hnC .refl).elim
  | @head x y hxy hye ih =>
      by_cases hx : x ∈ C
      · exact ⟨x, hx, .head hxy hye⟩
      · by_cases hy : y ∈ C
        · exact ⟨y, hy, hye⟩
        · apply ih
          intro hne
          apply hnC
          exact .head ⟨hxy.1, hx, hy⟩ hne

private lemma exists_circuit_path_avoiding {C D : List (ℤ × ℤ)} {z e : ℤ × ℤ}
    (hdis : C.Disjoint D)
    (hnC : ¬ Relation.ReflTransGen (AvoidingColoringStep C) z e)
    (hDexit : ∀ d ∈ D, Relation.ReflTransGen (AvoidingColoringStep C) d e)
    (p : Relation.ReflTransGen ColoringAdjacent z e) :
    ∃ c ∈ C, Relation.ReflTransGen (AvoidingColoringStep D) z c := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl =>
      by_cases hz : e ∈ C
      · exact ⟨e, hz, .refl⟩
      · exact (hnC .refl).elim
  | @head x y hxy hye ih =>
      by_cases hx : x ∈ C
      · exact ⟨x, hx, .refl⟩
      · have hxD : x ∉ D := by
          intro hxD
          exact hnC (hDexit x hxD)
        have hyD : y ∉ D := by
          intro hyD
          have hyC : y ∉ C := List.disjoint_left.mp hdis.symm hyD
          exact hnC (.head ⟨hxy, hx, hyC⟩ (hDexit y hyD))
        by_cases hy : y ∈ C
        · exact ⟨y, hy, .single ⟨hxy, hxD, hyD⟩⟩
        · have hnY : ¬ Relation.ReflTransGen (AvoidingColoringStep C) y e := by
            intro hne
            exact hnC (.head ⟨hxy, hx, hy⟩ hne)
          obtain ⟨c, hc, q⟩ := ih hnY
          exact ⟨c, hc, .head ⟨hxy, hxD, hyD⟩ q⟩

private lemma circuit_outside_of_not_inside {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ δ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent) (hδ : EssentialChildGeometry δ parent)
    (hγs : SimpleDiagonalLoop γ) (hδs : SimpleDiagonalLoop δ)
    (hdis : γ.circuit.Disjoint δ.circuit)
    (hnot : ¬ ∀ z ∈ γ.circuit, z ∈ δ.enclosed) :
    ∀ z ∈ γ.circuit, z ∉ δ.enclosed := by
  intro z hz hze
  apply hnot
  intro w hw
  by_contra hwe
  have hwD : w ∉ δ.circuit := List.disjoint_left.mp hdis hw
  have hzD : z ∉ δ.circuit := List.disjoint_left.mp hdis hz
  have hnr := (mem_child_enclosed_iff_not_reach_parent hδ hzD).mp hze
  have hp := (simpleLoop_reach_avoiding hγs hδs.even hdis hz hw).trans
    (outside_child_reach_parent hδ hwe)
  exact hnr hp

private lemma enclosed_subset_of_circuit_inside {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ δ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent) (hδ : EssentialChildGeometry δ parent)
    (hdis : γ.circuit.Disjoint δ.circuit)
    (hin : ∀ z ∈ γ.circuit, z ∈ δ.enclosed) :
    γ.enclosed ⊆ δ.enclosed := by
  intro z hz
  by_contra hze
  by_cases hzc : z ∈ γ.circuit
  · exact hze (hin z hzc)
  · have hnC := (mem_child_enclosed_iff_not_reach_parent hγ hzc).mp hz
    have hp := outside_child_reach_parent hδ hze
    obtain ⟨c, hc, hcp⟩ := exists_circuit_suffix hnC hp
    have hcD : c ∉ δ.circuit := List.disjoint_left.mp hdis hc
    have hnD := (mem_child_enclosed_iff_not_reach_parent hδ hcD).mp (hin c hc)
    exact hnD hcp

private lemma not_common_of_circuits_outside {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ δ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent) (hδ : EssentialChildGeometry δ parent)
    (hdis : γ.circuit.Disjoint δ.circuit)
    (hγout : ∀ z ∈ γ.circuit, z ∉ δ.enclosed)
    (hδout : ∀ z ∈ δ.circuit, z ∉ γ.enclosed) : False := by
  have hnγ : ¬ Relation.ReflTransGen (AvoidingColoringStep γ.circuit)
      v parent.certificate.exterior := by
    by_cases hvc : v ∈ γ.circuit
    · exact (hγout v hvc δ.target_mem).elim
    · exact (mem_child_enclosed_iff_not_reach_parent hγ hvc).mp γ.target_mem
  have hnδ : ¬ Relation.ReflTransGen (AvoidingColoringStep δ.circuit)
      v parent.certificate.exterior := by
    by_cases hvc : v ∈ δ.circuit
    · exact (hδout v hvc γ.target_mem).elim
    · exact (mem_child_enclosed_iff_not_reach_parent hδ hvc).mp δ.target_mem
  obtain ⟨n, p⟩ := anySteps v parent.certificate.exterior
  obtain ⟨c, hc, hp⟩ := exists_circuit_path_avoiding hdis hnγ
    (fun d hd => outside_child_reach_parent hγ (hδout d hd))
    (steps_toRefl p)
  have hcp := outside_child_reach_parent hδ (hγout c hc)
  exact hnδ (hp.trans hcp)

/-- Disjoint eligible source circuits have nested enclosed domains.  The
proof uses only their diagonal connectivity and the certified cardinal
separation, not an unstated Jordan-curve premise. -/
theorem enclosed_subset_or_enclosed_subset_of_disjoint_simpleDiagonalChildren
    {h : ℤ × ℤ → ℤ} {parent : EssentialLoopDatum h v} {γ δ : LoopGeometry v}
    (hγ : SimpleDiagonalChildGeometry γ parent)
    (hδ : SimpleDiagonalChildGeometry δ parent)
    (hdis : γ.circuit.Disjoint δ.circuit) :
    γ.enclosed ⊆ δ.enclosed ∨ δ.enclosed ⊆ γ.enclosed := by
  by_cases hin : ∀ z ∈ γ.circuit, z ∈ δ.enclosed
  · exact Or.inl (enclosed_subset_of_circuit_inside hγ.1 hδ.1 hdis hin)
  · have hγout := circuit_outside_of_not_inside hγ.1 hδ.1 hγ.2 hδ.2 hdis hin
    by_cases hdi : ∀ z ∈ δ.circuit, z ∈ γ.enclosed
    · exact Or.inr (enclosed_subset_of_circuit_inside hδ.1 hγ.1 hdis.symm hdi)
    · have hδout := circuit_outside_of_not_inside hδ.1 hγ.1 hδ.2 hγ.2 hdis.symm hdi
      exact (not_common_of_circuits_outside hγ.1 hδ.1 hdis hγout hδout).elim

/-- The actual simple diagonal-loop essential children have source-strength
same-domain height uniqueness. -/
theorem simpleDiagonalChildHeightUnique {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) : SimpleDiagonalChildHeightUnique parent := by
  intro γ δ hγ hδ hdom
  by_cases hdis : γ.circuit.Disjoint δ.circuit
  · exact (circuits_not_disjoint_of_same_enclosed hγ.1 hδ.1 hdom hdis).elim
  · rw [List.disjoint_left] at hdis
    push_neg at hdis
    obtain ⟨z, hzγ, hzδ⟩ := hdis
    calc
      circuitHeight γ h = h z := (hγ.1.2.2 z hzγ).symm
      _ = circuitHeight δ h := hδ.1.2.2 z hzδ


private def childFill {h : ℤ × ℤ → ℤ} (parent : EssentialLoopDatum h v)
    (C : List (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  parent.certificate.enclosed.filter fun z =>
    z ∈ C ∨ ¬ Relation.ReflTransGen (AvoidingColoringStep C)
      z parent.certificate.exterior

private lemma avoidingReach_outside_parent_mono {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {C : List (ℤ × ℤ)}
    (hC : ∀ z ∈ C, z ∈ parent.certificate.enclosed)
    {z w : ℤ × ℤ} (hz : z ∉ parent.certificate.enclosed)
    (p : Relation.ReflTransGen (AvoidingColoringStep parent.certificate.circuit) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) z w := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head x y hxy hyw ih =>
      have hy : y ∉ parent.certificate.enclosed := by
        intro hy
        have hmem := mem_circuit_of_adjacent_not_mem hy hz (coloringStep_symm hxy.1)
        exact hxy.2.2 hmem
      apply Relation.ReflTransGen.head
        ⟨hxy.1, fun hxC => hz (hC x hxC), fun hyC => hy (hC y hyC)⟩
      exact ih hy

private lemma mem_childFill_iff {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {C : List (ℤ × ℤ)}
    (hC : ∀ z ∈ C, z ∈ parent.certificate.enclosed) (z : ℤ × ℤ) :
    z ∈ childFill parent C ↔
      z ∈ C ∨ ¬ Relation.ReflTransGen (AvoidingColoringStep C)
        z parent.certificate.exterior := by
  constructor
  · intro hz
    exact (Finset.mem_filter.mp hz).2
  · intro hz
    have hzP : z ∈ parent.certificate.enclosed := by
      rcases hz with hzC | hn
      · exact hC z hzC
      · by_contra hzP
        have hp := exterior_reach parent.certificate hzP
        exact hn (avoidingReach_outside_parent_mono hC hzP hp)
    exact Finset.mem_filter.mpr ⟨hzP, hz⟩

/-- Canonical fill of any prescribed circuit contained in an existing finite
parent.  This is not an assertion that the prescribed circuit is simple. -/
private def childFillGeometry {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (C : List (ℤ × ℤ))
    (hC : ∀ z ∈ C, z ∈ parent.certificate.enclosed)
    (hne : C ≠ [])
    (htarget : v ∈ C ∨ ¬ Relation.ReflTransGen (AvoidingColoringStep C)
      v parent.certificate.exterior) : LoopGeometry v where
  circuit := C
  enclosed := childFill parent C
  exterior := parent.certificate.exterior
  target_mem := (mem_childFill_iff hC v).mpr htarget
  circuit_subset := by
    intro z hz
    exact (mem_childFill_iff hC z).mpr (Or.inl hz)
  exterior_not_mem := by
    intro hz
    exact parent.certificate.exterior_not_mem (Finset.mem_filter.mp hz).1
  exterior_not_circuit := by
    intro hz
    exact parent.certificate.exterior_not_mem (hC _ hz)
  separates := fun z => mem_childFill_iff hC z
  level := by intro z hz; simp
  circuit_ne := hne

private lemma childFill_enclosed_subset {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (C : List (ℤ × ℤ))
    (hC : ∀ z ∈ C, z ∈ parent.certificate.enclosed) :
    childFill parent C ⊆ parent.certificate.enclosed := by
  intro z hz
  exact (Finset.mem_filter.mp hz).1

private lemma mem_childFill_union_left {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ δ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent)
    (hC : ∀ z ∈ γ.circuit ++ δ.circuit, z ∈ parent.certificate.enclosed)
    {z : ℤ × ℤ} (hz : z ∈ γ.enclosed) :
    z ∈ childFill parent (γ.circuit ++ δ.circuit) := by
  apply (mem_childFill_iff hC z).mpr
  by_cases hzc : z ∈ γ.circuit ++ δ.circuit
  · exact Or.inl hzc
  · right
    intro hp
    have hzγ : z ∉ γ.circuit := by
      intro hzγ
      exact hzc (List.mem_append_left _ hzγ)
    have hmono := avoidingReach_mono
      (C := γ.circuit ++ δ.circuit) (D := γ.circuit)
      (fun w hw => List.mem_append_left _ hw) hp
    exact ((mem_child_enclosed_iff_not_reach_parent hγ hzγ).mp hz) hmono

private lemma mem_childFill_union_right {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ δ : LoopGeometry v}
    (hδ : EssentialChildGeometry δ parent)
    (hC : ∀ z ∈ γ.circuit ++ δ.circuit, z ∈ parent.certificate.enclosed)
    {z : ℤ × ℤ} (hz : z ∈ δ.enclosed) :
    z ∈ childFill parent (γ.circuit ++ δ.circuit) := by
  apply (mem_childFill_iff hC z).mpr
  by_cases hzc : z ∈ γ.circuit ++ δ.circuit
  · exact Or.inl hzc
  · right
    intro hp
    have hzδ : z ∉ δ.circuit := by
      intro hzδ
      exact hzc (List.mem_append_right _ hzδ)
    have hmono := avoidingReach_mono
      (C := γ.circuit ++ δ.circuit) (D := δ.circuit)
      (fun w hw => List.mem_append_right _ hw) hp
    exact ((mem_child_enclosed_iff_not_reach_parent hδ hzδ).mp hz) hmono

private lemma sameHeight_union_envelope {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ δ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent) (hδ : EssentialChildGeometry δ parent)
    (hlevel : circuitHeight γ h = circuitHeight δ h) :
    ∃ ε : LoopGeometry v, EssentialChildGeometry ε parent ∧
      γ.enclosed ∪ δ.enclosed ⊆ ε.enclosed := by
  let C := γ.circuit ++ δ.circuit
  have hC : ∀ z ∈ C, z ∈ parent.certificate.enclosed := by
    intro z hz
    change z ∈ γ.circuit ++ δ.circuit at hz
    rcases List.mem_append.mp hz with hzγ | hzδ
    · exact hγ.1 (γ.circuit_subset z hzγ)
    · exact hδ.1 (δ.circuit_subset z hzδ)
  have hne : C ≠ [] := by
    simp [C, γ.circuit_ne]
  have htarget : v ∈ C ∨ ¬ Relation.ReflTransGen (AvoidingColoringStep C)
      v parent.certificate.exterior := by
    have hv : v ∈ childFill parent C := mem_childFill_union_left hγ hC γ.target_mem
    exact (mem_childFill_iff hC v).mp hv
  let ε : LoopGeometry v := childFillGeometry parent C hC hne htarget
  have hεhead : circuitHeight ε h = circuitHeight γ h := by
    simp [ε, childFillGeometry, circuitHeight, C, γ.circuit_ne]
  have hε : EssentialChildGeometry ε parent := by
    refine ⟨?_, ?_, ?_⟩
    · exact childFill_enclosed_subset parent C hC
    · rw [hεhead]
      exact hγ.2.1
    · intro z hz
      change z ∈ γ.circuit ++ δ.circuit at hz
      rw [hεhead]
      rcases List.mem_append.mp hz with hzγ | hzδ
      · exact hγ.2.2 z hzγ
      · exact (hδ.2.2 z hzδ).trans hlevel.symm
  refine ⟨ε, hε, ?_⟩
  intro z hz
  rcases Finset.mem_union.mp hz with hzγ | hzδ
  · exact mem_childFill_union_left hγ hC hzγ
  · exact mem_childFill_union_right hδ hC hzδ

/-- The pairwise eligible-envelope theorem for Ray--Spinka's actual simple
`×` loops. -/
theorem simpleDiagonalChildEnvelope {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) : SimpleDiagonalChildEnvelope parent := by
  intro γ δ hγ hδ
  by_cases hdis : γ.circuit.Disjoint δ.circuit
  · rcases enclosed_subset_or_enclosed_subset_of_disjoint_simpleDiagonalChildren
      hγ hδ hdis with hsub | hsub
    · refine ⟨δ, hδ.1, ?_⟩
      intro z hz
      rcases Finset.mem_union.mp hz with hzγ | hzδ
      · exact hsub hzγ
      · exact hzδ
    · refine ⟨γ, hγ.1, ?_⟩
      intro z hz
      rcases Finset.mem_union.mp hz with hzγ | hzδ
      · exact hzγ
      · exact hsub hzδ
  · rw [List.disjoint_left] at hdis
    push Not at hdis
    obtain ⟨z, hzγ, hzδ⟩ := hdis
    have hlevel : circuitHeight γ h = circuitHeight δ h := by
      calc
        circuitHeight γ h = h z := (hγ.1.2.2 z hzγ).symm
        _ = circuitHeight δ h := hδ.1.2.2 z hzδ
    exact sameHeight_union_envelope hγ.1 hδ.1 hlevel


/-- Historical raw-list catalogue restriction.  This does **not** restrict the
catalogue to source loops: every eligible raw representative must be simple.
`SourceLoopCatalogueObstruction` proves that head duplication preserves
eligibility but not simplicity, so this predicate holds precisely when the raw
selector stops.  In particular, pairing it with an eligible or selected child
is vacuous.  A source-simple subtype/restricted selector is still needed. -/
def SimpleDiagonalChildrenOnly {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) : Prop :=
  ∀ γ : LoopGeometry v, EssentialChildGeometry γ parent → SimpleDiagonalLoop γ

/-- Exact adapter to the integrated unqualified envelope interface. -/
theorem essentialChildEnvelope_of_simpleDiagonalChildrenOnly {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} (hS : SimpleDiagonalChildrenOnly parent) :
    GenuineExplorationLawM2.EssentialChildEnvelope parent := by
  intro γ δ hγ hδ
  exact simpleDiagonalChildEnvelope parent γ δ ⟨hγ, hS γ hγ⟩ ⟨hδ, hS δ hδ⟩

/-- Exact adapter to the integrated unqualified height-uniqueness interface. -/
theorem essentialChildHeightUnique_of_simpleDiagonalChildrenOnly {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} (hS : SimpleDiagonalChildrenOnly parent) :
    GenuineExplorationLawM2.EssentialChildHeightUnique parent := by
  intro γ δ hγ hδ hdom
  exact simpleDiagonalChildHeightUnique parent γ δ ⟨hγ, hS γ hγ⟩ ⟨hδ, hS δ hδ⟩ hdom

/-- Source-only children discharge both geometric hypotheses of the integrated
uniform interior experiment at every sample. -/
theorem interiorTraceGeometry_of_simpleDiagonalChildrenOnly
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (H : ℤ) (hH : H % 2 = 0)
    (hS : ∀ (h : GenuineExplorationLawM2.InteriorExtension γ a H)
      (δ : LoopGeometry v),
      EssentialChildGeometry δ (GenuineExplorationLawM2.interiorRoot γ a H hH h) →
        SimpleDiagonalLoop δ) :
    GenuineExplorationLawM2.InteriorTraceGeometry γ a H hH := by
  intro h
  exact ⟨essentialChildEnvelope_of_simpleDiagonalChildrenOnly (hS h),
    essentialChildHeightUnique_of_simpleDiagonalChildrenOnly (hS h)⟩

end
end SquareIce.RaySpinka.SimpleDiagonalGeometry
