import SquareIce.Probability.RaySpinkaSimpleDiagonalGeometry

/-!
# Strict nesting of source simple diagonal loops

The strict-nesting lemma below is purely geometric. It applies to arbitrary
certified level loops, not just to the zero-height representatives used by the
catalogue. If two disjoint source simple even diagonal circuits are nested,
the outer circuit stays out of the inner circuit's enclosed domain. The proof
uses diagonal connectivity and a shortest cardinal path between two mutually
blocked circuits; it does not use a Jordan-curve axiom.
-/

open scoped BigOperators

namespace SquareIce.RaySpinka.StrictNesting

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.GenuineExplorationLawM2
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Forget only the ambient height and level proof of a certified circuit. -/
def shape {h : ℤ × ℤ → ℤ} {q : ℤ} (γ : CertifiedLevelLoop h v q) :
    LoopGeometry v where
  circuit := γ.circuit
  enclosed := γ.enclosed
  exterior := γ.exterior
  target_mem := γ.target_mem
  circuit_subset := γ.circuit_subset
  exterior_not_mem := γ.exterior_not_mem
  exterior_not_circuit := γ.exterior_not_circuit
  separates := γ.separates
  level := by intro z hz; simp
  circuit_ne := γ.circuit_ne

@[simp] lemma shape_circuit {h : ℤ × ℤ → ℤ} {q : ℤ}
    (γ : CertifiedLevelLoop h v q) : (shape γ).circuit = γ.circuit := rfl
@[simp] lemma shape_enclosed {h : ℤ × ℤ → ℤ} {q : ℤ}
    (γ : CertifiedLevelLoop h v q) : (shape γ).enclosed = γ.enclosed := rfl
@[simp] lemma shape_exterior {h : ℤ × ℤ → ℤ} {q : ℤ}
    (γ : CertifiedLevelLoop h v q) : (shape γ).exterior = γ.exterior := rfl

private lemma coloringAdjacent_symm' {z w : ℤ × ℤ}
    (h : ColoringAdjacent z w) : ColoringAdjacent w z := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inr (Or.inr (Or.inl h.symm))

private lemma avoidingStep_symm' {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (h : AvoidingColoringStep C z w) : AvoidingColoringStep C w z :=
  ⟨coloringAdjacent_symm' h.1, h.2.2, h.2.1⟩

private lemma avoidingReach_symm' {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep C) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) w z := by
  induction h with
  | refl => exact .refl
  | tail hzw hxy ih =>
      exact Relation.ReflTransGen.head (avoidingStep_symm' hxy) ih

private lemma exterior_reach' {h : ℤ × ℤ → ℤ} {q : ℤ}
    (γ : CertifiedLevelLoop h v q) {z : ℤ × ℤ} (hz : z ∉ γ.enclosed) :
    Relation.ReflTransGen (AvoidingColoringStep γ.circuit) z γ.exterior := by
  by_contra hn
  exact hz ((γ.separates z).mpr (Or.inr hn))

private lemma exterior_not_mem_of_nested {hγ hδ : ℤ × ℤ → ℤ} {qγ qδ : ℤ}
    (γ : CertifiedLevelLoop hγ v qγ) (δ : CertifiedLevelLoop hδ v qδ)
    (hsub : δ.enclosed ⊆ γ.enclosed) : γ.exterior ∉ δ.enclosed := by
  intro he
  exact γ.exterior_not_mem (hsub he)

private lemma nested_exterior_reach {hγ hδ : ℤ × ℤ → ℤ} {qγ qδ : ℤ}
    (γ : CertifiedLevelLoop hγ v qγ) (δ : CertifiedLevelLoop hδ v qδ)
    (hsub : δ.enclosed ⊆ γ.enclosed) (z : ℤ × ℤ) (hz : z ∉ δ.enclosed) :
    Relation.ReflTransGen (AvoidingColoringStep δ.circuit) z γ.exterior :=
  (exterior_reach' δ hz).trans
    (avoidingReach_symm' (exterior_reach' δ (exterior_not_mem_of_nested γ δ hsub)))

private lemma mem_enclosed_no_nested_exterior_reach
    {hγ hδ : ℤ × ℤ → ℤ} {qγ qδ : ℤ}
    (γ : CertifiedLevelLoop hγ v qγ) (δ : CertifiedLevelLoop hδ v qδ)
    (hsub : δ.enclosed ⊆ γ.enclosed) {z : ℤ × ℤ}
    (hz : z ∈ δ.enclosed) (hzc : z ∉ δ.circuit) :
    ¬ Relation.ReflTransGen (AvoidingColoringStep δ.circuit) z γ.exterior := by
  intro p
  have hn : ¬ Relation.ReflTransGen (AvoidingColoringStep δ.circuit)
      z δ.exterior := ((δ.separates z).mp hz).resolve_left hzc
  apply hn
  exact p.trans (exterior_reach' δ (exterior_not_mem_of_nested γ δ hsub))

/-- Explicit bounded cardinal paths, used to choose a shortest blocking path. -/
private inductive CardinalSteps (r : (ℤ × ℤ) → (ℤ × ℤ) → Prop) :
    ℕ → (ℤ × ℤ) → (ℤ × ℤ) → Prop where
  | refl (z) : CardinalSteps r 0 z z
  | head {n z w x} : r z w → CardinalSteps r n w x →
      CardinalSteps r (n + 1) z x

private lemma cardinalSteps_trans {r : (ℤ × ℤ) → (ℤ × ℤ) → Prop}
    {m n : ℕ} {z w x : ℤ × ℤ}
    (p : CardinalSteps r m z w) (q : CardinalSteps r n w x) :
    CardinalSteps r (m + n) z x := by
  induction p with
  | refl => simpa using q
  | @head k a b c hab p ih =>
      rw [show (k + 1) + n = (k + n) + 1 by omega]
      exact CardinalSteps.head hab (ih q)

private lemma cardinalSteps_toRefl {n : ℕ} {z w : ℤ × ℤ}
    (p : CardinalSteps ColoringAdjacent n z w) :
    Relation.ReflTransGen ColoringAdjacent z w := by
  induction p with
  | refl => exact .refl
  | head hxy _ ih => exact Relation.ReflTransGen.head hxy ih

private lemma eastSteps' (z : ℤ × ℤ) (n : ℕ) :
    CardinalSteps ColoringAdjacent n z (z.1 + (n : ℤ), z.2) := by
  induction n generalizing z with
  | zero => simpa using CardinalSteps.refl z
  | succ n ih =>
      have hstep : ColoringAdjacent z (z.1 + 1, z.2) :=
        Or.inl (by apply Prod.ext <;> simp [east])
      have q := ih (z.1 + 1, z.2)
      have hend : ((z.1 + 1 : ℤ) + (n : ℤ), z.2) =
          (z.1 + ((n + 1 : ℕ) : ℤ), z.2) := by
        apply Prod.ext
        · simp only [Nat.cast_add, Nat.cast_one]
          ring
        · rfl
      rw [← hend]
      exact .head hstep q

private lemma westSteps' (z : ℤ × ℤ) (n : ℕ) :
    CardinalSteps ColoringAdjacent n z (z.1 - (n : ℤ), z.2) := by
  induction n generalizing z with
  | zero => simpa using CardinalSteps.refl z
  | succ n ih =>
      have hstep : ColoringAdjacent z (z.1 - 1, z.2) :=
        Or.inr (Or.inl (by apply Prod.ext <;> simp [east]))
      have q := ih (z.1 - 1, z.2)
      have hend : ((z.1 - 1 : ℤ) - (n : ℤ), z.2) =
          (z.1 - ((n + 1 : ℕ) : ℤ), z.2) := by
        apply Prod.ext
        · simp only [Nat.cast_add, Nat.cast_one]
          ring
        · rfl
      rw [← hend]
      exact .head hstep q

private lemma northSteps' (z : ℤ × ℤ) (n : ℕ) :
    CardinalSteps ColoringAdjacent n z (z.1, z.2 + (n : ℤ)) := by
  induction n generalizing z with
  | zero => simpa using CardinalSteps.refl z
  | succ n ih =>
      have hstep : ColoringAdjacent z (z.1, z.2 + 1) :=
        Or.inr (Or.inr (Or.inl (by apply Prod.ext <;> simp [north])))
      have q := ih (z.1, z.2 + 1)
      have hend : (z.1, (z.2 + 1 : ℤ) + (n : ℤ)) =
          (z.1, z.2 + ((n + 1 : ℕ) : ℤ)) := by
        apply Prod.ext
        · rfl
        · simp only [Nat.cast_add, Nat.cast_one]
          ring
      rw [← hend]
      exact .head hstep q

private lemma southSteps' (z : ℤ × ℤ) (n : ℕ) :
    CardinalSteps ColoringAdjacent n z (z.1, z.2 - (n : ℤ)) := by
  induction n generalizing z with
  | zero => simpa using CardinalSteps.refl z
  | succ n ih =>
      have hstep : ColoringAdjacent z (z.1, z.2 - 1) :=
        Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [north])))
      have q := ih (z.1, z.2 - 1)
      have hend : (z.1, (z.2 - 1 : ℤ) - (n : ℤ)) =
          (z.1, z.2 - ((n + 1 : ℕ) : ℤ)) := by
        apply Prod.ext
        · rfl
        · simp only [Nat.cast_add, Nat.cast_one]
          ring
      rw [← hend]
      exact .head hstep q

private lemma horizontalSteps' (z : ℤ × ℤ) (x : ℤ) :
    ∃ n, CardinalSteps ColoringAdjacent n z (x, z.2) := by
  by_cases hy : z.1 ≤ x
  · let n := (x - z.1).toNat
    refine ⟨n, ?_⟩
    have heq : z.1 + (n : ℤ) = x := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    simpa [heq] using eastSteps' z n
  · have hy' : x ≤ z.1 := by omega
    let n := (z.1 - x).toNat
    refine ⟨n, ?_⟩
    have heq : z.1 - (n : ℤ) = x := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    simpa [heq] using westSteps' z n

private lemma verticalSteps' (z : ℤ × ℤ) (y : ℤ) :
    ∃ n, CardinalSteps ColoringAdjacent n z (z.1, y) := by
  by_cases hy : z.2 ≤ y
  · let n := (y - z.2).toNat
    refine ⟨n, ?_⟩
    have heq : z.2 + (n : ℤ) = y := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    simpa [heq] using northSteps' z n
  · have hy' : y ≤ z.2 := by omega
    let n := (z.2 - y).toNat
    refine ⟨n, ?_⟩
    have heq : z.2 - (n : ℤ) = y := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    simpa [heq] using southSteps' z n

private lemma anyCardinalSteps (z w : ℤ × ℤ) :
    ∃ n, CardinalSteps ColoringAdjacent n z w := by
  obtain ⟨m, p⟩ := horizontalSteps' z w.1
  obtain ⟨n, q⟩ := verticalSteps' (w.1, z.2) w.2
  exact ⟨m + n, cardinalSteps_trans p q⟩

private lemma steps_split_avoiding' (D : List (ℤ × ℤ)) {n : ℕ}
    {z e : ℤ × ℤ} (hz : z ∉ D) (p : CardinalSteps ColoringAdjacent n z e) :
    CardinalSteps (AvoidingColoringStep D) n z e ∨
      ∃ m < n, ∃ d ∈ D, CardinalSteps ColoringAdjacent m d e := by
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

private lemma avoidingSteps_toRefl' {C : List (ℤ × ℤ)} {n : ℕ}
    {z w : ℤ × ℤ} (p : CardinalSteps (AvoidingColoringStep C) n z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) z w := by
  induction p with
  | refl => exact .refl
  | head hxy _ ih => exact Relation.ReflTransGen.head hxy ih

/-- Two disjoint circuits cannot each completely block the other from the same
 exterior vertex. The minimal counter-path is cardinal and explicit. -/
private lemma not_mutually_blocked (C D : List (ℤ × ℤ))
    (hdis : C.Disjoint D) {c e : ℤ × ℤ} (hcC : c ∈ C)
    (hC : ∀ w ∈ C, ¬ Relation.ReflTransGen (AvoidingColoringStep D) w e)
    (hD : ∀ w ∈ D, ¬ Relation.ReflTransGen (AvoidingColoringStep C) w e) :
    False := by
  let P : ℕ → Prop := fun n =>
    (∃ w ∈ C, CardinalSteps ColoringAdjacent n w e) ∨
      (∃ w ∈ D, CardinalSteps ColoringAdjacent n w e)
  have hP : ∃ n, P n := by
    obtain ⟨m, p⟩ := anyCardinalSteps c e
    exact ⟨m, Or.inl ⟨c, hcC, p⟩⟩
  have hn := Nat.find_spec hP
  change (∃ w ∈ C, CardinalSteps ColoringAdjacent (Nat.find hP) w e) ∨
    (∃ w ∈ D, CardinalSteps ColoringAdjacent (Nat.find hP) w e) at hn
  rcases hn with ⟨w, hwC, hp⟩ | ⟨w, hwD, hp⟩
  · have hwD : w ∉ D := List.disjoint_left.mp hdis hwC
    rcases steps_split_avoiding' D hwD hp with hfree | hhit
    · exact hC w hwC (avoidingSteps_toRefl' hfree)
    · obtain ⟨m, hm, u, hu, q⟩ := hhit
      have hle : Nat.find hP ≤ m := Nat.find_le (Or.inr ⟨u, hu, q⟩)
      omega
  · have hwC : w ∉ C := List.disjoint_left.mp hdis.symm hwD
    rcases steps_split_avoiding' C hwC hp with hfree | hhit
    · exact hD w hwD (avoidingSteps_toRefl' hfree)
    · obtain ⟨m, hm, u, hu, q⟩ := hhit
      have hle : Nat.find hP ≤ m := Nat.find_le (Or.inl ⟨u, hu, q⟩)
      omega

private lemma not_even_add_one_zero' {z : ℤ × ℤ} (hz : EvenVertex z) :
    ¬ EvenVertex (z + (1, 0)) := by
  rw [EvenVertex, Int.even_iff] at hz ⊢
  simp only [Prod.fst_add, Prod.snd_add]
  omega

private lemma not_even_sub_one_zero' {z : ℤ × ℤ} (hz : EvenVertex z) :
    ¬ EvenVertex (z - (1, 0)) := by
  rw [EvenVertex, Int.even_iff] at hz ⊢
  simp only [Prod.fst_sub, Prod.snd_sub]
  omega

private lemma diagonalStep_avoiding' {D : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (hzw : DiagonalAdjacent z w) (hz : EvenVertex z)
    (hD : D.Forall EvenVertex) (hzD : z ∉ D) (hwD : w ∉ D) :
    Relation.ReflTransGen (AvoidingColoringStep D) z w := by
  have hEvenD : ∀ d ∈ D, EvenVertex d := List.forall_iff_forall_mem.mp hD
  rcases hzw with h | h | h | h
  · subst w
    let m := z + (1, 0)
    have hm : ¬ EvenVertex m := not_even_add_one_zero' hz
    have hmD : m ∉ D := fun hmD => hm (hEvenD m hmD)
    exact Relation.ReflTransGen.head
      ⟨Or.inl (by apply Prod.ext <;> simp [east, m]), hzD, hmD⟩
      (Relation.ReflTransGen.single
        ⟨Or.inr (Or.inr (Or.inl (by apply Prod.ext <;> simp [north, m]))),
          hmD, hwD⟩)
  · subst w
    let m := z - (1, 0)
    have hm : ¬ EvenVertex m := not_even_sub_one_zero' hz
    have hmD : m ∉ D := fun hmD => hm (hEvenD m hmD)
    exact Relation.ReflTransGen.head
      ⟨Or.inr (Or.inl (by apply Prod.ext <;> simp [east, m])), hzD, hmD⟩
      (Relation.ReflTransGen.single
        ⟨Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [north, m]))),
          hmD, hwD⟩)
  · subst w
    let m := z + (1, 0)
    have hm : ¬ EvenVertex m := not_even_add_one_zero' hz
    have hmD : m ∉ D := fun hmD => hm (hEvenD m hmD)
    exact Relation.ReflTransGen.head
      ⟨Or.inl (by apply Prod.ext <;> simp [east, m]), hzD, hmD⟩
      (Relation.ReflTransGen.single
        ⟨Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [north, m]))),
          hmD, hwD⟩)
  · subst w
    let m := z - (1, 0)
    have hm : ¬ EvenVertex m := not_even_sub_one_zero' hz
    have hmD : m ∉ D := fun hmD => hm (hEvenD m hmD)
    exact Relation.ReflTransGen.head
      ⟨Or.inr (Or.inl (by apply Prod.ext <;> simp [east, m])), hzD, hmD⟩
      (Relation.ReflTransGen.single
        ⟨Or.inr (Or.inr (Or.inl (by apply Prod.ext <;> simp [north, m]))),
          hmD, hwD⟩)

private lemma head_chainReach_avoiding' {L D : List (ℤ × ℤ)} (hne : L ≠ [])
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
          have hEvenA : EvenVertex a :=
            List.forall_iff_forall_mem.mp hEven a (by simp)
          have haD : a ∉ D := List.disjoint_left.mp hdis (by simp)
          have hbD : b ∉ D := List.disjoint_left.mp hdis (by simp)
          have hstep := diagonalStep_avoiding' hchain.1 hEvenA hD haD hbD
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

private lemma simpleLoop_reach_avoiding' {h : ℤ × ℤ → ℤ} {q : ℤ}
    {γ : CertifiedLevelLoop h v q} (hγ : SimpleDiagonalLoop (shape γ))
    {D : List (ℤ × ℤ)} (hD : D.Forall EvenVertex)
    (hdis : γ.circuit.Disjoint D) {z w : ℤ × ℤ}
    (hz : z ∈ γ.circuit) (hw : w ∈ γ.circuit) :
    Relation.ReflTransGen (AvoidingColoringStep D) z w := by
  have hzw := head_chainReach_avoiding' γ.circuit_ne hγ.chain hγ.even hD hdis hw
  have hzz := head_chainReach_avoiding' γ.circuit_ne hγ.chain hγ.even hD hdis hz
  exact (avoidingReach_symm' hzz).trans hzw

/-- **Strict nesting of source simple diagonal loops.** If the inner fill is
contained in the outer fill and the two circuits are disjoint, no outer
circuit vertex belongs to the inner fill. No exact-height or eligibility
hypothesis is used: the statement is entirely planar/cardinal-path geometry. -/
theorem outer_circuit_not_mem_inner_enclosed
    {hγ hδ : ℤ × ℤ → ℤ} {qγ qδ : ℤ}
    (γ : CertifiedLevelLoop hγ v qγ) (δ : CertifiedLevelLoop hδ v qδ)
    (hγs : SimpleDiagonalLoop (shape γ)) (hδs : SimpleDiagonalLoop (shape δ))
    (hsub : δ.enclosed ⊆ γ.enclosed) (hdis : γ.circuit.Disjoint δ.circuit) :
    ∀ z ∈ γ.circuit, z ∉ δ.enclosed := by
  intro z hzc
  by_contra hzin
  have hzc' : z ∉ δ.circuit := List.disjoint_left.mp hdis hzc
  have hall : ∀ w ∈ γ.circuit, w ∈ δ.enclosed := by
    intro w hw
    by_contra hwout
    have pzw := simpleLoop_reach_avoiding' hγs hδs.even hdis hzc hw
    have pwo := nested_exterior_reach γ δ hsub w hwout
    exact mem_enclosed_no_nested_exterior_reach γ δ hsub hzin hzc' (pzw.trans pwo)
  exact not_mutually_blocked γ.circuit δ.circuit hdis hzc
    (fun w hw => mem_enclosed_no_nested_exterior_reach γ δ hsub (hall w hw)
      (List.disjoint_left.mp hdis hw))
    (fun w hw => ((γ.separates w).mp (hsub (δ.circuit_subset w hw))).resolve_left
      (List.disjoint_left.mp hdis.symm hw))



/-- Eligible parent and child circuits cannot share a vertex: their exact
levels differ by two. -/
theorem essentialChild_circuits_disjoint {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (δ : LoopGeometry v)
    (hδ : EssentialChildGeometry δ parent) :
    parent.certificate.circuit.Disjoint δ.circuit := by
  rw [List.disjoint_left]
  intro z hzP hzD
  have hp := parent.exact_level z hzP
  have hc := hδ.2.2 z hzD
  have heq : circuitHeight δ h = parent.height := hc.symm.trans hp
  have htwo := hδ.2.1
  rw [heq] at htwo
  simp at htwo

/-- Strict nesting specialized to an actual eligible essential child. -/
theorem essentialChild_parent_circuit_not_mem_enclosed {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (δ : LoopGeometry v)
    (hδ : EssentialChildGeometry δ parent)
    (hPs : SimpleDiagonalLoop (shape parent.certificate))
    (hδs : SimpleDiagonalLoop δ) :
    ∀ z ∈ parent.certificate.circuit, z ∉ δ.enclosed := by
  have hδs' : SimpleDiagonalLoop (shape δ) :=
    { even := hδs.even, chain := hδs.chain, closed := hδs.closed,
      simple := hδs.simple, nontrivial := hδs.nontrivial }
  exact outer_circuit_not_mem_inner_enclosed parent.certificate δ hPs hδs'
    hδ.1 (essentialChild_circuits_disjoint parent δ hδ)

end
end SquareIce.RaySpinka.StrictNesting
