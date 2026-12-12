import SquareIce.RaySpinka.Exploration.RawStoppedGeometry

set_option warningAsError true

/-!
# Same-domain height uniqueness for the complete raw child catalogue

The existing source-simple proof of height uniqueness uses simplicity only in
its packaging.  Its actual same-domain argument uses eligible-child separation
and cardinal paths.  This module exposes that argument for arbitrary raw
`LoopGeometry` representatives, including disconnected or non-simple lists.

No envelope or source-simple-cover assertion is made.
-/

open scoped BigOperators

namespace SquareIce.RaySpinka.RawChildUniqueness

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationLawM2
open LoopGeometry

noncomputable section

local instance rawChildUniquenessPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {v : ℤ × ℤ}

private lemma raw_avoidingReach_symm {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep C) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) w z := by
  induction h with
  | refl => exact .refl
  | tail hzw hxy ih =>
      exact Relation.ReflTransGen.head
        ⟨coloringAdjacent_symm hxy.1, hxy.2.2, hxy.2.1⟩ ih

private lemma raw_exterior_reach {h : ℤ × ℤ → ℤ} {q : ℤ}
    (γ : CertifiedLevelLoop h v q) {z : ℤ × ℤ} (hz : z ∉ γ.enclosed) :
    Relation.ReflTransGen (AvoidingColoringStep γ.circuit) z γ.exterior := by
  by_contra hn
  exact hz ((γ.separates z).mpr (Or.inr hn))

private lemma raw_exterior_reach_of_mem_not_circuit {h : ℤ × ℤ → ℤ} {q : ℤ}
    (γ : CertifiedLevelLoop h v q) {z : ℤ × ℤ}
    (hz : z ∈ γ.enclosed) (hzc : z ∉ γ.circuit) :
    ¬ Relation.ReflTransGen (AvoidingColoringStep γ.circuit) z γ.exterior :=
  ((γ.separates z).mp hz).resolve_left hzc

private inductive RawSteps (r : (ℤ × ℤ) → (ℤ × ℤ) → Prop) :
    ℕ → (ℤ × ℤ) → (ℤ × ℤ) → Prop where
  | refl (z) : RawSteps r 0 z z
  | head {n z w x} : r z w → RawSteps r n w x → RawSteps r (n + 1) z x

private lemma rawSteps_trans {r : (ℤ × ℤ) → (ℤ × ℤ) → Prop}
    {m n : ℕ} {z w x : ℤ × ℤ}
    (p : RawSteps r m z w) (q : RawSteps r n w x) : RawSteps r (m + n) z x := by
  induction p with
  | refl => simpa using q
  | @head k a b c hab p ih =>
      rw [show (k + 1) + n = (k + n) + 1 by omega]
      exact RawSteps.head hab (ih q)

private lemma rawAvoidingSteps_toRefl {C : List (ℤ × ℤ)} {n : ℕ} {z w : ℤ × ℤ}
    (p : RawSteps (AvoidingColoringStep C) n z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) z w := by
  induction p with
  | refl => exact .refl
  | head hxy _ ih => exact Relation.ReflTransGen.head hxy ih

private lemma rawEastSteps (z : ℤ × ℤ) (n : ℕ) :
    RawSteps ColoringAdjacent n z (z.1 + (n : ℤ), z.2) := by
  induction n generalizing z with
  | zero => simpa using RawSteps.refl z
  | succ n ih =>
      have hstep : ColoringAdjacent z (z.1 + 1, z.2) :=
        Or.inl (by apply Prod.ext <;> simp [east])
      have q := ih (z.1 + 1, z.2)
      have hend : ((z.1 + 1 : ℤ) + (n : ℤ), z.2) =
          (z.1 + ((n + 1 : ℕ) : ℤ), z.2) := by
        apply Prod.ext <;> simp [Nat.cast_add, Nat.cast_one]; ring
      rw [← hend]
      exact .head hstep q

private lemma rawWestSteps (z : ℤ × ℤ) (n : ℕ) :
    RawSteps ColoringAdjacent n z (z.1 - (n : ℤ), z.2) := by
  induction n generalizing z with
  | zero => simpa using RawSteps.refl z
  | succ n ih =>
      have hstep : ColoringAdjacent z (z.1 - 1, z.2) :=
        Or.inr (Or.inl (by apply Prod.ext <;> simp [east]))
      have q := ih (z.1 - 1, z.2)
      have hend : ((z.1 - 1 : ℤ) - (n : ℤ), z.2) =
          (z.1 - ((n + 1 : ℕ) : ℤ), z.2) := by
        apply Prod.ext <;> simp [Nat.cast_add, Nat.cast_one]; ring
      rw [← hend]
      exact .head hstep q

private lemma rawNorthSteps (z : ℤ × ℤ) (n : ℕ) :
    RawSteps ColoringAdjacent n z (z.1, z.2 + (n : ℤ)) := by
  induction n generalizing z with
  | zero => simpa using RawSteps.refl z
  | succ n ih =>
      have hstep : ColoringAdjacent z (z.1, z.2 + 1) :=
        Or.inr (Or.inr (Or.inl (by apply Prod.ext <;> simp [north])))
      have q := ih (z.1, z.2 + 1)
      have hend : (z.1, (z.2 + 1 : ℤ) + (n : ℤ)) =
          (z.1, z.2 + ((n + 1 : ℕ) : ℤ)) := by
        apply Prod.ext <;> simp [Nat.cast_add, Nat.cast_one]; ring
      rw [← hend]
      exact .head hstep q

private lemma rawSouthSteps (z : ℤ × ℤ) (n : ℕ) :
    RawSteps ColoringAdjacent n z (z.1, z.2 - (n : ℤ)) := by
  induction n generalizing z with
  | zero => simpa using RawSteps.refl z
  | succ n ih =>
      have hstep : ColoringAdjacent z (z.1, z.2 - 1) :=
        Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [north])))
      have q := ih (z.1, z.2 - 1)
      have hend : (z.1, (z.2 - 1 : ℤ) - (n : ℤ)) =
          (z.1, z.2 - ((n + 1 : ℕ) : ℤ)) := by
        apply Prod.ext <;> simp [Nat.cast_add, Nat.cast_one]; ring
      rw [← hend]
      exact .head hstep q

private lemma rawHorizontalSteps (z : ℤ × ℤ) (x : ℤ) :
    ∃ n, RawSteps ColoringAdjacent n z (x, z.2) := by
  by_cases hx : z.1 ≤ x
  · let n := (x - z.1).toNat
    refine ⟨n, ?_⟩
    have heq : z.1 + (n : ℤ) = x := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    simpa [heq] using rawEastSteps z n
  · have hxz : x ≤ z.1 := by omega
    let n := (z.1 - x).toNat
    refine ⟨n, ?_⟩
    have heq : z.1 - (n : ℤ) = x := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    simpa [heq] using rawWestSteps z n

private lemma rawVerticalSteps (z : ℤ × ℤ) (y : ℤ) :
    ∃ n, RawSteps ColoringAdjacent n z (z.1, y) := by
  by_cases hy : z.2 ≤ y
  · let n := (y - z.2).toNat
    refine ⟨n, ?_⟩
    have heq : z.2 + (n : ℤ) = y := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    simpa [heq] using rawNorthSteps z n
  · have hyz : y ≤ z.2 := by omega
    let n := (z.2 - y).toNat
    refine ⟨n, ?_⟩
    have heq : z.2 - (n : ℤ) = y := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    simpa [heq] using rawSouthSteps z n

private lemma rawAnySteps (z w : ℤ × ℤ) :
    ∃ n, RawSteps ColoringAdjacent n z w := by
  obtain ⟨m, p⟩ := rawHorizontalSteps z w.1
  obtain ⟨n, q⟩ := rawVerticalSteps (w.1, z.2) w.2
  exact ⟨m + n, rawSteps_trans p q⟩

private lemma raw_parent_exterior_not_mem_child {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent) :
    parent.certificate.exterior ∉ γ.enclosed := by
  intro hz
  exact parent.certificate.exterior_not_mem (hγ.1 hz)

private lemma raw_mem_child_enclosed_iff_not_reach_parent {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent) {z : ℤ × ℤ} (hzc : z ∉ γ.circuit) :
    z ∈ γ.enclosed ↔
      ¬ Relation.ReflTransGen (AvoidingColoringStep γ.circuit)
        z parent.certificate.exterior := by
  have hpe := raw_parent_exterior_not_mem_child hγ
  constructor
  · intro hz hp
    have hn := raw_exterior_reach_of_mem_not_circuit γ hz hzc
    exact hn (hp.trans (raw_exterior_reach γ hpe))
  · intro hn
    by_contra hz
    exact hn ((raw_exterior_reach γ hz).trans
      (raw_avoidingReach_symm (raw_exterior_reach γ hpe)))

private lemma rawSteps_split_avoiding (D : List (ℤ × ℤ)) {n : ℕ} {z e : ℤ × ℤ}
    (hz : z ∉ D) (p : RawSteps ColoringAdjacent n z e) :
    RawSteps (AvoidingColoringStep D) n z e ∨
      ∃ m < n, ∃ d ∈ D, RawSteps ColoringAdjacent m d e := by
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

private lemma raw_not_mutually_blocked (C D : List (ℤ × ℤ))
    (hdis : C.Disjoint D) {c e : ℤ × ℤ} (hcC : c ∈ C)
    (hC : ∀ w ∈ C, ¬ Relation.ReflTransGen (AvoidingColoringStep D) w e)
    (hD : ∀ w ∈ D, ¬ Relation.ReflTransGen (AvoidingColoringStep C) w e) : False := by
  let P : ℕ → Prop := fun n =>
    (∃ w ∈ C, RawSteps ColoringAdjacent n w e) ∨
      (∃ w ∈ D, RawSteps ColoringAdjacent n w e)
  have hP : ∃ n, P n := by
    obtain ⟨m, p⟩ := rawAnySteps c e
    exact ⟨m, Or.inl ⟨c, hcC, p⟩⟩
  have hn := Nat.find_spec hP
  change (∃ w ∈ C, RawSteps ColoringAdjacent (Nat.find hP) w e) ∨
    (∃ w ∈ D, RawSteps ColoringAdjacent (Nat.find hP) w e) at hn
  rcases hn with ⟨w, hwC, hp⟩ | ⟨w, hwD, hp⟩
  · have hwD : w ∉ D := List.disjoint_left.mp hdis hwC
    rcases rawSteps_split_avoiding D hwD hp with hfree | hhit
    · exact hC w hwC (rawAvoidingSteps_toRefl hfree)
    · obtain ⟨m, hm, u, hu, q⟩ := hhit
      have hle : Nat.find hP ≤ m := Nat.find_le (Or.inr ⟨u, hu, q⟩)
      omega
  · have hwC : w ∉ C := List.disjoint_left.mp hdis.symm hwD
    rcases rawSteps_split_avoiding C hwC hp with hfree | hhit
    · exact hD w hwD (rawAvoidingSteps_toRefl hfree)
    · obtain ⟨m, hm, u, hu, q⟩ := hhit
      have hle : Nat.find hP ≤ m := Nat.find_le (Or.inl ⟨u, hu, q⟩)
      omega

/-- Two eligible raw geometries with the same enclosed domain cannot have
vertex-disjoint circuits. -/
theorem raw_circuits_not_disjoint_of_same_enclosed {h : ℤ × ℤ → ℤ}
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
      c parent.certificate.exterior :=
    (raw_mem_child_enclosed_iff_not_reach_parent hδ hcD).mp hcE
  have hd : ¬ Relation.ReflTransGen (AvoidingColoringStep γ.circuit)
      d parent.certificate.exterior :=
    (raw_mem_child_enclosed_iff_not_reach_parent hγ hdC).mp hdE
  apply raw_not_mutually_blocked γ.circuit δ.circuit hdis hcγ
  · intro w hw
    have hwD : w ∉ δ.circuit := List.disjoint_left.mp hdis hw
    have hwE : w ∈ δ.enclosed := by rw [← hdom]; exact γ.circuit_subset w hw
    exact (raw_mem_child_enclosed_iff_not_reach_parent hδ hwD).mp hwE
  · intro w hw
    have hwC : w ∉ γ.circuit := List.disjoint_left.mp hdis.symm hw
    have hwE : w ∈ γ.enclosed := by rw [hdom]; exact δ.circuit_subset w hw
    exact (raw_mem_child_enclosed_iff_not_reach_parent hγ hwC).mp hwE

/-- Unqualified height uniqueness on the complete raw eligible-child
catalogue.  This is stronger than the source-simple special case and makes no
simplicity or envelope assumption. -/
theorem essentialChildHeightUnique_raw {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) : EssentialChildHeightUnique parent := by
  intro γ δ hγ hδ hdom
  by_cases hdis : γ.circuit.Disjoint δ.circuit
  · exact (raw_circuits_not_disjoint_of_same_enclosed hγ hδ hdom hdis).elim
  · rw [List.disjoint_left] at hdis
    push Not at hdis
    obtain ⟨z, hzγ, hzδ⟩ := hdis
    calc
      circuitHeight γ h = h z := (hγ.2.2 z hzγ).symm
      _ = circuitHeight δ h := hδ.2.2 z hzδ

end
end SquareIce.RaySpinka.RawChildUniqueness
