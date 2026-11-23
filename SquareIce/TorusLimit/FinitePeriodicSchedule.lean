import SquareIce.TorusLimit.AdaptedProfileHeatBathConvergence

/-!
# A concrete periodic cofinal schedule on a finite nonempty index type

The schedule enumerates `Fin (Fintype.card α)` periodically and transports it
through `Fintype.equivFin`. Its period is `Fintype.card α`; every index occurs
in every block, so the schedule is cofinal for the finite heat-bath theorem.
-/

open Filter
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.PositiveFiniteLaw

noncomputable section

/-- Round-robin enumeration of a finite nonempty type. -/
def finiteRoundRobin (α : Type*) [Fintype α] [Nonempty α] (j : ℕ) : α :=
  (Fintype.equivFin α).symm
    ⟨j % Fintype.card α, Nat.mod_lt _ (Fintype.card_pos_iff.mpr inferInstance)⟩

lemma finiteRoundRobin_card_pos (α : Type*) [Fintype α] [Nonempty α] :
    0 < Fintype.card α := Fintype.card_pos_iff.mpr inferInstance

lemma finiteRoundRobin_eq_of_mod_eq {α : Type*} [Fintype α] [Nonempty α]
    {j k : ℕ} (h : j % Fintype.card α = k % Fintype.card α) :
    finiteRoundRobin α j = finiteRoundRobin α k := by
  unfold finiteRoundRobin
  have hfin :
      (⟨j % Fintype.card α, Nat.mod_lt _ (finiteRoundRobin_card_pos α)⟩ :
        Fin (Fintype.card α)) =
      ⟨k % Fintype.card α, Nat.mod_lt _ (finiteRoundRobin_card_pos α)⟩ :=
    Fin.ext h
  rw [hfin]

/-- The cardinality of the finite type is a positive period. -/
theorem finiteRoundRobin_period {α : Type*} [Fintype α] [Nonempty α] (j : ℕ) :
    finiteRoundRobin α (j + Fintype.card α) = finiteRoundRobin α j := by
  apply finiteRoundRobin_eq_of_mod_eq
  simp [Nat.add_mod]

/-- Every value occurs in the round-robin schedule. -/
theorem finiteRoundRobin_surjective {α : Type*} [Fintype α] [Nonempty α] :
    Function.Surjective (finiteRoundRobin α) := by
  intro a
  let e := Fintype.equivFin α
  refine ⟨(e a).1, ?_⟩
  change (finiteRoundRobin α) (e a).1 = a
  unfold finiteRoundRobin
  change e.symm ⟨_, _⟩ = a
  simpa only [Nat.mod_eq_of_lt (e a).2, Fin.eta, e.symm_apply_apply]

/-- Occurrences can be chosen arbitrarily late by adding whole periods. -/
theorem finiteRoundRobin_cofinal {α : Type*} [Fintype α] [Nonempty α] :
    CofinalSchedule (finiteRoundRobin α) := by
  intro a n
  obtain ⟨k, hk⟩ := finiteRoundRobin_surjective (α := α) a
  refine ⟨k + Fintype.card α * (n + 1), ?_, ?_⟩
  · have hc : 1 ≤ Fintype.card α := finiteRoundRobin_card_pos α
    calc
      n ≤ n + 1 := Nat.le_succ n
      _ = 1 * (n + 1) := (one_mul _).symm
      _ ≤ Fintype.card α * (n + 1) := Nat.mul_le_mul_right _ hc
      _ ≤ k + Fintype.card α * (n + 1) := Nat.le_add_left _ _
  · rw [← hk]
    apply finiteRoundRobin_eq_of_mod_eq
    simp [Nat.add_mod, Nat.mul_mod]

/-- The concrete round-robin schedule on torus vertices. -/
def vertexRoundRobin (n : ℕ) [NeZero n] : ℕ → Vertex n :=
  finiteRoundRobin (Vertex n)

theorem vertexRoundRobin_period (n : ℕ) [NeZero n] (j : ℕ) :
    vertexRoundRobin n (j + Fintype.card (Vertex n)) = vertexRoundRobin n j :=
  finiteRoundRobin_period j

theorem vertexRoundRobin_card_pos (n : ℕ) [NeZero n] :
    0 < Fintype.card (Vertex n) := finiteRoundRobin_card_pos (Vertex n)

theorem vertexRoundRobin_cofinal (n : ℕ) [NeZero n] :
    CofinalSchedule (vertexRoundRobin n) := finiteRoundRobin_cofinal

end
end SquareIce.TorusLimit.PositiveFiniteLaw

#print axioms SquareIce.TorusLimit.PositiveFiniteLaw.finiteRoundRobin_period
#print axioms SquareIce.TorusLimit.PositiveFiniteLaw.finiteRoundRobin_cofinal
#print axioms SquareIce.TorusLimit.PositiveFiniteLaw.vertexRoundRobin_period
#print axioms SquareIce.TorusLimit.PositiveFiniteLaw.vertexRoundRobin_cofinal
