import SquareIce.TorusLimit.RootedPositiveComponents

/-!
# Rooted-profile log-supermodularity and global weighted-profile FKG

The abstract graph-component inequality is completed here by the two facts
specific to the normalized height lattice: coordinate parity is independent
of the profile, and nonnegative profiles have unit jumps.  These exclude the
cross-positive edges which would otherwise distinguish the positive-support
graph of a maximum from the graph union.  The resulting equations identify
rooted graphs of meets/joins with graph meets/joins.  Together with the exact
zero-count identity, they prove log-supermodularity of the literal `2^k`
positive-boundary weight and hence global FKG on that finite profile lattice.

This is FKG for the already defined strict-positive torus wiring `B`.  It is
not comparison between two different `B`s, not general `B_pos`/`B_sym`
interval conditioning, and not full-plane CBC/FKG.
-/

open scoped BigOperators ENNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume
open SimpleGraph

noncomputable section

local instance absoluteProfileRootedHolleyPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

lemma abs_torusHeightAt_adj_rootedHolley {n : ℕ} [NeZero n]
    (h : TorusHeight n) {u v : Vertex n} (huv : (torusGraph n).Adj u v) :
    |torusHeightAt h u - torusHeightAt h v| = 1 := by
  obtain ⟨-, x, y, hxy, hx, hy⟩ := huv
  have h1 : torusHeightAt h u = h.1.1 x := by rw [← hx, torusHeightAt_vertexMod]
  have h2 : torusHeightAt h v = h.1.1 y := by rw [← hy, torusHeightAt_vertexMod]
  rw [h1, h2]
  exact h.1.2.2 x y hxy

/-- All normalized profiles have the same parity at a torus vertex. -/
lemma torusHeightAt_modEq_two {n : ℕ} [NeZero n]
    (ξ η : NonnegativeTorusHeight n) (u : Vertex n) :
    torusHeightAt ξ.1 u ≡ torusHeightAt η.1 u [ZMOD 2] := by
  have hξ := height_modEq_two ξ.1.1.2.1 ξ.1.1.2.2 (planeRepresentative u)
  have hη := height_modEq_two η.1.1.2.1 η.1.1.2.2 (planeRepresentative u)
  rw [← torusHeightAt_vertexMod ξ.1 (planeRepresentative u),
    vertexMod_planeRepresentative] at hξ
  rw [← torusHeightAt_vertexMod η.1 (planeRepresentative u),
    vertexMod_planeRepresentative] at hη
  exact hξ.trans hη.symm

/-- If one profile is zero at `u`, every other nonnegative profile is positive
at an adjacent `v`.  This parity argument is exactly what an arbitrary finite
support-graph model lacks. -/
lemma positive_of_eq_zero_adj {n : ℕ} [NeZero n]
    (ξ η : NonnegativeTorusHeight n) {u v : Vertex n}
    (huv : (torusGraph n).Adj u v) (hzero : torusHeightAt ξ.1 u = 0) :
    0 < torusHeightAt η.1 v := by
  have hnonneg : 0 ≤ torusHeightAt η.1 v := η.2 (planeRepresentative v)
  by_contra hnot
  have hηzero : torusHeightAt η.1 v = 0 := by omega
  have hstep := abs_torusHeightAt_adj_rootedHolley ξ.1 huv
  rw [hzero, zero_sub] at hstep
  have hξnonneg : 0 ≤ torusHeightAt ξ.1 v := ξ.2 (planeRepresentative v)
  have hξv : torusHeightAt ξ.1 v = 1 := by
    rw [abs_neg, abs_eq_self.mpr hξnonneg] at hstep
    omega
  have hpar := torusHeightAt_modEq_two ξ η v
  rw [hξv, hηzero] at hpar
  norm_num [Int.ModEq] at hpar

lemma torusHeightAt_sup_nonneg {n : ℕ} [NeZero n]
    (ξ η : NonnegativeTorusHeight n) (u : Vertex n) :
    torusHeightAt (ξ ⊔ η).1 u =
      max (torusHeightAt ξ.1 u) (torusHeightAt η.1 u) := rfl

lemma torusHeightAt_inf_nonneg {n : ℕ} [NeZero n]
    (ξ η : NonnegativeTorusHeight n) (u : Vertex n) :
    torusHeightAt (ξ ⊓ η).1 u =
      min (torusHeightAt ξ.1 u) (torusHeightAt η.1 u) := rfl

/-- If both endpoints are positive in a pointwise maximum, one of the two
profiles is positive at both endpoints. -/
lemma one_profile_pos_of_max_pos_adj {n : ℕ} [NeZero n]
    (ξ η : NonnegativeTorusHeight n) {u v : Vertex n}
    (huv : (torusGraph n).Adj u v)
    (hu : 0 < max (torusHeightAt ξ.1 u) (torusHeightAt η.1 u))
    (hv : 0 < max (torusHeightAt ξ.1 v) (torusHeightAt η.1 v)) :
    (0 < torusHeightAt ξ.1 u ∧ 0 < torusHeightAt ξ.1 v) ∨
      (0 < torusHeightAt η.1 u ∧ 0 < torusHeightAt η.1 v) := by
  have hξu0 : 0 ≤ torusHeightAt ξ.1 u := ξ.2 (planeRepresentative u)
  have hξv0 : 0 ≤ torusHeightAt ξ.1 v := ξ.2 (planeRepresentative v)
  have hηu0 : 0 ≤ torusHeightAt η.1 u := η.2 (planeRepresentative u)
  have hηv0 : 0 ≤ torusHeightAt η.1 v := η.2 (planeRepresentative v)
  by_cases hξu : 0 < torusHeightAt ξ.1 u
  · by_cases hξv : 0 < torusHeightAt ξ.1 v
    · exact Or.inl ⟨hξu, hξv⟩
    · right
      have hξvzero : torusHeightAt ξ.1 v = 0 := by omega
      have hηu := positive_of_eq_zero_adj ξ η huv.symm hξvzero
      have hηv : 0 < torusHeightAt η.1 v := by
        rw [hξvzero, max_eq_right hηv0] at hv
        exact hv
      exact ⟨hηu, hηv⟩
  · right
    have hξuzero : torusHeightAt ξ.1 u = 0 := by omega
    have hηv := positive_of_eq_zero_adj ξ η huv hξuzero
    have hηu : 0 < torusHeightAt η.1 u := by
      rw [hξuzero, max_eq_right hηu0] at hu
      exact hu
    exact ⟨hηu, hηv⟩

/-- Rooted positive-support graphs commute with pointwise infima. -/
lemma rootedPositiveGraph_inf {n : ℕ} [NeZero n]
    (ξ η : NonnegativeTorusHeight n) (B : Set (Vertex n)) :
    rootedPositiveGraph (ξ ⊓ η) B =
      rootedPositiveGraph ξ B ⊓ rootedPositiveGraph η B := by
  ext x y
  cases x with
  | none =>
    cases y with
    | none => simp [rootedPositiveGraph]
    | some v =>
      simp only [rootedPositiveGraph_none_some, inf_adj]
      rw [torusHeightAt_inf_nonneg]
      have hξ := ξ.2 (planeRepresentative v)
      have hη := η.2 (planeRepresentative v)
      constructor
      · rintro ⟨hvB, hpos⟩
        exact ⟨⟨hvB, lt_of_lt_of_le hpos (min_le_left _ _)⟩,
          ⟨hvB, lt_of_lt_of_le hpos (min_le_right _ _)⟩⟩
      · rintro ⟨⟨hvB, hξpos⟩, -, hηpos⟩
        exact ⟨hvB, lt_min hξpos hηpos⟩
  | some u =>
    cases y with
    | none =>
      simp only [rootedPositiveGraph_some_none, inf_adj]
      rw [torusHeightAt_inf_nonneg]
      have hξ := ξ.2 (planeRepresentative u)
      have hη := η.2 (planeRepresentative u)
      constructor
      · rintro ⟨huB, hpos⟩
        exact ⟨⟨huB, lt_of_lt_of_le hpos (min_le_left _ _)⟩,
          ⟨huB, lt_of_lt_of_le hpos (min_le_right _ _)⟩⟩
      · rintro ⟨⟨huB, hξpos⟩, -, hηpos⟩
        exact ⟨huB, lt_min hξpos hηpos⟩
    | some v =>
      simp only [rootedPositiveGraph_some_some, inf_adj]
      rw [torusHeightAt_inf_nonneg, torusHeightAt_inf_nonneg]
      have hξu := ξ.2 (planeRepresentative u)
      have hξv := ξ.2 (planeRepresentative v)
      have hηu := η.2 (planeRepresentative u)
      have hηv := η.2 (planeRepresentative v)
      constructor
      · rintro ⟨huv, hu, hv⟩
        exact ⟨⟨huv, lt_of_lt_of_le hu (min_le_left _ _),
            lt_of_lt_of_le hv (min_le_left _ _)⟩,
          huv, lt_of_lt_of_le hu (min_le_right _ _),
            lt_of_lt_of_le hv (min_le_right _ _)⟩
      · rintro ⟨⟨huv, hξu, hξv⟩, -, hηu, hηv⟩
        exact ⟨huv, lt_min hξu hηu, lt_min hξv hηv⟩

/-- Rooted positive-support graphs commute with pointwise suprema.  The
parity lemma is used only for the ordinary torus edges. -/
lemma rootedPositiveGraph_sup {n : ℕ} [NeZero n]
    (ξ η : NonnegativeTorusHeight n) (B : Set (Vertex n)) :
    rootedPositiveGraph (ξ ⊔ η) B =
      rootedPositiveGraph ξ B ⊔ rootedPositiveGraph η B := by
  ext x y
  cases x with
  | none =>
    cases y with
    | none => simp [rootedPositiveGraph]
    | some v =>
      simp only [rootedPositiveGraph_none_some, sup_adj]
      rw [torusHeightAt_sup_nonneg]
      have hξ := ξ.2 (planeRepresentative v)
      have hη := η.2 (planeRepresentative v)
      constructor
      · rintro ⟨hvB, hpos⟩
        rcases lt_or_ge 0 (torusHeightAt ξ.1 v) with hξpos | hξnonpos
        · exact Or.inl ⟨hvB, hξpos⟩
        · exact Or.inr ⟨hvB, by omega⟩
      · rintro (⟨hvB, hξpos⟩ | ⟨hvB, hηpos⟩)
        · exact ⟨hvB, lt_of_lt_of_le hξpos (le_max_left _ _)⟩
        · exact ⟨hvB, lt_of_lt_of_le hηpos (le_max_right _ _)⟩
  | some u =>
    cases y with
    | none =>
      simp only [rootedPositiveGraph_some_none, sup_adj]
      rw [torusHeightAt_sup_nonneg]
      have hξ := ξ.2 (planeRepresentative u)
      have hη := η.2 (planeRepresentative u)
      constructor
      · rintro ⟨huB, hpos⟩
        rcases lt_or_ge 0 (torusHeightAt ξ.1 u) with hξpos | hξnonpos
        · exact Or.inl ⟨huB, hξpos⟩
        · exact Or.inr ⟨huB, by omega⟩
      · rintro (⟨huB, hξpos⟩ | ⟨huB, hηpos⟩)
        · exact ⟨huB, lt_of_lt_of_le hξpos (le_max_left _ _)⟩
        · exact ⟨huB, lt_of_lt_of_le hηpos (le_max_right _ _)⟩
    | some v =>
      simp only [rootedPositiveGraph_some_some, sup_adj]
      rw [torusHeightAt_sup_nonneg, torusHeightAt_sup_nonneg]
      constructor
      · rintro ⟨huv, hu, hv⟩
        rcases one_profile_pos_of_max_pos_adj ξ η huv hu hv with hξ | hη
        · exact Or.inl ⟨huv, hξ.1, hξ.2⟩
        · exact Or.inr ⟨huv, hη.1, hη.2⟩
      · rintro (⟨huv, hξu, hξv⟩ | ⟨huv, hηu, hηv⟩)
        · exact ⟨huv, lt_of_lt_of_le hξu (le_max_left _ _),
            lt_of_lt_of_le hξv (le_max_left _ _)⟩
        · exact ⟨huv, lt_of_lt_of_le hηu (le_max_right _ _),
            lt_of_lt_of_le hηv (le_max_right _ _)⟩

/-- Zero vertices as a finite indicator sum. -/
lemma card_zeroSupport_eq_sum_rootedHolley {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) :
    Nat.card (ZeroSupport ξ) =
      ∑ u : Vertex n, if torusHeightAt ξ.1 u = 0 then 1 else 0 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

/-- Exact zero-count identity for meet and join. -/
lemma card_zeroSupport_inf_sup {n : ℕ} [NeZero n]
    (ξ η : NonnegativeTorusHeight n) :
    Nat.card (ZeroSupport ξ) + Nat.card (ZeroSupport η) =
      Nat.card (ZeroSupport (ξ ⊓ η)) + Nat.card (ZeroSupport (ξ ⊔ η)) := by
  rw [card_zeroSupport_eq_sum_rootedHolley, card_zeroSupport_eq_sum_rootedHolley,
    card_zeroSupport_eq_sum_rootedHolley, card_zeroSupport_eq_sum_rootedHolley]
  simp_rw [torusHeightAt_inf_nonneg, torusHeightAt_sup_nonneg]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have hξnonneg : 0 ≤ torusHeightAt ξ.1 u := ξ.2 (planeRepresentative u)
  have hηnonneg : 0 ≤ torusHeightAt η.1 u := η.2 (planeRepresentative u)
  have hmin : min (torusHeightAt ξ.1 u) (torusHeightAt η.1 u) = 0 ↔
      torusHeightAt ξ.1 u = 0 ∨ torusHeightAt η.1 u = 0 := by
    constructor <;> omega
  have hmax : max (torusHeightAt ξ.1 u) (torusHeightAt η.1 u) = 0 ↔
      torusHeightAt ξ.1 u = 0 ∧ torusHeightAt η.1 u = 0 := by
    constructor <;> omega
  simp only [hmin, hmax]
  by_cases hξ : torusHeightAt ξ.1 u = 0 <;>
    by_cases hη : torusHeightAt η.1 u = 0 <;> simp [hξ, hη]

/-- Log-supermodularity of the number of free components. -/
lemma card_freeComponent_add_le_inf_sup {n : ℕ} [NeZero n]
    (ξ η : NonnegativeTorusHeight n) (B : Set (Vertex n)) :
    Fintype.card (FreeComponent ξ B) + Fintype.card (FreeComponent η B) ≤
      Fintype.card (FreeComponent (ξ ⊓ η) B) +
        Fintype.card (FreeComponent (ξ ⊔ η) B) := by
  have hgraph := card_components_add_le_card_inter_add_card_union
    (rootedPositiveGraph ξ B) (rootedPositiveGraph η B)
  rw [← rootedPositiveGraph_inf, ← rootedPositiveGraph_sup] at hgraph
  have hξ := card_free_add_card_zero_add_one_eq_card_rooted ξ B
  have hη := card_free_add_card_zero_add_one_eq_card_rooted η B
  have hmin := card_free_add_card_zero_add_one_eq_card_rooted (ξ ⊓ η) B
  have hmax := card_free_add_card_zero_add_one_eq_card_rooted (ξ ⊔ η) B
  have hzero := card_zeroSupport_inf_sup ξ η
  simp only [← Nat.card_eq_fintype_card]
  omega

end
end SquareIce.TorusLimit
