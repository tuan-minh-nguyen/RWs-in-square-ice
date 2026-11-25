/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedShiftedMomentVertexRecursion

/-!
# Boundary-residual shifted moments on the joined finite cell

The two potentials in `(qjoin)` have a common boundary value, not a zero one.
This module keeps that value explicitly. Every horizontal row is centred at
its common left endpoint. The centred field obeys the same weighted path
estimate as a zero-boundary field, while the uncentred second moment retains
twice the literal joined-weight moment of the boundary extension.

Substituting this estimate in the native source-energy recurrence removes the
`JoinedZeroBoundary` premise from the successor moment inequality. The new
right-hand residual is the second moment of the shifted-power defect on the
left boundary extension. The mixed lower-power term, baseline, predecessor
energy, doubled boundary masses, both cell copies and all edge weights remain
in the statement. This is a fixed-cell residual recurrence, not a completed
iteration or a changing-cell statistical estimate.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

/-- The common left-boundary value, extended constantly along each horizontal
row. The second copy uses the same identified boundary representative. -/
def joinedLeftAnchor (U : Rect) (f : JoinedVertex U → ℝ) : JoinedVertex U → ℝ
  | Sum.inl x => f (Sum.inl (0, x.2))
  | Sum.inr x => f (Sum.inl (0, x.1.2))

/-- The weighted second moment of the left-boundary extension. -/
def joinedLeftBoundaryMoment (U : Rect) (f : JoinedVertex U → ℝ) : ℝ :=
  orderedVertexMoment (joinedWeight U) (joinedLeftAnchor U f)

private lemma sum_interior_apply_bcr (U : Rect) (F : Vertex U → ℝ) :
    (∑ x : Interior U, F x.1) =
      ∑ x : Vertex U, if ¬ onBoundary U x then F x else 0 := by
  classical
  let s : Finset (Vertex U) := Finset.univ.filter (fun x => ¬ onBoundary U x)
  have hs : ∀ x : Vertex U, x ∈ s ↔ ¬ onBoundary U x := by
    intro x
    simp [s]
  have h := Finset.sum_subtype (F := inferInstanceAs (Fintype (Interior U)))
    s hs F
  simpa only [s, Finset.sum_filter, Finset.sum_const_zero] using h.symm

/-- Exact two-copy second-moment dictionary, with no boundary-vanishing
condition. On the boundary the doubled joined mass agrees with the two equal
contributions from the original cells. -/
theorem orderedVertexMoment_pairToJoined_eq_two_vertexSq (U : Rect)
    (fminus fplus : Vertex U → ℝ) (h : BoundaryAgree U fminus fplus) :
    orderedVertexMoment (joinedWeight U) (pairToJoined U fminus fplus) =
      FiniteCell.Response.Grid.vertexSq U fminus +
        FiniteCell.Response.Grid.vertexSq U fplus := by
  classical
  unfold orderedVertexMoment FiniteCell.Response.Grid.vertexSq
  rw [Fintype.sum_sum_type]
  change (∑ x : Vertex U, joinedWeight U (Sum.inl x) * fminus x ^ 2) +
    (∑ x : Interior U, vertexWeight U x.1 * fplus x.1 ^ 2) = _
  rw [sum_interior_apply_bcr U (fun x => vertexWeight U x * fplus x ^ 2)]
  have hfirst :
      (∑ x : Vertex U, joinedWeight U (Sum.inl x) * fminus x ^ 2) =
        ∑ x : Vertex U, (if onBoundary U x then
          2 * (vertexWeight U x * fminus x ^ 2)
          else vertexWeight U x * fminus x ^ 2) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : onBoundary U x
    · simp only [joinedWeight, hx, if_true]
      ring
    · simp [joinedWeight, hx]
  have hsecond :
      (∑ x : Vertex U, if ¬ onBoundary U x then
        vertexWeight U x * fplus x ^ 2 else 0) =
        ∑ x : Vertex U, (if onBoundary U x then 0
          else vertexWeight U x * fplus x ^ 2) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : onBoundary U x <;> simp [hx]
  rw [hfirst, hsecond, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : onBoundary U x
  · simp only [hx, if_true]
    rw [h x hx]
    ring
  · simp only [hx, if_false]
    ring

private lemma bondDirichletSum_pairToJoined_bcr (U : Rect)
    (fminus fplus : Vertex U → ℝ) (h : BoundaryAgree U fminus fplus) :
    bondDirichletSum U (pairToJoined U fminus fplus) =
      unnormalizedEnergy U (gradient U fminus) +
        unnormalizedEnergy U (gradient U fplus) := by
  unfold bondDirichletSum unnormalizedEnergy
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp_rw [pairToJoined_copy_false, pairToJoined_copy_true U h,
    gradient_eq_endpoints]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro e _
    ring
  · apply Finset.sum_congr rfl
    intro e _
    ring

/-- A left-anchored version of the native horizontal path estimate. -/
private lemma vertexSq_leftAnchored_le_horizontal (U : Rect)
    (g : Vertex U → ℝ) (hg : ∀ j : Fin (U.n + 1), g (0, j) = 0) :
    FiniteCell.Response.Grid.vertexSq U g ≤
      (U.m : ℝ) ^ 2 * horizontalEnergy U (gradient U g) := by
  classical
  have hpoint (i : Fin (U.m + 1)) (j : Fin (U.n + 1)) :
      g (i, j) ^ 2 ≤ (U.m : ℝ) *
        ∑ k : Fin U.m, (gradient U g (Sum.inl (k, j))) ^ 2 := by
    have hzero : extendVertices U g 0 j.val = 0 := by
      simpa [extendVertices, j.isLt] using hg j
    have h := FiniteCell.Response.nat_left_dirichlet_sq_le U.m i.val
      (Nat.le_of_lt_succ i.isLt) (fun k => extendVertices U g k j.val) hzero
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => (extendVertices U g (k + 1) j.val -
        extendVertices U g k j.val) ^ 2) U.m] at h
    rw [FiniteCell.Response.Grid.extendVertices_apply_inside] at h
    simpa only [gradient_h,
      FiniteCell.Response.Grid.extendVertices_castSucc_inside,
      FiniteCell.Response.Grid.extendVertices_succ_inside,
      Nat.cast_ofNat] using h
  have hrow (j : Fin (U.n + 1)) :
      (∑ i : Fin (U.m + 1), coordWeight U.m i * g (i, j) ^ 2) ≤
        (U.m : ℝ) ^ 2 * ∑ k : Fin U.m,
          (gradient U g (Sum.inl (k, j))) ^ 2 := by
    calc
      (∑ i : Fin (U.m + 1), coordWeight U.m i * g (i, j) ^ 2) ≤
          ∑ i : Fin (U.m + 1), coordWeight U.m i *
            ((U.m : ℝ) * ∑ k : Fin U.m,
              (gradient U g (Sum.inl (k, j))) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hpoint i j) (coordWeight_pos i).le
      _ = ((U.m : ℝ) * ∑ k : Fin U.m,
            (gradient U g (Sum.inl (k, j))) ^ 2) *
          ∑ i : Fin (U.m + 1), coordWeight U.m i := by
        rw [← Finset.sum_mul]
        ring
      _ = (U.m : ℝ) ^ 2 * ∑ k : Fin U.m,
          (gradient U g (Sum.inl (k, j))) ^ 2 := by
        rw [coordWeight_sum U.hm]
        ring
  rw [FiniteCell.Response.Grid.vertexSq, horizontalEnergy,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  calc
    (∑ j : Fin (U.n + 1), ∑ i : Fin (U.m + 1),
        vertexWeight U (i, j) * g (i, j) * g (i, j)) =
        ∑ j : Fin (U.n + 1), coordWeight U.n j *
          ∑ i : Fin (U.m + 1), coordWeight U.m i * g (i, j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [vertexWeight]
      ring
    _ ≤ ∑ j : Fin (U.n + 1), coordWeight U.n j *
        ((U.m : ℝ) ^ 2 * ∑ k : Fin U.m,
          (gradient U g (Sum.inl (k, j))) ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hrow j) (coordWeight_pos j).le
    _ = (U.m : ℝ) ^ 2 * ∑ j : Fin (U.n + 1), ∑ k : Fin U.m,
        coordWeight U.n j * gradient U g (Sum.inl (k, j)) *
          gradient U g (Sum.inl (k, j)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = (U.m : ℝ) ^ 2 * ∑ k : Fin U.m, ∑ j : Fin (U.n + 1),
        coordWeight U.n j * gradient U g (Sum.inl (k, j)) *
          gradient U g (Sum.inl (k, j)) := by
      rw [Finset.sum_comm]

private lemma vertexSq_sub_leftAnchor_le_horizontal (U : Rect)
    (f : Vertex U → ℝ) :
    FiniteCell.Response.Grid.vertexSq U
        (fun x => f x - f (0, x.2)) ≤
      (U.m : ℝ) ^ 2 * horizontalEnergy U (gradient U f) := by
  let g : Vertex U → ℝ := fun x => f x - f (0, x.2)
  have hg : ∀ j : Fin (U.n + 1), g (0, j) = 0 := by
    intro j
    simp [g]
  have hgrad : ∀ e : HEdge U,
      gradient U g (Sum.inl e) = gradient U f (Sum.inl e) := by
    intro e
    simp only [gradient_h, g]
    ring
  have h := vertexSq_leftAnchored_le_horizontal U g hg
  change FiniteCell.Response.Grid.vertexSq U g ≤ _
  rw [horizontalEnergy] at h ⊢
  simp_rw [hgrad] at h
  exact h

private lemma leftAnchor_pairToJoined (U : Rect)
    (fminus fplus : Vertex U → ℝ) (h : BoundaryAgree U fminus fplus) :
    pairToJoined U
        (fun x => fminus x - fminus (0, x.2))
        (fun x => fplus x - fplus (0, x.2)) =
      fun z => pairToJoined U fminus fplus z -
        joinedLeftAnchor U (pairToJoined U fminus fplus) z := by
  funext z
  cases z with
  | inl x => rfl
  | inr x =>
      change fplus x.1 - fplus (0, x.1.2) =
        fplus x.1 - fminus (0, x.1.2)
      rw [h (0, x.1.2) (Or.inl rfl)]

/-- The centred joined field has the zero-boundary path constant even though
only the common left endpoint of each row has been set to zero. -/
theorem orderedVertexMoment_joined_sub_leftAnchor_le_half_width_sq_mul_dirichlet
    (U : Rect) (f : JoinedVertex U → ℝ) :
    orderedVertexMoment (joinedWeight U)
        (fun z => f z - joinedLeftAnchor U f z) ≤
      (U.m : ℝ) ^ 2 / 2 *
        orderedDirichletEnergy (joinedConductance U) f := by
  obtain ⟨fminus, fplus, hagree, rfl⟩ := exists_boundaryAgree_pair U f
  let gm : Vertex U → ℝ := fun x => fminus x - fminus (0, x.2)
  let gp : Vertex U → ℝ := fun x => fplus x - fplus (0, x.2)
  have hga : BoundaryAgree U gm gp := by
    intro x hx
    dsimp [gm, gp]
    rw [hagree x hx]
    have hx0 : fminus (0, x.2) = fplus (0, x.2) :=
      hagree (0, x.2) (Or.inl rfl)
    rw [hx0]
  have hpair : pairToJoined U gm gp =
      fun z => pairToJoined U fminus fplus z -
        joinedLeftAnchor U (pairToJoined U fminus fplus) z :=
    leftAnchor_pairToJoined U fminus fplus hagree
  have hm := vertexSq_sub_leftAnchor_le_horizontal U fminus
  have hp := vertexSq_sub_leftAnchor_le_horizontal U fplus
  have hen : orderedDirichletEnergy (joinedConductance U)
      (pairToJoined U fminus fplus) =
      2 * (unnormalizedEnergy U (gradient U fminus) +
        unnormalizedEnergy U (gradient U fplus)) := by
    rw [orderedDirichletEnergy_joined_eq_two_bondDirichletSum,
      bondDirichletSum_pairToJoined_bcr U fminus fplus hagree]
  rw [← hpair, orderedVertexMoment_pairToJoined_eq_two_vertexSq U gm gp hga,
    hen]
  have hvm := verticalEnergy_nonneg U (gradient U fminus)
  have hvp := verticalEnergy_nonneg U (gradient U fplus)
  rw [unnormalizedEnergy_eq, unnormalizedEnergy_eq]
  change FiniteCell.Response.Grid.vertexSq U gm +
      FiniteCell.Response.Grid.vertexSq U gp ≤ _
  change FiniteCell.Response.Grid.vertexSq U gm ≤ _ at hm
  change FiniteCell.Response.Grid.vertexSq U gp ≤ _ at hp
  nlinarith [sq_nonneg (U.m : ℝ)]

/-- General common-boundary Poincare inequality with an explicit residual.
No zero-boundary premise occurs. -/
theorem orderedVertexMoment_joined_le_width_sq_mul_dirichlet_add_two_leftBoundaryMoment
    (U : Rect) (f : JoinedVertex U → ℝ) :
    orderedVertexMoment (joinedWeight U) f ≤
      (U.m : ℝ) ^ 2 * orderedDirichletEnergy (joinedConductance U) f +
        2 * joinedLeftBoundaryMoment U f := by
  have hc := orderedVertexMoment_joined_sub_leftAnchor_le_half_width_sq_mul_dirichlet U f
  have hpoint (z : JoinedVertex U) :
      joinedWeight U z * f z ^ 2 ≤
        2 * (joinedWeight U z * (f z - joinedLeftAnchor U f z) ^ 2) +
          2 * (joinedWeight U z * joinedLeftAnchor U f z ^ 2) := by
    have hw := (joinedWeight_pos U z).le
    nlinarith [sq_nonneg (f z - 2 * joinedLeftAnchor U f z)]
  unfold orderedVertexMoment joinedLeftBoundaryMoment
  calc
    (∑ x, joinedWeight U x * f x ^ 2) ≤
        ∑ x, (2 * (joinedWeight U x * (f x - joinedLeftAnchor U f x) ^ 2) +
          2 * (joinedWeight U x * joinedLeftAnchor U f x ^ 2)) :=
      Finset.sum_le_sum (fun x _ => hpoint x)
    _ = 2 * orderedVertexMoment (joinedWeight U)
          (fun z => f z - joinedLeftAnchor U f z) +
        2 * orderedVertexMoment (joinedWeight U) (joinedLeftAnchor U f) := by
      unfold orderedVertexMoment
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ 2 * ((U.m : ℝ) ^ 2 / 2 *
          orderedDirichletEnergy (joinedConductance U) f) +
        2 * orderedVertexMoment (joinedWeight U) (joinedLeftAnchor U f) := by
      linarith
    _ = (U.m : ℝ) ^ 2 * orderedDirichletEnergy (joinedConductance U) f +
        2 * orderedVertexMoment (joinedWeight U) (joinedLeftAnchor U f) := by ring

/-- Successor defect recurrence with the common nonzero boundary retained as
an explicit left-boundary residual. -/
theorem orderedVertexMoment_joined_shiftPowerDefect_succ_add_predecessorEnergy_le_vertexMoment_add_leftBoundaryResidual
    (U : Rect) (n : ℕ) {b β : ℝ} (hb : 0 < b)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hqjoin :
      -∑ x, joinedWeight U x * phiDeriv (n + 1) b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U (n + 1) b f B) :
    orderedVertexMoment (joinedWeight U)
        (fun x => shiftPowerDefect (n + 1) b (f x)) +
        2 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          orderedDirichletEnergy (joinedConductance U)
            (fun x => shift b (f x) ^ n) ≤
      128 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
        joinedShiftPowerMoment U (2 * n) b f +
      2 * joinedLeftBoundaryMoment U
        (fun x => shiftPowerDefect (n + 1) b (f x)) := by
  let m2 : ℝ := (U.m : ℝ) ^ 2
  let C : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2
  let E0 : ℝ := orderedDirichletEnergy (joinedConductance U)
    (fun x => shift b (f x) ^ n)
  let E1 : ℝ := orderedDirichletEnergy (joinedConductance U)
    (fun x => shift b (f x) ^ (n + 1))
  let D : ℝ := orderedVertexMoment (joinedWeight U)
    (fun x => shiftPowerDefect (n + 1) b (f x))
  let A : ℝ := joinedLeftBoundaryMoment U
    (fun x => shiftPowerDefect (n + 1) b (f x))
  let L : ℝ := bondShiftLowerMoment U (n + 1) b f
  let M : ℝ := joinedShiftPowerMoment U (2 * n) b f
  have hm2 : 0 ≤ m2 := by positivity
  have hC : 0 ≤ C := by positivity
  have hp : D ≤ m2 * E1 + 2 * A := by
    have h := orderedVertexMoment_joined_le_width_sq_mul_dirichlet_add_two_leftBoundaryMoment
      U (fun x => shiftPowerDefect (n + 1) b (f x))
    rw [orderedDirichletEnergy_joined_shiftPowerDefect] at h
    exact h
  have he : E1 + 4 * C * E0 ≤ 16 * C * L := by
    have h := orderedDirichletEnergy_joined_halfPower_succ_add_four_source_sq_mul_halfPower_le
      U n hb f B hB hqjoin
    dsimp [E0, E1, C, L]
    convert h using 1 <;> ring
  have hE0 : 0 ≤ E0 := by
    dsimp [E0]
    unfold orderedDirichletEnergy
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro y _
    exact mul_nonneg (joinedConductance_nonneg U x y) (sq_nonneg _)
  have hv : L ≤ 8 * M := by
    dsimp [L, M]
    simpa only [Nat.add_sub_cancel] using
      bondShiftLowerMoment_le_eight_joinedShiftPowerMoment U (n + 1) b f
  have hmhe := mul_le_mul_of_nonneg_left he hm2
  have hv' : 16 * m2 * C * L ≤ 16 * m2 * C * (8 * M) := by
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have hcalc : D + 2 * m2 * C * E0 ≤ 128 * m2 * C * M + 2 * A := by
    calc
      D + 2 * m2 * C * E0 ≤ (m2 * E1 + 2 * A) + 2 * m2 * C * E0 :=
        add_le_add hp (le_refl _)
      _ = m2 * E1 + 2 * m2 * C * E0 + 2 * A := by ring
      _ ≤ m2 * E1 + 4 * m2 * C * E0 + 2 * A := by
        have hnon : 0 ≤ 2 * m2 * C * E0 := by positivity
        linarith
      _ = m2 * (E1 + 4 * C * E0) + 2 * A := by ring
      _ ≤ m2 * (16 * C * L) + 2 * A := add_le_add hmhe (le_refl _)
      _ = 16 * m2 * C * L + 2 * A := by ring
      _ ≤ 16 * m2 * C * (8 * M) + 2 * A := add_le_add hv' (le_refl _)
      _ = 128 * m2 * C * M + 2 * A := by ring
  dsimp [D, A, m2, C, M] at hcalc
  convert hcalc using 1 <;> ring

/-- Direct shifted-moment successor recurrence. The mixed lower-power and
baseline terms are unchanged; only the common-boundary residual is added. -/
theorem joinedShiftPowerMoment_two_mul_succ_add_predecessorEnergy_le_vertexMoment_add_leftBoundaryResidual
    (U : Rect) (n : ℕ) {b β : ℝ} (hb : 0 < b)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hqjoin :
      -∑ x, joinedWeight U x * phiDeriv (n + 1) b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U (n + 1) b f B) :
    joinedShiftPowerMoment U (2 * (n + 1)) b f +
        2 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          orderedDirichletEnergy (joinedConductance U)
            (fun x => shift b (f x) ^ n) ≤
      2 * b ^ (n + 1) * joinedShiftPowerMoment U (n + 1) b f -
        2 * area U * b ^ (2 * (n + 1)) +
        128 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          joinedShiftPowerMoment U (2 * n) b f +
        2 * joinedLeftBoundaryMoment U
          (fun x => shiftPowerDefect (n + 1) b (f x)) := by
  have h := orderedVertexMoment_joined_shiftPowerDefect_succ_add_predecessorEnergy_le_vertexMoment_add_leftBoundaryResidual
    U n hb f B hB hqjoin
  rw [orderedVertexMoment_joined_shiftPowerDefect_eq] at h
  linarith

end

end SquareIce.CellGrid.Rect
