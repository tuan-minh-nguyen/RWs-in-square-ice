/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.JoinedCell.LocalDegree
import SquareIce.Analysis.FiniteCell.CellEnergyResidual

/-!
# Zero-boundary Poincare and a localized moment step on the joined cell

The boundary-identified cell has two ordinary rectangular copies away from
its common geometric boundary.  For a function vanishing on that boundary,
applying the native horizontal-path Poincare inequality on both copies gives
an exact weighted-vertex/ordered-Dirichlet comparison with constant `m² / 2`.
The proof retains every original edge weight, both copies of boundary bonds,
and the doubled boundary mass (whose localized value is zero).

Combining this comparison with the degree-eight cutoff estimate controls the
localized vertex moment by the signed source pairing and the unlocalized
vertex moment.  This is a finite-cell graph ingredient, not a uniform Moser
iteration, statistical source bound, focal-slit estimate or QIP statement.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

/-- Vanishing on the common geometric boundary of the two joined copies.
The second copy has only interior vertices, so no separate condition is needed. -/
def JoinedZeroBoundary (U : Rect) (f : JoinedVertex U → ℝ) : Prop :=
  ∀ x, onBoundary U x → f (Sum.inl x) = 0

/-- The literal two-copy weighted bond Dirichlet sum. -/
def bondDirichletSum (U : Rect) (f : JoinedVertex U → ℝ) : ℝ :=
  ∑ z : Bool × Edge U, edgeWeight U z.2 *
    (f (copyVertex U z.1 (rightEndpoint U z.2)) -
      f (copyVertex U z.1 (leftEndpoint U z.2))) ^ 2

/-- Ordered conductance energy is exactly twice the two-copy positive-bond
energy.  Unlike the half-power dictionary, this identity needs no shift or
convexity hypothesis. -/
theorem orderedDirichletEnergy_joined_eq_two_bondDirichletSum
    (U : Rect) (f : JoinedVertex U → ℝ) :
    orderedDirichletEnergy (joinedConductance U) f =
      2 * bondDirichletSum U f := by
  exact sum_joinedConductance_mul U (fun x y => (f y - f x) ^ 2)
    (fun x => by simp) (fun x y => by ring)

private lemma bondDirichletSum_pairToJoined (U : Rect)
    (fminus fplus : Vertex U → ℝ) (h : BoundaryAgree U fminus fplus) :
    bondDirichletSum U (pairToJoined U fminus fplus) =
      unnormalizedEnergy U (gradient U fminus) +
        unnormalizedEnergy U (gradient U fplus) := by
  unfold bondDirichletSum unnormalizedEnergy
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp only [pairToJoined_copy_false, pairToJoined_copy_true U h, gradient_eq_endpoints,
    pow_two, mul_assoc]

/-- Exact energy identity with the two actual rectangular gradients. -/
theorem joinedEnergy_eq_two_sum_cellEnergy (U : Rect)
    (fminus fplus : Vertex U → ℝ) (h : BoundaryAgree U fminus fplus) :
    orderedDirichletEnergy (joinedConductance U) (pairToJoined U fminus fplus) =
      2 * (unnormalizedEnergy U (gradient U fminus) +
        unnormalizedEnergy U (gradient U fplus)) := by
  rw [orderedDirichletEnergy_joined_eq_two_bondDirichletSum,
    bondDirichletSum_pairToJoined U fminus fplus h]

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
  rw [sum_interior_apply U (fun x => vertexWeight U x * fplus x ^ 2),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : onBoundary U x
  · simp [joinedWeight, hx, h x hx]
    ring
  · simp [joinedWeight, hx]
    ring

private lemma vertexSq_le_width_sq_mul_unnormalizedEnergy
    (U : Rect) (u : dirichlet U) :
    FiniteCell.Response.Grid.vertexSq U u.1 ≤
      (U.m : ℝ) ^ 2 * unnormalizedEnergy U (gradient U u.1) := by
  have h := FiniteCell.Response.Grid.vertexSq_dirichlet_le_horizontal U u
  have hv := verticalEnergy_nonneg U (gradient U u.1)
  have heq := unnormalizedEnergy_eq U (gradient U u.1)
  have hm : 0 ≤ (U.m : ℝ) ^ 2 := sq_nonneg _
  calc
    FiniteCell.Response.Grid.vertexSq U u.1 ≤
        (U.m : ℝ) ^ 2 * horizontalEnergy U (gradient U u.1) := h
    _ ≤ (U.m : ℝ) ^ 2 * unnormalizedEnergy U (gradient U u.1) := by
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by linarith) hm

/-- Zero-boundary weighted Poincare inequality on the literal joined cell.
The constant is one half of the square of the horizontal width; the factor one
half is exactly the ordered-versus-unordered bond normalization. -/
theorem orderedVertexMoment_joined_le_half_width_sq_mul_dirichlet
    (U : Rect) (f : JoinedVertex U → ℝ) (hf : JoinedZeroBoundary U f) :
    orderedVertexMoment (joinedWeight U) f ≤
      (U.m : ℝ) ^ 2 / 2 * orderedDirichletEnergy (joinedConductance U) f := by
  obtain ⟨fminus, fplus, hagree, rfl⟩ := exists_boundaryAgree_pair U f
  let uminus : dirichlet U := ⟨fminus, fun x hx => hf x hx⟩
  let uplus : dirichlet U := ⟨fplus, fun x hx => by
    rw [← hagree x hx]
    exact hf x hx⟩
  have hm := vertexSq_le_width_sq_mul_unnormalizedEnergy U uminus
  have hp := vertexSq_le_width_sq_mul_unnormalizedEnergy U uplus
  have hmoment := orderedVertexMoment_pairToJoined_eq_two_vertexSq U fminus fplus hagree
  have hbond := bondDirichletSum_pairToJoined U fminus fplus hagree
  rw [orderedDirichletEnergy_joined_eq_two_bondDirichletSum, hmoment]
  change FiniteCell.Response.Grid.vertexSq U uminus.1 +
      FiniteCell.Response.Grid.vertexSq U uplus.1 ≤ _
  change bondDirichletSum U (pairToJoined U fminus fplus) =
    unnormalizedEnergy U (gradient U uminus.1) +
      unnormalizedEnergy U (gradient U uplus.1) at hbond
  rw [hbond]
  nlinarith

/-- Localized weighted-moment estimate with the exact signed source and the
native degree-eight cutoff drift.  Vanishing is required only for `η * f`. -/
theorem orderedVertexMoment_joined_cutoff_le_width_sq_source_add_drift
    (U : Rect) (f η S : JoinedVertex U → ℝ) (δ : ℝ)
    (hη : ∀ x y, 0 < joinedConductance U x y →
      (η y - η x) ^ 2 ≤ δ ^ 2)
    (hsource : ∀ x,
      -joinedWeight U x * generatorIncrement (joinedGenerator U) f x = S x)
    (hzero : JoinedZeroBoundary U (fun x => η x * f x)) :
    orderedVertexMoment (joinedWeight U) (fun x => η x * f x) ≤
      (U.m : ℝ) ^ 2 * (∑ x, S x * η x ^ 2 * f x) +
        4 * (U.m : ℝ) ^ 2 * δ ^ 2 * orderedVertexMoment (joinedWeight U) f := by
  have hp := orderedVertexMoment_joined_le_half_width_sq_mul_dirichlet
    U (fun x => η x * f x) hzero
  have hc := joinedDirichletEnergy_cutoff_le_eight U f η S δ hη hsource
  calc
    orderedVertexMoment (joinedWeight U) (fun x => η x * f x) ≤
        (U.m : ℝ) ^ 2 / 2 *
          orderedDirichletEnergy (joinedConductance U) (fun x => η x * f x) := hp
    _ ≤ (U.m : ℝ) ^ 2 / 2 *
        (2 * (∑ x, S x * η x ^ 2 * f x) +
          δ ^ 2 * 8 * orderedVertexMoment (joinedWeight U) f) := by
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (U.m : ℝ) ^ 2 * (∑ x, S x * η x ^ 2 * f x) +
        4 * (U.m : ℝ) ^ 2 * δ ^ 2 * orderedVertexMoment (joinedWeight U) f := by
      ring

/-- Shifted-power form of the localized moment estimate, in the literal
variables of the joined-cell Moser modules.  The graph source equation for the
shifted power is retained rather than identified with a different Euler source. -/
theorem orderedVertexMoment_joined_shiftPower_cutoff_le_width_sq_source_add_drift
    (U : Rect) (n : ℕ) (b : ℝ) (f η S : JoinedVertex U → ℝ) (δ : ℝ)
    (hη : ∀ x y, 0 < joinedConductance U x y →
      (η y - η x) ^ 2 ≤ δ ^ 2)
    (hsource : ∀ x,
      -joinedWeight U x * generatorIncrement (joinedGenerator U)
        (fun x => shift b (f x) ^ n) x = S x)
    (hzero : JoinedZeroBoundary U (fun x => η x * shift b (f x) ^ n)) :
    orderedVertexMoment (joinedWeight U) (fun x => η x * shift b (f x) ^ n) ≤
      (U.m : ℝ) ^ 2 * (∑ x, S x * η x ^ 2 * shift b (f x) ^ n) +
        4 * (U.m : ℝ) ^ 2 * δ ^ 2 *
          orderedVertexMoment (joinedWeight U) (fun x => shift b (f x) ^ n) := by
  exact orderedVertexMoment_joined_cutoff_le_width_sq_source_add_drift
    U (fun x => shift b (f x) ^ n) η S δ hη hsource hzero

end

end SquareIce.CellGrid.Rect
