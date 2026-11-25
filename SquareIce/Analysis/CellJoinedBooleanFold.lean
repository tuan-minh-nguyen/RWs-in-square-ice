/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBoundaryResidualRecursion

/-!
# Boolean folding on the boundary-identified weighted cell

A boundary-compatible pair has the orthogonal decomposition
`fminus = A + D` and `fplus = A - D`, where `A` is its Boolean-copy mean and
`D` its half-difference. The half-difference vanishes on the common boundary,
but the mean retains completely arbitrary common boundary data.

We prove the exact weighted second-moment and Dirichlet-energy splittings for
this decomposition on the literal joined cell. The native horizontal-path
Poincare inequality on `D` then gives an arbitrary-boundary estimate with the
symmetric fold moment as its only residual. Both a sharper antisymmetric-
energy form and a normalized full joined-energy form are proved. No boundary
value is set to zero, and no source, minimizing-pair, changing-cell or
Moser-iteration hypothesis is introduced.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators

noncomputable section

/-- The symmetric component of a boundary-compatible Boolean pair. -/
def joinedFoldMean (U : Rect) (fminus fplus : Vertex U → ℝ) (x : Vertex U) : ℝ :=
  (fminus x + fplus x) / 2

/-- The antisymmetric half-difference of a Boolean pair. -/
def joinedFoldDifference (U : Rect) (fminus fplus : Vertex U → ℝ) (x : Vertex U) : ℝ :=
  (fminus x - fplus x) / 2

/-- The full joined second moment divided by its literal total mass `2 * area U`. -/
def joinedNormalizedVertexMoment (U : Rect) (f : JoinedVertex U → ℝ) : ℝ :=
  (2 * area U)⁻¹ * orderedVertexMoment (joinedWeight U) f

/-- The ordered joined Dirichlet energy divided by the same total mass. -/
def joinedNormalizedDirichletEnergy (U : Rect) (f : JoinedVertex U → ℝ) : ℝ :=
  (2 * area U)⁻¹ * orderedDirichletEnergy (joinedConductance U) f

lemma joinedFoldMean_add_difference (fminus fplus : Vertex U → ℝ) :
    (fun x => joinedFoldMean U fminus fplus x +
      joinedFoldDifference U fminus fplus x) = fminus := by
  funext x
  unfold joinedFoldMean joinedFoldDifference
  ring

lemma joinedFoldMean_sub_difference (fminus fplus : Vertex U → ℝ) :
    (fun x => joinedFoldMean U fminus fplus x -
      joinedFoldDifference U fminus fplus x) = fplus := by
  funext x
  unfold joinedFoldMean joinedFoldDifference
  ring

/-- Boundary agreement is exactly what makes the antisymmetric component a
zero-boundary test function; the symmetric component is not restricted. -/
theorem joinedFoldDifference_boundary (U : Rect)
    (fminus fplus : Vertex U → ℝ) (h : BoundaryAgree U fminus fplus)
    (x : Vertex U) (hx : onBoundary U x) :
    joinedFoldDifference U fminus fplus x = 0 := by
  unfold joinedFoldDifference
  rw [h x hx]
  ring

/-- Exact orthogonal moment splitting on one original weighted cell. -/
theorem vertexSq_pair_eq_two_foldMoment_add_two_differenceMoment
    (U : Rect) (fminus fplus : Vertex U → ℝ) :
    FiniteCell.Response.Grid.vertexSq U fminus +
        FiniteCell.Response.Grid.vertexSq U fplus =
      2 * FiniteCell.Response.Grid.vertexSq U
          (joinedFoldMean U fminus fplus) +
        2 * FiniteCell.Response.Grid.vertexSq U
          (joinedFoldDifference U fminus fplus) := by
  unfold FiniteCell.Response.Grid.vertexSq joinedFoldMean joinedFoldDifference
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Exact orthogonal Dirichlet-energy splitting on every original positive
bond, including each `1/2` transverse endpoint weight. -/
theorem unnormalizedEnergy_pair_eq_two_foldEnergy_add_two_differenceEnergy
    (U : Rect) (fminus fplus : Vertex U → ℝ) :
    unnormalizedEnergy U (gradient U fminus) +
        unnormalizedEnergy U (gradient U fplus) =
      2 * unnormalizedEnergy U (gradient U (joinedFoldMean U fminus fplus)) +
        2 * unnormalizedEnergy U (gradient U (joinedFoldDifference U fminus fplus)) := by
  unfold unnormalizedEnergy joinedFoldMean joinedFoldDifference
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases e with
  | inl e => simp only [gradient_h]; ring
  | inr e => simp only [gradient_v]; ring

private lemma bondDirichletSum_pairToJoined_booleanFold
    (U : Rect) (fminus fplus : Vertex U → ℝ) (h : BoundaryAgree U fminus fplus) :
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

/-- The joined ordered energy is twice the two original-copy energies. This
keeps duplicated boundary bonds and identified boundary vertices exact. -/
theorem orderedDirichletEnergy_pairToJoined_eq_two_copyEnergy
    (U : Rect) (fminus fplus : Vertex U → ℝ) (h : BoundaryAgree U fminus fplus) :
    orderedDirichletEnergy (joinedConductance U) (pairToJoined U fminus fplus) =
      2 * (unnormalizedEnergy U (gradient U fminus) +
        unnormalizedEnergy U (gradient U fplus)) := by
  rw [orderedDirichletEnergy_joined_eq_two_bondDirichletSum,
    bondDirichletSum_pairToJoined_booleanFold U fminus fplus h]

/-- Exact joined-energy fold splitting. Both terms on the right are retained. -/
theorem orderedDirichletEnergy_pairToJoined_eq_foldEnergy
    (U : Rect) (fminus fplus : Vertex U → ℝ) (h : BoundaryAgree U fminus fplus) :
    orderedDirichletEnergy (joinedConductance U) (pairToJoined U fminus fplus) =
      4 * unnormalizedEnergy U (gradient U (joinedFoldMean U fminus fplus)) +
        4 * unnormalizedEnergy U (gradient U (joinedFoldDifference U fminus fplus)) := by
  rw [orderedDirichletEnergy_pairToJoined_eq_two_copyEnergy U fminus fplus h,
    unnormalizedEnergy_pair_eq_two_foldEnergy_add_two_differenceEnergy]
  ring

/-- Exact joined-moment fold splitting, including doubled boundary mass. -/
theorem orderedVertexMoment_pairToJoined_eq_foldMoment
    (U : Rect) (fminus fplus : Vertex U → ℝ) (h : BoundaryAgree U fminus fplus) :
    orderedVertexMoment (joinedWeight U) (pairToJoined U fminus fplus) =
      2 * FiniteCell.Response.Grid.vertexSq U
          (joinedFoldMean U fminus fplus) +
        2 * FiniteCell.Response.Grid.vertexSq U
          (joinedFoldDifference U fminus fplus) := by
  rw [orderedVertexMoment_pairToJoined_eq_two_vertexSq U fminus fplus h,
    vertexSq_pair_eq_two_foldMoment_add_two_differenceMoment]

/-- The antisymmetric component obeys the native zero-boundary Poincare
inequality even though the pair itself has arbitrary common boundary data. -/
theorem joinedFoldDifference_vertexSq_le_width_sq_energy
    (U : Rect) (fminus fplus : Vertex U → ℝ) (h : BoundaryAgree U fminus fplus) :
    FiniteCell.Response.Grid.vertexSq U (joinedFoldDifference U fminus fplus) ≤
      (U.m : ℝ) ^ 2 *
        unnormalizedEnergy U (gradient U (joinedFoldDifference U fminus fplus)) := by
  let d : dirichlet U := ⟨joinedFoldDifference U fminus fplus,
    joinedFoldDifference_boundary U fminus fplus h⟩
  have hp := FiniteCell.Response.Grid.vertexSq_dirichlet_le_horizontal U d
  have hv := verticalEnergy_nonneg U (gradient U d.1)
  have hm : 0 ≤ (U.m : ℝ) ^ 2 := sq_nonneg _
  rw [unnormalizedEnergy_eq]
  change FiniteCell.Response.Grid.vertexSq U d.1 ≤ _ at hp
  change FiniteCell.Response.Grid.vertexSq U d.1 ≤ _
  exact hp.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv) hm)

/-- Sharp arbitrary-boundary Boolean-fold estimate. Only the symmetric fold
moment and the antisymmetric Dirichlet energy occur; no source equation is
needed and the common boundary value is retained in the fold mean. -/
theorem orderedVertexMoment_pairToJoined_le_two_foldMoment_add_two_width_sq_differenceEnergy
    (U : Rect) (fminus fplus : Vertex U → ℝ) (h : BoundaryAgree U fminus fplus) :
    orderedVertexMoment (joinedWeight U) (pairToJoined U fminus fplus) ≤
      2 * FiniteCell.Response.Grid.vertexSq U
          (joinedFoldMean U fminus fplus) +
        2 * (U.m : ℝ) ^ 2 *
          unnormalizedEnergy U (gradient U (joinedFoldDifference U fminus fplus)) := by
  have hp := joinedFoldDifference_vertexSq_le_width_sq_energy U fminus fplus h
  rw [orderedVertexMoment_pairToJoined_eq_foldMoment U fminus fplus h]
  nlinarith

/-- Full joined-energy version of the arbitrary-boundary fold estimate. The
constant `m^2 / 2` is exact for the ordered-energy normalization. -/
theorem orderedVertexMoment_pairToJoined_le_two_foldMoment_add_half_width_sq_dirichlet
    (U : Rect) (fminus fplus : Vertex U → ℝ) (h : BoundaryAgree U fminus fplus) :
    orderedVertexMoment (joinedWeight U) (pairToJoined U fminus fplus) ≤
      2 * FiniteCell.Response.Grid.vertexSq U
          (joinedFoldMean U fminus fplus) +
        (U.m : ℝ) ^ 2 / 2 *
          orderedDirichletEnergy (joinedConductance U) (pairToJoined U fminus fplus) := by
  have hp := orderedVertexMoment_pairToJoined_le_two_foldMoment_add_two_width_sq_differenceEnergy
    U fminus fplus h
  rw [orderedDirichletEnergy_pairToJoined_eq_foldEnergy U fminus fplus h]
  have hmean : 0 ≤ unnormalizedEnergy U
      (gradient U (joinedFoldMean U fminus fplus)) := by
    rw [unnormalizedEnergy_eq]
    exact add_nonneg (horizontalEnergy_nonneg _ _) (verticalEnergy_nonneg _ _)
  have hm := mul_nonneg (sq_nonneg (U.m : ℝ)) hmean
  nlinarith

/-- Normalized-L2 form. The left side uses total joined mass `2 * area U`;
the residual `vertexInner U A A` is the original-cell normalized squared norm
of the arbitrary-boundary symmetric fold. -/
theorem joinedNormalizedVertexMoment_pairToJoined_le_fold_norm_add_half_width_sq_energy
    (U : Rect) (fminus fplus : Vertex U → ℝ) (h : BoundaryAgree U fminus fplus) :
    joinedNormalizedVertexMoment U (pairToJoined U fminus fplus) ≤
      vertexInner U (joinedFoldMean U fminus fplus)
        (joinedFoldMean U fminus fplus) +
        (U.m : ℝ) ^ 2 / 2 *
          joinedNormalizedDirichletEnergy U (pairToJoined U fminus fplus) := by
  have hp := orderedVertexMoment_pairToJoined_le_two_foldMoment_add_half_width_sq_dirichlet
    U fminus fplus h
  have hq : 0 ≤ (2 * area U)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (by norm_num) (area_pos U).le)
  have hmul := mul_le_mul_of_nonneg_left hp hq
  have harea : area U ≠ 0 := area_ne_zero U
  unfold joinedNormalizedVertexMoment joinedNormalizedDirichletEnergy vertexInner
  calc
    (2 * area U)⁻¹ * orderedVertexMoment (joinedWeight U)
        (pairToJoined U fminus fplus) ≤
      (2 * area U)⁻¹ *
        (2 * FiniteCell.Response.Grid.vertexSq U
            (joinedFoldMean U fminus fplus) +
          (U.m : ℝ) ^ 2 / 2 *
            orderedDirichletEnergy (joinedConductance U)
              (pairToJoined U fminus fplus)) := hmul
    _ = (area U)⁻¹ * FiniteCell.Response.Grid.vertexSq U
          (joinedFoldMean U fminus fplus) +
        (U.m : ℝ) ^ 2 / 2 *
          ((2 * area U)⁻¹ * orderedDirichletEnergy (joinedConductance U)
            (pairToJoined U fminus fplus)) := by
      field_simp

end

end SquareIce.CellGrid.Rect
