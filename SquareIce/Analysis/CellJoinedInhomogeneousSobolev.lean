import SquareIce.Analysis.CellInhomogeneousSobolev

set_option warningAsError true

/-!
# Inhomogeneous Sobolev inequality on the joined square

Both copies are retained with their literal vertex and edge weights.
The boundary-compatible pair may have arbitrary common boundary values.
The ordered Dirichlet energy counts each unoriented bond twice.
This is the deterministic Sobolev step of paper/main.tex, Lemma
lem:cell.maximum. No zero-boundary premise is used.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open FiniteCell.Response.Grid
open FiniteCell FiniteCell.Grid
open SquareIce.CellMoserConvex

noncomputable section

/-- Exact fourth-moment identity on the two copies. -/
theorem joinedFourth_eq_sum_vertexFourth (U : Rect)
    (fminus fplus : Vertex U → ℝ) (h : BoundaryAgree U fminus fplus) :
    (∑ x : JoinedVertex U, joinedWeight U x *
        (pairToJoined U fminus fplus x) ^ 4) =
      vertexFourth U fminus + vertexFourth U fplus := by
  have hs : BoundaryAgree U (fun x => fminus x ^ 2) (fun x => fplus x ^ 2) := by
    intro x hx
    change fminus x ^ 2 = fplus x ^ 2
    rw [h x hx]
  have he : pairToJoined U (fun x => fminus x ^ 2) (fun x => fplus x ^ 2) =
      fun x => (pairToJoined U fminus fplus x) ^ 2 := by
    funext x
    cases x <;> rfl
  have hm := orderedVertexMoment_pairToJoined_eq_two_vertexSq U
    (fun x => fminus x ^ 2) (fun x => fplus x ^ 2) hs
  rw [he] at hm
  calc
    (∑ x : JoinedVertex U, joinedWeight U x *
        (pairToJoined U fminus fplus x) ^ 4) =
        orderedVertexMoment (joinedWeight U)
          (fun x => (pairToJoined U fminus fplus x) ^ 2) := by
      unfold orderedVertexMoment
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = vertexSq U (fun x => fminus x ^ 2) +
        vertexSq U (fun x => fplus x ^ 2) := hm
    _ = vertexFourth U fminus + vertexFourth U fplus := by
      unfold vertexSq vertexFourth
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro x _
        ring
      · apply Finset.sum_congr rfl
        intro x _
        ring

/-- Exact energy identity with the two actual rectangular gradients. -/
theorem joinedEnergy_eq_two_sum_cellEnergy (U : Rect)
    (fminus fplus : Vertex U → ℝ) (h : BoundaryAgree U fminus fplus) :
    orderedDirichletEnergy (joinedConductance U) (pairToJoined U fminus fplus) =
      2 * (unnormalizedEnergy U (gradient U fminus) +
        unnormalizedEnergy U (gradient U fplus)) := by
  rw [orderedDirichletEnergy_joined_eq_two_bondDirichletSum]
  congr 1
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

private lemma vertexSq_nonneg_ijs (U : Rect) (f : Vertex U → ℝ) :
    0 ≤ vertexSq U f := by
  unfold vertexSq
  apply Finset.sum_nonneg
  intro x _
  rw [mul_assoc, ← pow_two]
  exact mul_nonneg (vertexWeight_pos U x).le (sq_nonneg _)

/-- Inhomogeneous fourth-moment inequality on the actual joined graph. -/
theorem joinedFourth_le_inhomogeneous_square (U : Rect) (hU : U.m = U.n)
    (f : JoinedVertex U → ℝ) :
    (∑ x, joinedWeight U x * f x ^ 4) ≤
      2 * (U.m : ℝ)⁻¹ ^ 2 * (orderedVertexMoment (joinedWeight U) f) ^ 2 +
      16 * orderedVertexMoment (joinedWeight U) f *
        orderedDirichletEnergy (joinedConductance U) f := by
  obtain ⟨fm, fp, ha, rfl⟩ := exists_boundaryAgree_pair U f
  rw [joinedFourth_eq_sum_vertexFourth U fm fp ha,
    orderedVertexMoment_pairToJoined_eq_two_vertexSq U fm fp ha,
    joinedEnergy_eq_two_sum_cellEnergy U fm fp ha]
  have hm := vertexFourth_le_inhomogeneous_square U hU fm
  have hp := vertexFourth_le_inhomogeneous_square U hU fp
  have hAm := vertexSq_nonneg_ijs U fm
  have hAp := vertexSq_nonneg_ijs U fp
  have hEm : 0 ≤ unnormalizedEnergy U (gradient U fm) := by
    rw [unnormalizedEnergy_eq]
    exact add_nonneg (horizontalEnergy_nonneg _ _) (verticalEnergy_nonneg _ _)
  have hEp : 0 ≤ unnormalizedEnergy U (gradient U fp) := by
    rw [unnormalizedEnergy_eq]
    exact add_nonneg (horizontalEnergy_nonneg _ _) (verticalEnergy_nonneg _ _)
  have hcross : 0 ≤ 2 * (U.m : ℝ)⁻¹ ^ 2 *
      (2 * vertexSq U fm * vertexSq U fp) :=
    mul_nonneg (by positivity) (by positivity)
  have hc1 := mul_nonneg hAm hEp
  have hc2 := mul_nonneg hAp hEm
  nlinarith only [hm, hp, hcross, hc1, hc2]

/-- The fourth-moment estimate applied to a shifted half-power, with the
exact powers required for exponent doubling. -/
theorem joinedShiftPowerMoment_four_mul_le (U : Rect) (hU : U.m = U.n)
    (n : ℕ) (b : ℝ) (f : JoinedVertex U → ℝ) :
    joinedShiftPowerMoment U (4 * n) b f ≤
      2 * (U.m : ℝ)⁻¹ ^ 2 * joinedShiftPowerMoment U (2 * n) b f ^ 2 +
      16 * joinedShiftPowerMoment U (2 * n) b f *
        orderedDirichletEnergy (joinedConductance U) (fun x => shift b (f x) ^ n) := by
  have h := joinedFourth_le_inhomogeneous_square U hU (fun x => shift b (f x) ^ n)
  simpa only [orderedVertexMoment, joinedShiftPowerMoment, ← pow_mul,
    Nat.mul_comm n 4, Nat.mul_comm n 2] using h

end

end SquareIce.CellGrid.Rect
