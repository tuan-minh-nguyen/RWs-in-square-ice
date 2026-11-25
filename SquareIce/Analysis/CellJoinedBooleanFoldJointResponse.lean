/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBooleanFoldFullSource
import SquareIce.Analysis.CellJoinedBooleanFoldOptimalResponse

/-!
# Joint absorbing-field and absorption-parameter dual of the Boolean fold

A horizontally constant field can be subtracted from the source without changing
its horizontal gradient or the cumulative-fold/source-gradient dual. Unlike
the special right-boundary subtraction, a general absorbing field leaves a
computable right-boundary defect. We retain that defect exactly and optimize
the energy/source absorption parameter jointly with the choice of field.

These are finite-cell algebraic and scalar-optimization statements. They do
not construct a physical minimizing pair or a changing-cell estimate.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators

noncomputable section

/-- A source field constant on each horizontal row. -/
def joinedFoldHorizontalLift (U : Rect) (a : Fin (U.n + 1) → ℝ) :
    Vertex U → ℝ := fun x => a x.2

/-- The source after subtracting a horizontally constant absorbing field. -/
def joinedFoldAbsorbedSource (U : Rect) (s : Vertex U → ℝ)
    (a : Fin (U.n + 1) → ℝ) : Vertex U → ℝ :=
  fun x => s x - joinedFoldHorizontalLift U a x

/-- The complete right-boundary term left by a general absorbing field. -/
def joinedFoldBoundaryDefect (U : Rect) (fminus fplus : Vertex U → ℝ)
    (s : Vertex U → ℝ) (a : Fin (U.n + 1) → ℝ) : ℝ :=
  joinedFoldRightBoundaryDual U fminus fplus (joinedFoldAbsorbedSource U s a)

/-- The joint objective: horizontal energy, absorbed source norm and the exact
absolute boundary defect. -/
def joinedFoldJointAbsorption (U : Rect) (fminus fplus : Vertex U → ℝ)
    (s : Vertex U → ℝ) (a : Fin (U.n + 1) → ℝ) (ε : ℝ) : ℝ :=
  ε * joinedFoldHorizontalEnergy U fminus fplus +
    (U.m : ℝ) ^ 2 / ε *
      vertexInner U (joinedFoldAbsorbedSource U s a)
        (joinedFoldAbsorbedSource U s a) +
    2 * |joinedFoldBoundaryDefect U fminus fplus s a|

/-- After minimizing over the positive absorption parameter, the joint upper
bound for a fixed absorbing field. -/
def joinedFoldJointDualValue (U : Rect) (fminus fplus : Vertex U → ℝ)
    (s : Vertex U → ℝ) (a : Fin (U.n + 1) → ℝ) : ℝ :=
  2 * (U.m : ℝ) * Real.sqrt (joinedFoldHorizontalEnergy U fminus fplus) *
      Real.sqrt (vertexInner U (joinedFoldAbsorbedSource U s a)
        (joinedFoldAbsorbedSource U s a)) +
    2 * |joinedFoldBoundaryDefect U fminus fplus s a|

/-- The absorbing field which specializes to the previous right-boundary
correction. -/
def joinedFoldRightAbsorption (U : Rect) (s : Vertex U → ℝ) :
    Fin (U.n + 1) → ℝ := fun j => s (Fin.last U.m, j)

lemma joinedFoldAbsorbedSource_rightAbsorption (U : Rect) (s : Vertex U → ℝ) :
    joinedFoldAbsorbedSource U s (joinedFoldRightAbsorption U s) =
      fun x => s x - joinedFoldRightSource U s x := rfl

private lemma gradient_absorbedSource_h (U : Rect) (s : Vertex U → ℝ)
    (a : Fin (U.n + 1) → ℝ) (i : Fin U.m) (j : Fin (U.n + 1)) :
    gradient U (joinedFoldAbsorbedSource U s a) (Sum.inl (i, j)) =
      gradient U s (Sum.inl (i, j)) := by
  simp only [joinedFoldAbsorbedSource, joinedFoldHorizontalLift, gradient_h]
  ring

/-- Horizontal absorption leaves the cumulative-fold/source-gradient dual
unchanged. -/
theorem joinedFoldHorizontalDual_absorbedSource (U : Rect)
    (fminus fplus s : Vertex U → ℝ) (a : Fin (U.n + 1) → ℝ) :
    joinedFoldHorizontalDual U fminus fplus (joinedFoldAbsorbedSource U s a) =
      joinedFoldHorizontalDual U fminus fplus s := by
  unfold joinedFoldHorizontalDual
  simp_rw [gradient_absorbedSource_h]

/-- Exact full-source response after horizontal absorption. The first term is
the original gradient-only dual and the second is the entire remaining boundary
term, with no boundary condition imposed on the absorbed source. -/
theorem joinedFold_responseDifference_absorbedSource (U : Rect)
    (fminus fplus s : Vertex U → ℝ) (a : Fin (U.n + 1) → ℝ) :
    vertexInner U fminus (joinedFoldAbsorbedSource U s a) -
        vertexInner U fplus (joinedFoldAbsorbedSource U s a) =
      2 * (joinedFoldHorizontalDual U fminus fplus s +
        joinedFoldBoundaryDefect U fminus fplus s a) := by
  rw [joinedFold_responseDifference_eq_horizontalDual_add_rightBoundary,
    joinedFoldHorizontalDual_absorbedSource]
  rfl

/-- The original gradient-only dual is the absorbed response minus the exact
boundary defect. -/
theorem two_mul_joinedFoldHorizontalDual_eq_absorbed_response_sub_boundary
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (a : Fin (U.n + 1) → ℝ) :
    2 * joinedFoldHorizontalDual U fminus fplus s =
      (vertexInner U fminus (joinedFoldAbsorbedSource U s a) -
        vertexInner U fplus (joinedFoldAbsorbedSource U s a)) -
      2 * joinedFoldBoundaryDefect U fminus fplus s a := by
  rw [joinedFold_responseDifference_absorbedSource]
  ring

/-- The joint primal/dual estimate. The two absorption summands are exactly
those of the vertical-corrected response theorem, while the last summand is the
boundary defect of the selected absorbing field. -/
theorem abs_two_mul_joinedFoldHorizontalDual_le_jointAbsorption
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (a : Fin (U.n + 1) → ℝ) (h : BoundaryAgree U fminus fplus)
    {ε : ℝ} (hε : 0 < ε) :
    |2 * joinedFoldHorizontalDual U fminus fplus s| ≤
      joinedFoldJointAbsorption U fminus fplus s a ε := by
  rw [two_mul_joinedFoldHorizontalDual_eq_absorbed_response_sub_boundary]
  have hresponse := abs_joinedFold_responseDifference_le_scaled_horizontalEnergy_add_source
    U fminus fplus (joinedFoldAbsorbedSource U s a) h hε
  calc
    |(vertexInner U fminus (joinedFoldAbsorbedSource U s a) -
          vertexInner U fplus (joinedFoldAbsorbedSource U s a)) -
        2 * joinedFoldBoundaryDefect U fminus fplus s a| ≤
      |vertexInner U fminus (joinedFoldAbsorbedSource U s a) -
          vertexInner U fplus (joinedFoldAbsorbedSource U s a)| +
        |2 * joinedFoldBoundaryDefect U fminus fplus s a| := abs_sub _ _
    _ ≤ (ε * joinedFoldHorizontalEnergy U fminus fplus +
          (U.m : ℝ) ^ 2 / ε *
            vertexInner U (joinedFoldAbsorbedSource U s a)
              (joinedFoldAbsorbedSource U s a)) +
        |2 * joinedFoldBoundaryDefect U fminus fplus s a| :=
      add_le_add hresponse (le_refl _)
    _ = joinedFoldJointAbsorption U fminus fplus s a ε := by
      unfold joinedFoldJointAbsorption
      norm_num [abs_mul]

/-- At the previously used right-boundary absorption the new defect vanishes. -/
theorem joinedFoldBoundaryDefect_rightAbsorption (U : Rect)
    (fminus fplus s : Vertex U → ℝ) :
    joinedFoldBoundaryDefect U fminus fplus s (joinedFoldRightAbsorption U s) = 0 := by
  unfold joinedFoldBoundaryDefect joinedFoldRightBoundaryDual
  simp [joinedFoldAbsorbedSource, joinedFoldHorizontalLift,
    joinedFoldRightAbsorption]

/-- Positive-regime evaluation of the joint objective at its unique critical
absorption parameter. -/
theorem joinedFold_optimal_jointAbsorption_value (U : Rect)
    (fminus fplus s : Vertex U → ℝ) (a : Fin (U.n + 1) → ℝ)
    (hE : 0 < joinedFoldHorizontalEnergy U fminus fplus)
    (hS : 0 < vertexInner U (joinedFoldAbsorbedSource U s a)
      (joinedFoldAbsorbedSource U s a)) :
    joinedFoldJointAbsorption U fminus fplus s a
        (joinedFoldOptimalEpsilon U fminus fplus (joinedFoldAbsorbedSource U s a)) =
      joinedFoldJointDualValue U fminus fplus s a := by
  unfold joinedFoldJointAbsorption joinedFoldJointDualValue
  rw [joinedFold_optimal_absorption_value U fminus fplus
    (joinedFoldAbsorbedSource U s a) hE hS]
  rfl

/-- The square-root value is the global minimum over positive absorption
parameters, including when energy or source norm is zero. -/
theorem joinedFold_jointDualValue_le_jointAbsorption (U : Rect)
    (fminus fplus s : Vertex U → ℝ) (a : Fin (U.n + 1) → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    joinedFoldJointDualValue U fminus fplus s a ≤
      joinedFoldJointAbsorption U fminus fplus s a ε := by
  have hmin := joinedFold_optimal_absorption_le U fminus fplus
    (joinedFoldAbsorbedSource U s a) hε
  unfold joinedFoldJointDualValue joinedFoldJointAbsorption
  unfold joinedFoldOptimalDualValue at hmin
  linarith

/-- The optimized joint estimate for a fixed absorbing field. -/
theorem abs_two_mul_joinedFoldHorizontalDual_le_jointDualValue
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (a : Fin (U.n + 1) → ℝ) (h : BoundaryAgree U fminus fplus)
    (hE : 0 < joinedFoldHorizontalEnergy U fminus fplus)
    (hS : 0 < vertexInner U (joinedFoldAbsorbedSource U s a)
      (joinedFoldAbsorbedSource U s a)) :
    |2 * joinedFoldHorizontalDual U fminus fplus s| ≤
      joinedFoldJointDualValue U fminus fplus s a := by
  have hbound := abs_two_mul_joinedFoldHorizontalDual_le_jointAbsorption
    U fminus fplus s a h (joinedFoldOptimalEpsilon_pos U fminus fplus
      (joinedFoldAbsorbedSource U s a) hE hS)
  rwa [joinedFold_optimal_jointAbsorption_value U fminus fplus s a hE hS] at hbound

/-- In the positive regime, equality at the critical joint value characterizes
the absorption parameter exactly. -/
theorem joinedFold_jointAbsorption_eq_optimal_iff (U : Rect)
    (fminus fplus s : Vertex U → ℝ) (a : Fin (U.n + 1) → ℝ)
    (hE : 0 < joinedFoldHorizontalEnergy U fminus fplus)
    (hS : 0 < vertexInner U (joinedFoldAbsorbedSource U s a)
      (joinedFoldAbsorbedSource U s a)) {ε : ℝ} (hε : 0 < ε) :
    joinedFoldJointAbsorption U fminus fplus s a ε =
        joinedFoldJointDualValue U fminus fplus s a ↔
      ε = joinedFoldOptimalEpsilon U fminus fplus
        (joinedFoldAbsorbedSource U s a) := by
  have heq := joinedFold_absorption_eq_optimal_iff U fminus fplus
    (joinedFoldAbsorbedSource U s a) hE hS hε
  unfold joinedFoldJointAbsorption joinedFoldJointDualValue
  unfold joinedFoldOptimalDualValue at heq
  constructor
  · intro hval
    apply heq.mp
    linarith
  · intro hepsilon
    have hbase := heq.mpr hepsilon
    linarith

/-- If absorbed source norm vanishes but horizontal energy is positive, no
positive absorption parameter minimizes the joint objective. -/
theorem joinedFold_no_positive_jointAbsorption_minimizer_of_sourceNorm_zero
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (a : Fin (U.n + 1) → ℝ)
    (hE : 0 < joinedFoldHorizontalEnergy U fminus fplus)
    (hS : vertexInner U (joinedFoldAbsorbedSource U s a)
      (joinedFoldAbsorbedSource U s a) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      joinedFoldJointAbsorption U fminus fplus s a δ <
        joinedFoldJointAbsorption U fminus fplus s a ε := by
  obtain ⟨δ, hδ, hlt⟩ :=
    joinedFold_no_positive_absorption_minimizer_of_sourceNorm_zero
      U fminus fplus (joinedFoldAbsorbedSource U s a) hE hS hε
  refine ⟨δ, hδ, ?_⟩
  unfold joinedFoldJointAbsorption
  linarith

/-- If horizontal energy vanishes but absorbed source norm is positive, no
positive absorption parameter minimizes the joint objective. -/
theorem joinedFold_no_positive_jointAbsorption_minimizer_of_horizontalEnergy_zero
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (a : Fin (U.n + 1) → ℝ)
    (hE : joinedFoldHorizontalEnergy U fminus fplus = 0)
    (hS : 0 < vertexInner U (joinedFoldAbsorbedSource U s a)
      (joinedFoldAbsorbedSource U s a)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      joinedFoldJointAbsorption U fminus fplus s a δ <
        joinedFoldJointAbsorption U fminus fplus s a ε := by
  obtain ⟨δ, hδ, hlt⟩ :=
    joinedFold_no_positive_absorption_minimizer_of_horizontalEnergy_zero
      U fminus fplus (joinedFoldAbsorbedSource U s a) hE hS hε
  refine ⟨δ, hδ, ?_⟩
  unfold joinedFoldJointAbsorption
  linarith

/-- If both energy and absorbed source norm vanish, every positive parameter
has exactly the boundary-defect value; no unique critical parameter exists. -/
theorem joinedFold_jointAbsorption_eq_boundary_of_both_zero
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (a : Fin (U.n + 1) → ℝ)
    (hE : joinedFoldHorizontalEnergy U fminus fplus = 0)
    (hS : vertexInner U (joinedFoldAbsorbedSource U s a)
      (joinedFoldAbsorbedSource U s a) = 0) (ε : ℝ) :
    joinedFoldJointAbsorption U fminus fplus s a ε =
      2 * |joinedFoldBoundaryDefect U fminus fplus s a| := by
  unfold joinedFoldJointAbsorption
  rw [joinedFold_absorption_eq_zero_of_both_zero U fminus fplus
    (joinedFoldAbsorbedSource U s a) hE hS ε]
  ring

/-- A minimizing absorbing field turns the fixed-field optimized estimate into
a joint field/parameter criterion. -/
theorem abs_two_mul_joinedFoldHorizontalDual_le_of_isMin_jointDualValue
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (a : Fin (U.n + 1) → ℝ) (h : BoundaryAgree U fminus fplus)
    (hE : 0 < joinedFoldHorizontalEnergy U fminus fplus)
    (hS : 0 < vertexInner U (joinedFoldAbsorbedSource U s a)
      (joinedFoldAbsorbedSource U s a))
    (hmin : ∀ b : Fin (U.n + 1) → ℝ,
      joinedFoldJointDualValue U fminus fplus s a ≤
        joinedFoldJointDualValue U fminus fplus s b)
    (b : Fin (U.n + 1) → ℝ) :
    |2 * joinedFoldHorizontalDual U fminus fplus s| ≤
      joinedFoldJointDualValue U fminus fplus s b :=
  (abs_two_mul_joinedFoldHorizontalDual_le_jointDualValue
    U fminus fplus s a h hE hS).trans (hmin b)

end

end SquareIce.CellGrid.Rect
