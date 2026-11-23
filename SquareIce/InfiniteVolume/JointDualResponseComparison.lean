import SquareIce.InfiniteVolume.JointOffsetDissipative

/-!
# Exact dual residuals and response comparison on the joint space

For a dissipative/skew pair, let `x` solve `P.minus lambda x = V`, let
`d = u - x`, and put `r = P.minus lambda u - V`.  The exact identity

`hMinusEnergy r = hEnergy d + hMinusEnergy (A d)`

is the defect form of the familiar residual inequality.  We prove it for
an arbitrary pair and specialize it to the actual environment/offset
generator.  We then compare the genuine joint massive resolvent response
with the unprojected tiled-cell energy, using the exact primal and dual
budgets and optimizing the Young parameter.  No residual decomposition or
small-mass estimate is assumed.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
variable (P : DissipativeSkewPair E)

noncomputable section

local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

/-- Exact dual residual identity.  The second summand is precisely the gap
in `hEnergy_approximation_le_hMinusEnergy`. -/
theorem hMinusEnergy_residual_eq {lambda : ℝ} (hlambda : 0 < lambda)
    (V u : E) :
    P.hMinusEnergy hlambda (P.minus lambda u - V) =
      P.hEnergy lambda (u - (P.minusEquiv hlambda).symm V) +
        P.hMinusEnergy hlambda
          (P.A (u - (P.minusEquiv hlambda).symm V)) := by
  let d := u - (P.minusEquiv hlambda).symm V
  let r := P.minus lambda u - V
  change P.hMinusEnergy hlambda r = P.hEnergy lambda d +
    P.hMinusEnergy hlambda (P.A d)
  have hx : P.minus lambda ((P.minusEquiv hlambda).symm V) = V :=
    P.minus_apply_inverse hlambda V
  have hr : P.minus lambda d = r := by
    dsimp [d, r]
    rw [map_sub, hx]
  have hEd : P.hEnergy lambda d = re ⟪r, d⟫_ℂ := by
    rw [← hr]
    simp only [hEnergy, minus, sub_apply, inner_sub_left, map_sub,
      P.re_inner_A_self, sub_zero]
  let y := (P.hEquiv hlambda).symm (P.A d)
  have hy : P.H lambda y = P.A d := P.H_apply_inverse hlambda (P.A d)
  have hgap : d - (P.hEquiv hlambda).symm r = y := by
    apply (P.H_bijective hlambda).1
    rw [map_sub, P.H_apply_inverse, hy]
    change P.H lambda d - r = P.A d
    rw [← hr]
    simp only [minus, sub_apply]
    abel
  have hobj := P.hDualObjective_eq hlambda r d
  rw [hDualObjective, ← hEd, hgap] at hobj
  have hyenergy : P.hEnergy lambda y = P.hMinusEnergy hlambda (P.A d) := by
    symm
    exact P.hMinusEnergy_eq_hEnergy_inverse hlambda (P.A d)
  rw [← hyenergy]
  linarith

/-- The residual identity immediately gives the error norm, with its exact
nonnegative skew defect still visible in the preceding theorem. -/
theorem hEnergy_error_le_hMinusEnergy_residual {lambda : ℝ}
    (hlambda : 0 < lambda) (V u : E) :
    P.hEnergy lambda (u - (P.minusEquiv hlambda).symm V) ≤
      P.hMinusEnergy hlambda (P.minus lambda u - V) := by
  rw [P.hMinusEnergy_residual_eq hlambda]
  exact le_add_of_nonneg_right (P.hMinusEnergy_nonneg hlambda _)

/-- Factor-two response perturbation with the exact, rather than estimated,
primal and dual budgets. -/
theorem abs_two_resolventQuadratic_sub_cell_le {lambda epsilon : ℝ}
    (hlambda : 0 < lambda) (hepsilon : 0 < epsilon) (V u : E) (a e : ℝ)
    (hcell : |2 * P.hEnergy lambda u - a| ≤ e) :
    |2 * P.resolventQuadratic hlambda V - a| ≤
      e + epsilon * (2 * P.hEnergy lambda u) +
        (1 + epsilon⁻¹) *
          (2 * P.hMinusEnergy hlambda (P.minus lambda u - V)) := by
  have hres := P.abs_hEnergy_sub_response_le hlambda hepsilon V u
  have hmul := mul_le_mul_of_nonneg_left hres (show (0 : ℝ) ≤ 2 by norm_num)
  have hres2 : |2 * P.hEnergy lambda u - 2 * P.resolventQuadratic hlambda V| ≤
      epsilon * (2 * P.hEnergy lambda u) +
        (1 + epsilon⁻¹) *
          (2 * P.hMinusEnergy hlambda (P.minus lambda u - V)) := by
    calc
      |2 * P.hEnergy lambda u - 2 * P.resolventQuadratic hlambda V| =
          2 * |P.hEnergy lambda u - P.resolventQuadratic hlambda V| := by
        rw [← mul_sub, abs_mul]
        norm_num
      _ ≤ 2 * (epsilon * P.hEnergy lambda u + (1 + epsilon⁻¹) *
          P.hMinusEnergy hlambda (P.minus lambda u - V)) := hmul
      _ = _ := by ring
  calc
    |2 * P.resolventQuadratic hlambda V - a| =
        |(2 * P.hEnergy lambda u - a) -
          (2 * P.hEnergy lambda u - 2 * P.resolventQuadratic hlambda V)| := by
      congr 1
      ring
    _ ≤ |2 * P.hEnergy lambda u - a| +
        |2 * P.hEnergy lambda u - 2 * P.resolventQuadratic hlambda V| :=
      abs_sub _ _
    _ ≤ _ := add_le_add hcell hres2
    _ = _ := by ring


/-- Positive mass makes the primal energy definite. -/
theorem eq_zero_of_hEnergy_eq_zero {lambda : ℝ} (hlambda : 0 < lambda)
    {u : E} (hu : P.hEnergy lambda u = 0) : u = 0 := by
  have hlower := P.hEnergy_lower lambda u
  change lambda * ‖u‖ ^ 2 ≤ P.hEnergy lambda u at hlower
  rw [hu] at hlower
  have hnonneg : 0 ≤ lambda * ‖u‖ ^ 2 :=
    mul_nonneg hlambda.le (sq_nonneg ‖u‖)
  have hprod : lambda * ‖u‖ ^ 2 = 0 := le_antisymm hlower hnonneg
  have hsq : ‖u‖ ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_left hlambda.ne'
  have hnorm : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
  exact norm_eq_zero.mp hnorm

/-- Optimized factor-two response comparison using the exact primal and dual
budgets.  Unlike the usual square-root gate, this includes the degenerate
cases of zero primal energy and zero dual residual. -/
theorem abs_two_resolventQuadratic_sub_cell_le_sqrt {lambda : ℝ}
    (hlambda : 0 < lambda) (V u : E) (a e : ℝ)
    (hcell : |2 * P.hEnergy lambda u - a| ≤ e) :
    |2 * P.resolventQuadratic hlambda V - a| ≤
      e + 2 * Real.sqrt ((2 * P.hEnergy lambda u) *
        (2 * P.hMinusEnergy hlambda (P.minus lambda u - V))) +
        2 * P.hMinusEnergy hlambda (P.minus lambda u - V) := by
  let M := 2 * P.hEnergy lambda u
  let Delta := 2 * P.hMinusEnergy hlambda (P.minus lambda u - V)
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (P.hEnergy_nonneg hlambda.le u)
  have hDelta : 0 ≤ Delta :=
    mul_nonneg (by norm_num) (P.hMinusEnergy_nonneg hlambda _)
  change |2 * P.resolventQuadratic hlambda V - a| ≤
    e + 2 * Real.sqrt (M * Delta) + Delta
  by_cases hMzero : M = 0
  · have hEu : P.hEnergy lambda u = 0 := by
      dsimp [M] at hMzero
      linarith
    have hu : u = 0 := P.eq_zero_of_hEnergy_eq_zero hlambda hEu
    have hr : P.minus lambda u - V = -V := by rw [hu]; simp
    have hRle : P.resolventQuadratic hlambda V ≤
        P.hMinusEnergy hlambda (P.minus lambda u - V) := by
      rw [hr]
      simpa [hMinusEnergy] using P.resolventQuadratic_le_hMinusEnergy hlambda V
    have hRnonneg := P.resolventQuadratic_nonneg hlambda V
    have hcell0 : |0 - a| ≤ e := by
      rw [hEu] at hcell
      simpa using hcell
    have hRscaled : 2 * P.resolventQuadratic hlambda V ≤ Delta := by
      dsimp [Delta]
      exact mul_le_mul_of_nonneg_left hRle (by norm_num)
    have hfinal : |2 * P.resolventQuadratic hlambda V - a| ≤ e + Delta := by
      calc
        |2 * P.resolventQuadratic hlambda V - a| =
            |(0 - a) + (2 * P.resolventQuadratic hlambda V - 0)| := by
          congr 1
          ring
        _ ≤ |0 - a| + |2 * P.resolventQuadratic hlambda V - 0| := abs_add_le _ _
        _ ≤ e + Delta := by
          rw [sub_zero, abs_of_nonneg (mul_nonneg (by norm_num) hRnonneg)]
          linarith
    simpa [hMzero] using hfinal
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hMzero)
    by_cases hDeltazero : Delta = 0
    · have hrzero : P.hMinusEnergy hlambda (P.minus lambda u - V) = 0 := by
        dsimp [Delta] at hDeltazero
        linarith
      have hid := P.hMinusEnergy_residual_eq hlambda V u
      rw [hrzero] at hid
      have herror0 : P.hEnergy lambda
          (u - (P.minusEquiv hlambda).symm V) = 0 := by
        have hgap := P.hMinusEnergy_nonneg hlambda
          (P.A (u - (P.minusEquiv hlambda).symm V))
        have herr := P.hEnergy_nonneg hlambda.le
          (u - (P.minusEquiv hlambda).symm V)
        change 0 ≤ P.hEnergy lambda (u - (P.minusEquiv hlambda).symm V) at herr
        linarith
      have hd : u - (P.minusEquiv hlambda).symm V = 0 :=
        P.eq_zero_of_hEnergy_eq_zero hlambda herror0
      have hresp : P.resolventQuadratic hlambda V = P.hEnergy lambda u := by
        calc
          P.resolventQuadratic hlambda V =
              P.hEnergy lambda ((P.minusEquiv hlambda).symm V) :=
            P.resolventQuadratic_eq_hEnergy hlambda V
          _ = P.hEnergy lambda u := by rw [← sub_eq_zero.mp hd]
      rw [hresp]
      simpa [hDeltazero] using hcell
    · have hDeltapos : 0 < Delta := lt_of_le_of_ne hDelta (Ne.symm hDeltazero)
      let t : ℝ := Real.sqrt (M * Delta)
      have ht : 0 < t := Real.sqrt_pos.mpr (mul_pos hMpos hDeltapos)
      have ht_sq : t ^ 2 = M * Delta :=
        Real.sq_sqrt (mul_nonneg hMpos.le hDeltapos.le)
      let epsilon : ℝ := t / M
      have hepsilon : 0 < epsilon := div_pos ht hMpos
      have hepsilonM : epsilon * M = t := by
        dsimp [epsilon]
        field_simp
      have hepsilon_inv : epsilon⁻¹ * Delta = t := by
        dsimp [epsilon]
        rw [inv_div]
        calc
          M / t * Delta = (M * Delta) / t := by ring
          _ = t := by rw [← ht_sq]; field_simp
      have hlast : (1 + epsilon⁻¹) * Delta = Delta + t := by
        rw [add_mul, one_mul, hepsilon_inv]
      have h := P.abs_two_resolventQuadratic_sub_cell_le hlambda hepsilon
        V u a e hcell
      change |2 * P.resolventQuadratic hlambda V - a| ≤
        e + epsilon * M + (1 + epsilon⁻¹) * Delta at h
      rw [hepsilonM, hlast] at h
      calc
        |2 * P.resolventQuadratic hlambda V - a| ≤ e + t + (Delta + t) := h
        _ = e + 2 * Real.sqrt (M * Delta) + Delta := by
          dsimp [t]
          ring

end
end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis
open SquareIce.InfiniteVolume.StationaryModel

noncomputable section

/-- Massive response of the actual unprojected joint generator, with only
its symmetric coefficient scaled. -/
noncomputable def jointScaledMassiveResponse (D : StationaryModel) (U : Rect)
    {ν : ℝ} (hν : 0 ≤ ν) {lambda : ℝ} (hlambda : 0 < lambda)
    (V : Lp ℂ 2 (jointLaw D U)) : ℝ :=
  2 * ((jointDissipativeSkewPair D U).scaleSymmetric ν hν).resolventQuadratic
    hlambda V

/-- The exact residual defect identity on the actual environment/offset
space. -/
theorem jointScaled_hMinusEnergy_residual_eq (D : StationaryModel) (U : Rect)
    {ν : ℝ} (hν : 0 ≤ ν) {lambda : ℝ} (hlambda : 0 < lambda)
    (V u : Lp ℂ 2 (jointLaw D U)) :
    let P := (jointDissipativeSkewPair D U).scaleSymmetric ν hν
    P.hMinusEnergy hlambda (P.minus lambda u - V) =
      P.hEnergy lambda (u - (P.minusEquiv hlambda).symm V) +
        P.hMinusEnergy hlambda
          (P.A (u - (P.minusEquiv hlambda).symm V)) := by
  exact ((jointDissipativeSkewPair D U).scaleSymmetric ν hν).hMinusEnergy_residual_eq
    hlambda V u


/-- **Optimized response/cell comparison on the actual joint space.**  The
cell error is exactly the accepted source-cell/Poincare error.  The other two
terms use the exact primal trial budget and the exact joint dual residual
`P.minus lambda u - V`; in particular no omitted stream or omitted moment is
set to zero and no small-mass estimate is assumed. -/
theorem abs_jointScaledMassiveResponse_sub_celiso_le_sqrt
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ} (hνs : ν ≤ s) (hd : 0 ≤ d)
    (hd1 : d ≤ 1) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2)
    (V : Lp ℂ 2 (jointLaw D U)) :
    let P := (jointDissipativeSkewPair D U).scaleSymmetric ν hν.le
    let u := augmentedTiledTrial D G U ν hν (FiniteCell.pair p (s • p))
    let e := 2 * lambda * (U.m : ℝ) ^ 2 *
      (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
        ∂jointLaw D U) + s * Real.sqrt d
    |jointScaledMassiveResponse D U hν.le hlambda V - (s - ν)| ≤
      e + 2 * Real.sqrt ((2 * P.hEnergy lambda u) *
        (2 * P.hMinusEnergy hlambda (P.minus lambda u - V))) +
        2 * P.hMinusEnergy hlambda (P.minus lambda u - V) := by
  dsimp only
  unfold jointScaledMassiveResponse
  apply ((jointDissipativeSkewPair D U).scaleSymmetric
    ν hν.le).abs_two_resolventQuadratic_sub_cell_le_sqrt hlambda V
  exact abs_two_jointScaleSymmetric_hEnergy_augmentedTiledTrial_sub_celiso_le
    D G U ν hν hνs hd hd1 p hp hlambda hceliso

end
end SquareIce.InfiniteVolume.StationaryCellTrial
