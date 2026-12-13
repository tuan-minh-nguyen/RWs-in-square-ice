import SquareIce.Analysis.Reversible.ActualDualSkewEnergy

/-!
# A dual use of the ice-rule estimate at the reversible minimizer

For `x = H⁻¹ V` and `y = H⁻¹ A x`, skew-adjointness identifies the dual skew
energy `S` with both `re ⟪A x, y⟫` and the primal energy of `y`.  Applying the
relative ice-rule bound at `y`, rather than only the coarse mass bound on the
`H⁻¹` norm, gives `S ≤ 4 ‖x‖²`.  Together with the existing centred Dirichlet
estimate this improves the physical `S/a` factor from `4/λ` to `2/λ`, while
retaining the symmetric-part defect.

These are coarse lower-window estimates, not a proof of `S ≤ K*a*sqrt(a)` or
of a square-root logarithmic response asymptotic.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

noncomputable section

namespace SquareIce.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

local instance dualSkewDualityNormedSpaceReal : NormedSpace ℝ E :=
  NormedSpace.restrictScalars ℝ ℂ E
local instance dualSkewDualityInnerProductSpaceReal : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E

/-- A relative bound on the skew part, applied at the dual vector
`y = H⁻¹ A x`, controls its dual energy by the squared norm of `x = H⁻¹ V`.
No comparison with a squared or reversed nonreversible resolvent is used. -/
theorem dualSkewEnergy_le_four_norm_sq_reversibleMinimizer
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E)
    (hA : ∀ v : E, ‖P.A v‖ ^ 2 ≤ 4 * P.hEnergy lambda v) :
    P.dualSkewEnergy hlambda V ≤
      4 * ‖(P.hEquiv hlambda).symm V‖ ^ 2 := by
  let x : E := (P.hEquiv hlambda).symm V
  let y : E := (P.hEquiv hlambda).symm (P.A x)
  let s : ℝ := P.dualSkewEnergy hlambda V
  have hs : 0 ≤ s := P.dualSkewEnergy_nonneg hlambda V
  have hsy : s = P.hEnergy lambda y := by
    change P.hMinusEnergy hlambda (P.A x) = P.hEnergy lambda y
    exact P.hMinusEnergy_eq_hEnergy_inverse hlambda (P.A x)
  have hsign : s = -re ⟪x, P.A y⟫_ℂ := by
    have hadj := congrArg re (P.A.adjoint_inner_right x y)
    rw [P.skewAdjoint_A] at hadj
    simp only [neg_apply, inner_neg_right, map_neg] at hadj
    exact hadj.symm
  have hC : s ≤ ‖x‖ * ‖P.A y‖ := by
    rw [hsign]
    have hc := abs_real_inner_le_norm x (P.A y)
    change |re ⟪x, P.A y⟫_ℂ| ≤ ‖x‖ * ‖P.A y‖ at hc
    exact (neg_le_abs _).trans hc
  have hAy : ‖P.A y‖ ^ 2 ≤ 4 * s := by
    rw [hsy]
    exact hA y
  have hCsquare : s * s ≤ (‖x‖ * ‖P.A y‖) * (‖x‖ * ‖P.A y‖) :=
    mul_self_le_mul_self hs hC
  have hsquare : s * s ≤ s * (4 * ‖x‖ ^ 2) := by
    calc
      s * s ≤ (‖x‖ * ‖P.A y‖) * (‖x‖ * ‖P.A y‖) := hCsquare
      _ = ‖x‖ ^ 2 * ‖P.A y‖ ^ 2 := by ring
      _ ≤ ‖x‖ ^ 2 * (4 * s) :=
        mul_le_mul_of_nonneg_left hAy (sq_nonneg ‖x‖)
      _ = s * (4 * ‖x‖ ^ 2) := by ring
  change s ≤ 4 * ‖x‖ ^ 2
  by_cases hs0 : s = 0
  · rw [hs0]
    positivity
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  refine le_of_mul_le_mul_right ?_ hspos
  calc
    s * s ≤ s * (4 * ‖x‖ ^ 2) := hsquare
    _ = (4 * ‖x‖ ^ 2) * s := by ring

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair

/-- The dual ice-rule estimate at `H⁻¹ A x`, specialized to the literal
square-ice generator and its true reversible minimizer `x = H⁻¹ V`. -/
theorem dualSkewEnergy_le_four_mul_norm_sq_reversibleMinimizer
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.dissipativeSkewPair.dualSkewEnergy hlambda V ≤
      4 * ‖(D.dissipativeSkewPair.hEquiv hlambda).symm V‖ ^ 2 := by
  let P := D.dissipativeSkewPair
  apply P.dualSkewEnergy_le_four_norm_sq_reversibleMinimizer hlambda V
  intro v
  have hice := norm_sq_skewPart_le_four_dirichletEnergy D v
  have hmass : 0 ≤ lambda * ‖v‖ ^ 2 := mul_nonneg hlambda.le (sq_nonneg _)
  rw [D.dissipativeSkewPair_hEnergy]
  exact hice.trans (by nlinarith)

/-- The two independently proved ice-rule bounds combine with an *improved*
constant and retain the symmetric-part defect.  Here `a = ‖V‖_{-1,λ}²` is
exactly `λ‖x‖² + dirichletEnergy x`, so all terms refer to the same true
reversible minimizer. -/
theorem two_mass_mul_dualSkewEnergy_add_symmetricDefect_le_four_dualEnergy
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    2 * lambda * D.dissipativeSkewPair.dualSkewEnergy hlambda V +
        ‖D.symmetricPart ((D.dissipativeSkewPair.hEquiv hlambda).symm V)‖ ^ 2 ≤
      4 * D.dissipativeSkewPair.hMinusEnergy hlambda V := by
  let P := D.dissipativeSkewPair
  let x : D.H := (P.hEquiv hlambda).symm V
  let a : ℝ := P.hMinusEnergy hlambda V
  let s : ℝ := P.dualSkewEnergy hlambda V
  let q : ℝ := ‖D.symmetricPart x‖ ^ 2
  have hdual : s ≤ 4 * ‖x‖ ^ 2 := by
    exact dualSkewEnergy_le_four_mul_norm_sq_reversibleMinimizer D hlambda V
  have hcentred : s ≤ lambda⁻¹ * (4 * D.dirichletEnergy x - q) := by
    exact dualSkewEnergy_le_inv_mass_mul_centered_dirichlet_defect D hlambda V
  have hcentred' : lambda * s ≤ 4 * D.dirichletEnergy x - q := by
    have h := mul_le_mul_of_nonneg_left hcentred hlambda.le
    calc
      lambda * s ≤ lambda * (lambda⁻¹ * (4 * D.dirichletEnergy x - q)) := h
      _ = 4 * D.dirichletEnergy x - q := by field_simp [ne_of_gt hlambda]
  have hdual' : lambda * s ≤ 4 * lambda * ‖x‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hdual hlambda.le]
  have henergy : a = lambda * ‖x‖ ^ 2 + D.dirichletEnergy x := by
    change P.hMinusEnergy hlambda V = lambda * ‖x‖ ^ 2 + D.dirichletEnergy x
    rw [P.hMinusEnergy_eq_hEnergy_inverse]
    exact D.dissipativeSkewPair_hEnergy _ _
  change 2 * lambda * s + q ≤ 4 * a
  nlinarith

/-- Improved mass-scaled upper estimate for the literal physical dual-skew
energy.  The previous uncentred coarse argument gave constant four. -/
theorem dualSkewEnergy_le_two_mul_inv_mass_mul_dualEnergy
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.dissipativeSkewPair.dualSkewEnergy hlambda V ≤
      2 * lambda⁻¹ * D.dissipativeSkewPair.hMinusEnergy hlambda V := by
  let P := D.dissipativeSkewPair
  let x : D.H := (P.hEquiv hlambda).symm V
  let a : ℝ := P.hMinusEnergy hlambda V
  let s : ℝ := P.dualSkewEnergy hlambda V
  let q : ℝ := ‖D.symmetricPart x‖ ^ 2
  have hmain : 2 * lambda * s + q ≤ 4 * a := by
    exact two_mass_mul_dualSkewEnergy_add_symmetricDefect_le_four_dualEnergy
      D hlambda V
  have hq : 0 ≤ q := sq_nonneg _
  change s ≤ 2 * lambda⁻¹ * a
  have htwo : 0 < (2 : ℝ) * lambda := mul_pos zero_lt_two hlambda
  refine le_of_mul_le_mul_right (a := (2 : ℝ) * lambda) ?_ htwo
  calc
    s * (2 * lambda) = (2 * lambda) * s := by ring
    _ ≤ 2 * lambda * s + q := le_add_of_nonneg_right hq
    _ ≤ 4 * a := hmain
    _ = (2 * lambda⁻¹ * a) * (2 * lambda) := by
      field_simp [ne_of_gt hlambda]
      ring

/-- The exact response consequence with the centred symmetric defect kept.
This polynomial form avoids hiding any denominator premise. -/
theorem iceRule_massiveResponse_lower_defect
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H)
    (ha : 0 < D.dissipativeSkewPair.hMinusEnergy hlambda V) :
    2 * lambda * D.dissipativeSkewPair.hMinusEnergy hlambda V ^ 2 ≤
      D.massiveResponse hlambda V *
        ((lambda + 2) * D.dissipativeSkewPair.hMinusEnergy hlambda V -
          ‖D.symmetricPart ((D.dissipativeSkewPair.hEquiv hlambda).symm V)‖ ^ 2 / 2) := by
  let P := D.dissipativeSkewPair
  let x : D.H := (P.hEquiv hlambda).symm V
  let a : ℝ := P.hMinusEnergy hlambda V
  let s : ℝ := P.dualSkewEnergy hlambda V
  let q : ℝ := ‖D.symmetricPart x‖ ^ 2
  have hs : 0 ≤ s := P.dualSkewEnergy_nonneg hlambda V
  have hR : 0 ≤ D.massiveResponse hlambda V := D.massiveResponse_nonneg hlambda V
  have hmain : 2 * lambda * s + q ≤ 4 * a := by
    exact two_mass_mul_dualSkewEnergy_add_symmetricDefect_le_four_dualEnergy
      D hlambda V
  have hlower := D.dualEnergy_sq_div_add_dualSkewEnergy_le_massiveResponse hlambda V
  change 2 * (a ^ 2 / (a + s)) ≤ D.massiveResponse hlambda V at hlower
  have hden : 0 < a + s := by positivity
  have hlower' : 2 * a ^ 2 ≤ D.massiveResponse hlambda V * (a + s) := by
    rw [show 2 * (a ^ 2 / (a + s)) = (2 * a ^ 2) / (a + s) by ring] at hlower
    exact (div_le_iff₀ hden).mp hlower
  have hscaled := mul_le_mul_of_nonneg_left hlower' hlambda.le
  have hfactor : lambda * (a + s) ≤ (lambda + 2) * a - q / 2 := by
    nlinarith
  change 2 * lambda * a ^ 2 ≤ D.massiveResponse hlambda V * ((lambda + 2) * a - q / 2)
  calc
    2 * lambda * a ^ 2 = lambda * (2 * a ^ 2) := by ring
    _ ≤ lambda * (D.massiveResponse hlambda V * (a + s)) := hscaled
    _ = D.massiveResponse hlambda V * (lambda * (a + s)) := by ring
    _ ≤ D.massiveResponse hlambda V * ((lambda + 2) * a - q / 2) :=
      mul_le_mul_of_nonneg_left hfactor hR

/-- Sharper rigorous lower floor for the actual nonreversible response.
The new denominator is `lambda + 2`; this remains a coarse linear-in-`a`
floor and makes no square-root asymptotic claim. -/
theorem iceRule_massiveResponse_lower_floor_improved
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    (2 * lambda / (lambda + 2)) *
        D.dissipativeSkewPair.hMinusEnergy hlambda V ≤
      D.massiveResponse hlambda V := by
  let P := D.dissipativeSkewPair
  let a : ℝ := P.hMinusEnergy hlambda V
  let s : ℝ := P.dualSkewEnergy hlambda V
  have ha : 0 ≤ a := P.hMinusEnergy_nonneg hlambda V
  have hs : 0 ≤ s := P.dualSkewEnergy_nonneg hlambda V
  have hskew : s ≤ 2 * lambda⁻¹ * a := by
    exact dualSkewEnergy_le_two_mul_inv_mass_mul_dualEnergy D hlambda V
  have hlower := D.dualEnergy_sq_div_add_dualSkewEnergy_le_massiveResponse hlambda V
  change 2 * (a ^ 2 / (a + s)) ≤ D.massiveResponse hlambda V at hlower
  by_cases ha0 : a = 0
  · change (2 * lambda / (lambda + 2)) * a ≤ D.massiveResponse hlambda V
    rw [ha0]
    simpa using D.massiveResponse_nonneg hlambda V
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hden : 0 < a + 2 * lambda⁻¹ * a := by positivity
  have hsmall : 0 < a + s := by positivity
  have hdenle : a + s ≤ a + 2 * lambda⁻¹ * a := by linarith
  have hfrac : a ^ 2 / (a + 2 * lambda⁻¹ * a) ≤ a ^ 2 / (a + s) :=
    div_le_div_of_nonneg_left (sq_nonneg a) hsmall hdenle
  have hid : (2 * lambda / (lambda + 2)) * a =
      2 * (a ^ 2 / (a + 2 * lambda⁻¹ * a)) := by
    field_simp [ne_of_gt hlambda, ne_of_gt hden, ne_of_gt hapos]
  calc
    (2 * lambda / (lambda + 2)) * P.hMinusEnergy hlambda V =
        2 * (a ^ 2 / (a + 2 * lambda⁻¹ * a)) := hid
    _ ≤ 2 * (a ^ 2 / (a + s)) := mul_le_mul_of_nonneg_left hfrac (by norm_num)
    _ ≤ D.massiveResponse hlambda V := hlower

end SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew
