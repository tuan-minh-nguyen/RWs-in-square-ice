import SquareIce.Analysis.RowBandGeometricTimeClient
import SquareIce.Analysis.ReversibleZeroModeWindow

/-!
# Direct dual-skew control is weaker than a derivative window

The derivative criterion based on `dualSkewEnergy_le_four_norm_sq_reversibleMinimizer`
has a necessary lower bound on its constant.  That obstructs the criterion, not
the direct three-halves estimate itself.  The existing period-four row-band law
provides a nonzero physical-current example: its exact identities are
`a = (1 + lambda)⁻¹` and `s = a³`, so `s ≤ a * sqrt a` at every positive mass,
even where the sufficient finite left-increment premise fails.

This is still only a finite-orbit validation.  It proves no estimate for the
intended nonperiodic full-plane law and no logarithmic response statement.
-/

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.Analysis.DualSkewDirectObstruction

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.RowBandGeometricTimeClient
open SquareIce.Analysis.RowBandPhysicalResponse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- On the unit interval, the cube is bounded by the three-halves power in
its exact `a * sqrt a` normalization. -/
theorem cube_le_mul_sqrt_of_mem_unit_interval {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a ^ 3 ≤ a * Real.sqrt a := by
  let s := Real.sqrt a
  have hs0 : 0 ≤ s := Real.sqrt_nonneg a
  have hs1 : s ≤ 1 := by
    have h := Real.sqrt_le_sqrt ha1
    simpa only [s, Real.sqrt_one] using h
  have hsq : s ^ 2 = a := Real.sq_sqrt ha0
  have hs3nonneg : 0 ≤ s ^ 3 := pow_nonneg hs0 3
  have hs3le : s ^ 3 ≤ 1 := by
    have h := pow_le_pow_left₀ hs0 hs1 3
    simpa using h
  have hmul : s ^ 3 * s ^ 3 ≤ s ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hs3le hs3nonneg
    nlinarith
  calc
    a ^ 3 = s ^ 3 * s ^ 3 := by rw [← hsq]; ring
    _ ≤ s ^ 3 := hmul
    _ = a * Real.sqrt a := by
      calc
        s ^ 3 = s ^ 2 * s := by ring
        _ = a * s := by rw [hsq]
        _ = a * Real.sqrt a := rfl

/-- Any successful derivative-window proof with `‖V‖ ≤ 1` and positive
reversible energy must have `4 * sqrt a ≤ K`.  This is a necessary condition
for that sufficient route only; it is not an obstruction to direct skew-energy
control. -/
theorem four_sqrt_dualEnergyAtMass_le_of_derivativeWindow
    (P : DissipativeSkewPair E) {lambda K : ℝ} (hlambda : 0 < lambda) (V : E)
    (hV : ‖V‖ ≤ 1) (ha : 0 < P.dualEnergyAtMass V lambda)
    (hwindow : 4 * (-deriv (fun mu : ℝ => P.dualEnergyAtMass V mu) lambda) ≤
      K * P.dualEnergyAtMass V lambda * Real.sqrt (P.dualEnergyAtMass V lambda)) :
    4 * Real.sqrt (P.dualEnergyAtMass V lambda) ≤ K := by
  let a := P.dualEnergyAtMass V lambda
  let r := ‖P.dualResolvent lambda V‖
  have ha0 : 0 ≤ a := ha.le
  have hVsq : ‖V‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg V]
  have hcs := P.dualEnergyAtMass_sq_le_norm_sq_mul_norm_dualResolvent_sq hlambda V
  change a ^ 2 ≤ ‖V‖ ^ 2 * r ^ 2 at hcs
  have hprod : 0 ≤ (1 - ‖V‖ ^ 2) * r ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hVsq) (sq_nonneg r)
  have har : a ^ 2 ≤ r ^ 2 := by nlinarith
  have hderiv : -deriv (fun mu : ℝ => P.dualEnergyAtMass V mu) lambda = r ^ 2 := by
    rw [P.deriv_dualEnergyAtMass_eq_neg_norm_dualResolvent_sq hlambda V]
    simp only [r]
    ring
  have hupper : 4 * r ^ 2 ≤ K * a * Real.sqrt a := by
    change 4 * r ^ 2 ≤ K * P.dualEnergyAtMass V lambda *
      Real.sqrt (P.dualEnergyAtMass V lambda)
    rw [← hderiv]
    exact hwindow
  have hmain : 4 * a ^ 2 ≤ K * a * Real.sqrt a := by nlinarith
  let s := Real.sqrt a
  have hs : 0 < s := Real.sqrt_pos.2 ha
  have hsq : s ^ 2 = a := Real.sq_sqrt ha0
  have hmain' : 4 * s ^ 4 ≤ K * s ^ 3 := by
    calc
      4 * s ^ 4 = 4 * a ^ 2 := by
        calc
          4 * s ^ 4 = 4 * (s ^ 2) ^ 2 := by ring
          _ = 4 * a ^ 2 := by rw [hsq]
      _ ≤ K * a * Real.sqrt a := hmain
      _ = K * s ^ 3 := by
        rw [show Real.sqrt a = s from rfl, ← hsq]
        ring
  have hfactor : s ^ 3 * (4 * s) ≤ s ^ 3 * K := by
    calc
      s ^ 3 * (4 * s) = 4 * s ^ 4 := by ring
      _ ≤ K * s ^ 3 := hmain'
      _ = s ^ 3 * K := by ring
  exact (mul_le_mul_iff_right₀ (pow_pos hs 3)).mp hfactor

/-- The same necessary derivative-window constant for a literal original
physical current.  No height-growth hypothesis is hidden here: positivity of
`a` is explicit, and the conclusion concerns only the sufficient window. -/
theorem original_phi_four_sqrt_hMinusEnergy_le_of_derivativeWindow
    (D : StationaryModel) {lambda K : ℝ} (hlambda : 0 < lambda) (i : Axis)
    (ha : 0 < D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i))
    (hwindow : 4 * (-deriv (fun mu : ℝ =>
        D.dissipativeSkewPair.dualEnergyAtMass (D.phi i) mu) lambda) ≤
      K * D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i))) :
    4 * Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) ≤ K := by
  have h := four_sqrt_dualEnergyAtMass_le_of_derivativeWindow
    D.dissipativeSkewPair hlambda (D.phi i) (SquareIce.FullPlaneWalk.norm_phi_le_one D i) (by
      rwa [D.dissipativeSkewPair.dualEnergyAtMass_eq_hMinusEnergy hlambda]) (by
      simpa only [D.dissipativeSkewPair.dualEnergyAtMass_eq_hMinusEnergy hlambda]
        using hwindow)
  simpa only [D.dissipativeSkewPair.dualEnergyAtMass_eq_hMinusEnergy hlambda] using h

/-- Exact direct three-halves estimate for the original horizontal drift on
`rowModel`.  Here `a = (1 + lambda)⁻¹` and the dual-skew energy is exactly
`a³`; the constant is one at every positive mass. -/
theorem rowModel_dualSkewEnergy_le_threeHalves {lambda : ℝ} (hlambda : 0 < lambda) :
    rowModel.dissipativeSkewPair.dualSkewEnergy hlambda (rowModel.phi 0) ≤
      rowModel.dissipativeSkewPair.hMinusEnergy hlambda (rowModel.phi 0) *
        Real.sqrt (rowModel.dissipativeSkewPair.hMinusEnergy hlambda
          (rowModel.phi 0)) := by
  rw [rowModel_dualSkewEnergy_phi_zero_exact hlambda,
    rowModel_hMinusEnergy_phi_zero_exact hlambda]
  apply cube_le_mul_sqrt_of_mem_unit_interval
  · positivity
  · exact inv_le_one_of_one_le₀ (by linarith)

/-- A nonzero row-current direct bound with constant one coexists with failure
of the sufficient left-increment premise at the same constant and mass.  Thus
the secant obstruction does not refute the direct three-halves inequality. -/
theorem rowModel_threeHalves_K_one_and_leftIncrement_failure :
    let hlambda : (0 : ℝ) < 1 := by norm_num
    (rowModel.dissipativeSkewPair.dualSkewEnergy hlambda (rowModel.phi 0) ≤
      1 * rowModel.dissipativeSkewPair.hMinusEnergy hlambda (rowModel.phi 0) *
        Real.sqrt (rowModel.dissipativeSkewPair.hMinusEnergy hlambda
          (rowModel.phi 0))) ∧
    ¬ (4 * (rowModel.dissipativeSkewPair.dualEnergyAtMass
          (rowModel.phi 0) (1 / 2) -
        rowModel.dissipativeSkewPair.dualEnergyAtMass (rowModel.phi 0) 1) ≤
      (1 - 1 / 2) *
        (1 * rowModel.dissipativeSkewPair.dualEnergyAtMass (rowModel.phi 0) 1 *
          Real.sqrt (rowModel.dissipativeSkewPair.dualEnergyAtMass
            (rowModel.phi 0) 1))) := by
  dsimp only
  constructor
  · rw [one_mul]
    exact rowModel_dualSkewEnergy_le_threeHalves (by norm_num)
  · intro h
    have hK := (rowModel_leftIncrement_iff_secantConstant 1).1 h
    have hs : 1 ≤ Real.sqrt 2 := by
      have hsqrt := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
      simpa only [Real.sqrt_one] using hsqrt
    nlinarith

end SquareIce.Analysis.DualSkewDirectObstruction
