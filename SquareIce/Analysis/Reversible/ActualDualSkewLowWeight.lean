import SquareIce.Analysis.Reversible.ActualDualSkewDuality

/-!
# Reversible low-weight windows for the actual nonreversible response

For `H_lambda = lambda I - S`, the reversible dual energy is
`a(lambda) = re <V, H_lambda⁻¹ V>`.  Its mass derivative is minus the squared
norm of the reversible minimizer.  Together with the proved ice-rule estimate
for the dual-skew energy, this identifies a differential low-weight window as
the missing input for a three-halves estimate.  No smoothness of the physical
stationary law, a spectral measure, or a finite-dimensional approximation is
assumed in the derivative theorem.

The response consequences are conditional on this explicitly stated window.
They do not prove a small-mass asymptotic, `thm:main`, or `qip`.
-/

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct

namespace SquareIce.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- The symmetric resolvent, extended to all real masses by `Ring.inverse`.
At positive mass it is the already-constructed coercive inverse. -/
noncomputable def dualResolvent (lambda : ℝ) : E →L[ℂ] E :=
  Ring.inverse (P.H lambda)

/-- The reversible dual energy as a function of the real mass. -/
noncomputable def dualEnergyAtMass (V : E) (lambda : ℝ) : ℝ :=
  re ⟪V, P.dualResolvent lambda V⟫_ℂ

/-- At positive mass the ring inverse is the coercive inverse used everywhere
else in the project. -/
theorem dualResolvent_eq_hInverse {lambda : ℝ} (hlambda : 0 < lambda) :
    P.dualResolvent lambda = (P.hEquiv hlambda).symm.toContinuousLinearMap := by
  let T : E →L[ℂ] E := P.H lambda
  let R : E →L[ℂ] E := (P.hEquiv hlambda).symm.toContinuousLinearMap
  have hT : IsUnit T := ContinuousLinearMap.isUnit_iff_bijective.mpr
    (P.H_bijective hlambda)
  have hTR : T * R = 1 := by
    apply ContinuousLinearMap.ext
    intro f
    exact P.H_apply_inverse hlambda f
  change Ring.inverse T = R
  rw [← mul_one (Ring.inverse T)]
  exact (Ring.inverse_mul_eq_iff_eq_mul T 1 R hT).2 hTR.symm

/-- Consequently the extended energy agrees with `hMinusEnergy` at positive
mass, with exactly the same inner-product normalization. -/
theorem dualEnergyAtMass_eq_hMinusEnergy {lambda : ℝ} (hlambda : 0 < lambda)
    (V : E) : P.dualEnergyAtMass V lambda = P.hMinusEnergy hlambda V := by
  rw [dualEnergyAtMass, dualResolvent_eq_hInverse P hlambda]
  rfl

/-- The affine operator family `lambda ↦ lambda I - S` has derivative one. -/
theorem hasDerivAt_H (lambda : ℝ) :
    HasDerivAt (fun mu : ℝ => P.H mu) 1 lambda := by
  have hcast : HasDerivAt (fun mu : ℝ => (mu : ℂ)) 1 lambda := by
    change HasDerivAt (fun mu : ℝ => Complex.ofRealCLM mu) 1 lambda
    exact Complex.ofRealCLM.hasDerivAt
  have h := (hcast.smul_const (ContinuousLinearMap.id ℂ E)).sub_const P.S
  have hone : ((1 : ℂ) • ContinuousLinearMap.id ℂ E) = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    simp
  simpa only [H, hone] using h

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- Derivative of the symmetric resolvent in the real mass variable. -/
theorem hasDerivAt_dualResolvent {lambda : ℝ} (hlambda : 0 < lambda) :
    HasDerivAt (fun mu : ℝ => P.dualResolvent mu)
      (-(P.dualResolvent lambda * P.dualResolvent lambda)) lambda := by
  let A := E →L[ℂ] E
  have hT : IsUnit (P.H lambda) := ContinuousLinearMap.isUnit_iff_bijective.mpr
    (P.H_bijective hlambda)
  have hH := (P.hasDerivAt_H lambda).hasFDerivAt
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) hT.unit
  rw [hT.unit_spec] at hinv
  have hcomp := hinv.comp lambda hH
  have hR : (↑hT.unit⁻¹ : A) = Ring.inverse (P.H lambda) := by
    symm
    calc
      Ring.inverse (P.H lambda) = Ring.inverse (↑hT.unit : A) := by
        rw [hT.unit_spec]
      _ = ↑hT.unit⁻¹ := Ring.inverse_unit _
  simpa [dualResolvent, Function.comp_def, hR] using hcomp.hasDerivAt

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- **Exact reversible spectral-window derivative.**  The negative mass
derivative of the dual energy is the squared norm of its true reversible
minimizer. -/
theorem hasDerivAt_dualEnergyAtMass {lambda : ℝ} (hlambda : 0 < lambda)
    (V : E) :
    HasDerivAt (fun mu : ℝ => P.dualEnergyAtMass V mu)
      (-‖(P.hEquiv hlambda).symm V‖ ^ 2) lambda := by
  let x : E := (P.hEquiv hlambda).symm V
  let evalV : (E →L[ℂ] E) →L[ℝ] E :=
    (ContinuousLinearMap.apply ℂ E V).restrictScalars ℝ
  have happly : HasDerivAt (fun mu : ℝ => P.dualResolvent mu V)
      (-(P.dualResolvent lambda (P.dualResolvent lambda V))) lambda := by
    simpa [evalV, Function.comp_def] using!
      (evalV.hasFDerivAt.comp lambda
        (P.hasDerivAt_dualResolvent hlambda).hasFDerivAt).hasDerivAt
  have hinner := (hasDerivAt_const lambda V).inner (𝕜 := ℂ) happly
  have hre := (Complex.reCLM.hasFDerivAt.comp lambda hinner.hasFDerivAt).hasDerivAt
  have hnorm : re ⟪V, P.dualResolvent lambda (P.dualResolvent lambda V)⟫_ℂ =
      ‖x‖ ^ 2 := by
    rw [P.dualResolvent_eq_hInverse hlambda]
    change re ⟪V, (P.hEquiv hlambda).symm ((P.hEquiv hlambda).symm V)⟫_ℂ = ‖x‖ ^ 2
    rw [P.re_inner_hInverse_symm hlambda V x]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x]
  have hnormC : (⟪V, P.dualResolvent lambda
      (P.dualResolvent lambda V)⟫_ℂ).re = ‖x‖ ^ 2 := by
    simpa only [RCLike.re_eq_complex_re] using hnorm
  simp at hre
  rw [hnormC] at hre
  simpa only [dualEnergyAtMass, Function.comp_apply, RCLike.re_eq_complex_re,
    x] using! hre

/-- `deriv` form of the same identity, for use with differential window
estimates. -/
theorem deriv_dualEnergyAtMass {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    deriv (fun mu : ℝ => P.dualEnergyAtMass V mu) lambda =
      -‖(P.hEquiv hlambda).symm V‖ ^ 2 :=
  (P.hasDerivAt_dualEnergyAtMass hlambda V).deriv

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- A derivative low-weight window controls the dual-skew energy whenever the
skew part has the standard energy bound. -/
theorem dualSkewEnergy_le_of_derivative_window {lambda : ℝ}
    (hlambda : 0 < lambda) (V : E) {K : ℝ}
    (hA : ∀ v : E, ‖P.A v‖ ^ 2 ≤ 4 * P.hEnergy lambda v)
    (hwindow : 4 * (-deriv (fun mu : ℝ => P.dualEnergyAtMass V mu) lambda) ≤
      K * P.hMinusEnergy hlambda V * Real.sqrt (P.hMinusEnergy hlambda V)) :
    P.dualSkewEnergy hlambda V ≤
      K * P.hMinusEnergy hlambda V * Real.sqrt (P.hMinusEnergy hlambda V) := by
  calc
    P.dualSkewEnergy hlambda V ≤
        4 * ‖(P.hEquiv hlambda).symm V‖ ^ 2 :=
      P.dualSkewEnergy_le_four_norm_sq_reversibleMinimizer hlambda V hA
    _ = 4 * (-deriv (fun mu : ℝ => P.dualEnergyAtMass V mu) lambda) := by
      rw [P.deriv_dualEnergyAtMass hlambda V]
      ring
    _ ≤ _ := hwindow

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew
open SquareIce.FullPlaneWalk

noncomputable section

variable (D : StationaryModel)

/-- **Actual physical low-weight criterion.**  The derivative is that of the
reversible dual energy of the literal full-plane operator.  No explicit bound
on `dualSkewEnergy` is assumed. -/
theorem dualSkewEnergy_le_of_derivative_window {lambda : ℝ}
    (hlambda : 0 < lambda) (V : D.H) {K : ℝ}
    (hwindow : 4 * (-deriv (fun mu : ℝ =>
      D.dissipativeSkewPair.dualEnergyAtMass V mu) lambda) ≤
      K * D.dissipativeSkewPair.hMinusEnergy hlambda V *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V)) :
    D.dissipativeSkewPair.dualSkewEnergy hlambda V ≤
      K * D.dissipativeSkewPair.hMinusEnergy hlambda V *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V) := by
  calc
    D.dissipativeSkewPair.dualSkewEnergy hlambda V ≤
        4 * ‖(D.dissipativeSkewPair.hEquiv hlambda).symm V‖ ^ 2 :=
      dualSkewEnergy_le_four_mul_norm_sq_reversibleMinimizer D hlambda V
    _ = 4 * (-deriv (fun mu : ℝ =>
        D.dissipativeSkewPair.dualEnergyAtMass V mu) lambda) := by
      rw [D.dissipativeSkewPair.deriv_dualEnergyAtMass hlambda V]
      ring
    _ ≤ _ := hwindow

/-- The response consequence of the derivative window, retaining the actual
response's factor two. -/
theorem sqrt_dualEnergy_div_le_massiveResponse_of_derivativeWindow
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) {K : ℝ}
    (hK : 0 ≤ K) (ha1 : 1 ≤ D.dissipativeSkewPair.hMinusEnergy hlambda V)
    (hwindow : 4 * (-deriv (fun mu : ℝ =>
      D.dissipativeSkewPair.dualEnergyAtMass V mu) lambda) ≤
      K * D.dissipativeSkewPair.hMinusEnergy hlambda V *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V)) :
    2 * Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V) / (1 + K) ≤
      D.massiveResponse hlambda V := by
  exact D.sqrt_dualEnergy_div_le_massiveResponse hlambda V hK ha1
    (D.dualSkewEnergy_le_of_derivative_window hlambda V hwindow)

/-- Two-axis actual-response assembly from derivative low-weight windows.
The lower dual-energy window and the scale-one premise remain explicit; this
is not an asymptotic or an upper-response estimate. -/
theorem sqrt_mul_le_massiveResponseTrace_of_derivativeWindow
    {lambda : ℝ} (hlambda : 0 < lambda) {c L K : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (ha1 : ∀ i : Axis, 1 ≤ D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i))
    (hca : ∀ i : Axis, c * L ≤ D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i))
    (hwindow : ∀ i : Axis, 4 * (-deriv (fun mu : ℝ =>
      D.dissipativeSkewPair.dualEnergyAtMass (D.phi i) mu) lambda) ≤
      K * D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i))) :
    2 + (4 * Real.sqrt c / (1 + K)) * Real.sqrt L ≤
      massiveResponseTrace D hlambda := by
  exact D.sqrt_mul_le_massiveResponseTrace_of_dualEnergy hlambda hc hL hK ha1 hca
    (fun i => D.dualSkewEnergy_le_of_derivative_window hlambda (D.phi i) (hwindow i))

end

end SquareIce.InfiniteVolume.StationaryModel
