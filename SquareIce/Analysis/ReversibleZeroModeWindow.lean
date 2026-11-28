import SquareIce.Analysis.ReversibleSmallMassCurvature
import SquareIce.Analysis.NonperiodicEvenLiftResponse
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Zero-mode derivative windows and a projected dual-skew estimate

For a nonzero vector `V` with `S V = 0`, the reversible dual energy is exactly
`a(λ) = λ⁻¹ ‖V‖²`.  The derivative-window premise used by
`ActualDualSkewLowWeight` is therefore equivalent to
`4 * sqrt λ ≤ K * ‖V‖ * λ`.  In particular no mass-independent `K > 0` works
throughout the small-mass regime.  The witness in the existence theorem is
`λ = (K * ‖V‖ + 1)⁻²`, so the failure occurs with `0 < λ ≤ 1`.

This does **not** refute the dual-skew inequality itself.  If also `A V = 0`,
the exact dual-skew energy vanishes.  More generally, projecting any source off
a unit joint kernel vector `u` (`S u = A u = 0`) leaves dual-skew energy
unchanged and adds a nonnegative reversible-energy term.  Thus a derivative
window is needed only on the projected source.  The conversion from that window
to dual-skew control still requires the explicit operator estimate
`‖A v‖² ≤ 4 * hEnergy λ v`.

For the actual stationary square-ice generator, the constant observable is a
unit joint-kernel vector.  The projected theorem discharges the operator
estimate by the native ice rule.  The nonperiodic conclusion retains the
augmented mass `2 * lambda`.  This module proves no derivative window for
`D.phi`, no lower small-mass response, no changing-cell estimate,
`SmallMassMassiveResponseLogBounds`, `qip`, `MainMomentStatement`, or `thm:main`.
-/

open ComplexConjugate InnerProductSpace RCLike MeasureTheory
open scoped ComplexConjugate InnerProduct BigOperators ENNReal

noncomputable section


namespace SquareIce.Analysis.DissipativeSkewPair

open SquareIce.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- On a symmetric-kernel vector, the reversible resolvent is scalar multiplication by the inverse mass. -/
lemma dualResolvent_of_symmetric_eq_zero {mu : ℝ} (hmu : 0 < mu) {V : E}
    (hS : P.S V = 0) :
    P.dualResolvent mu V = ((mu⁻¹ : ℝ) : ℂ) • V := by
  rw [P.dualResolvent_eq_hInverse hmu]
  apply (P.hEquiv hmu).symm_apply_eq.mpr
  change V = P.H mu (((mu⁻¹ : ℝ) : ℂ) • V)
  simp only [H, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul, hS,
    sub_zero, smul_smul]
  rw [show (((mu⁻¹ : ℝ) : ℂ) * (mu : ℂ)) = 1 by
    exact_mod_cast inv_mul_cancel₀ (ne_of_gt hmu)]
  exact (one_smul _ _).symm

/-- Exact reversible dual energy of a symmetric-kernel vector. -/
lemma dualEnergyAtMass_of_symmetric_eq_zero {mu : ℝ} (hmu : 0 < mu) {V : E}
    (hS : P.S V = 0) :
    P.dualEnergyAtMass V mu = mu⁻¹ * ‖V‖ ^ 2 := by
  rw [dualEnergyAtMass, dualResolvent_of_symmetric_eq_zero P hmu hS, inner_smul_right]
  change RCLike.re (K := ℂ) (((mu⁻¹ : ℝ) : ℂ) * ⟪V, V⟫_ℂ) = mu⁻¹ * ‖V‖ ^ 2
  have hre := RCLike.re_ofReal_mul (K := ℂ) mu⁻¹ ⟪V, V⟫_ℂ
  rw [inner_self_eq_norm_sq] at hre
  exact hre

/-- Exact mass derivative on a symmetric-kernel vector. -/
lemma deriv_dualEnergyAtMass_of_symmetric_eq_zero {lambda : ℝ} (hlambda : 0 < lambda) {V : E}
    (hS : P.S V = 0) :
    deriv (fun mu : ℝ => P.dualEnergyAtMass V mu) lambda =
      -(lambda⁻¹) ^ 2 * ‖V‖ ^ 2 := by
  rw [P.deriv_dualEnergyAtMass_eq_neg_norm_dualResolvent_sq hlambda V,
    dualResolvent_of_symmetric_eq_zero P hlambda hS]
  have hinv : ‖((lambda⁻¹ : ℝ) : ℂ)‖ = lambda⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlambda)]
  rw [norm_smul, hinv, mul_pow]
  ring

/-- The same zero-mode formula in the native `hMinusEnergy` interface. -/
lemma hMinusEnergy_of_symmetric_eq_zero {lambda : ℝ} (hlambda : 0 < lambda) {V : E}
    (hS : P.S V = 0) :
    P.hMinusEnergy hlambda V = lambda⁻¹ * ‖V‖ ^ 2 := by
  rw [← P.dualEnergyAtMass_eq_hMinusEnergy hlambda V]
  exact dualEnergyAtMass_of_symmetric_eq_zero P hlambda hS

/-- Square-root normalization of the zero-mode reversible energy. -/
lemma sqrt_hMinusEnergy_of_symmetric_eq_zero {lambda : ℝ} (hlambda : 0 < lambda) {V : E}
    (hS : P.S V = 0) :
    Real.sqrt (P.hMinusEnergy hlambda V) = (Real.sqrt lambda)⁻¹ * ‖V‖ := by
  rw [hMinusEnergy_of_symmetric_eq_zero P hlambda hS,
    Real.sqrt_mul (inv_nonneg.mpr hlambda.le), Real.sqrt_inv,
    Real.sqrt_sq (norm_nonneg V)]

/-- A vector annihilated by both generator parts has zero dual-skew energy at every positive mass. -/
lemma dualSkewEnergy_of_jointKernel_eq_zero {lambda : ℝ} (hlambda : 0 < lambda) {V : E}
    (hS : P.S V = 0) (hA : P.A V = 0) :
    P.dualSkewEnergy hlambda V = 0 := by
  rw [dualSkewEnergy]
  have hx : (P.hEquiv hlambda).symm V = ((lambda⁻¹ : ℝ) : ℂ) • V := by
    have hres := dualResolvent_of_symmetric_eq_zero P hlambda hS
    rw [P.dualResolvent_eq_hInverse hlambda] at hres
    exact hres
  rw [hx, map_smul, hA, smul_zero]
  simp [hMinusEnergy]

/-- Exact scalar form of the derivative-window premise on a nonzero symmetric-kernel vector. -/
lemma zeroMode_derivativeWindow_iff {lambda K : ℝ} (hlambda : 0 < lambda)
    {V : E} (hV : V ≠ 0) (hS : P.S V = 0) :
    4 * (-deriv (fun mu : ℝ => P.dualEnergyAtMass V mu) lambda) ≤
        K * P.hMinusEnergy hlambda V * Real.sqrt (P.hMinusEnergy hlambda V) ↔
      4 * Real.sqrt lambda ≤ K * ‖V‖ * lambda := by
  rw [deriv_dualEnergyAtMass_of_symmetric_eq_zero P hlambda hS, sqrt_hMinusEnergy_of_symmetric_eq_zero P hlambda hS,
    hMinusEnergy_of_symmetric_eq_zero P hlambda hS]
  simp only [neg_mul, neg_neg]
  have hv : 0 < ‖V‖ := norm_pos_iff.mpr hV
  have hs : 0 < Real.sqrt lambda := Real.sqrt_pos.2 hlambda
  let C : ℝ := ((lambda⁻¹) ^ 2 * ‖V‖ ^ 2) / Real.sqrt lambda
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hleft : C * (4 * Real.sqrt lambda) = 4 * (lambda⁻¹ ^ 2 * ‖V‖ ^ 2) := by
    dsimp [C]
    field_simp [ne_of_gt hlambda, ne_of_gt hs]
  have hright : C * (K * ‖V‖ * lambda) =
      K * (lambda⁻¹ * ‖V‖ ^ 2) * ((Real.sqrt lambda)⁻¹ * ‖V‖) := by
    dsimp [C]
    field_simp [ne_of_gt hlambda, ne_of_gt hs]
  constructor
  · intro h
    have hscaled : C * (4 * Real.sqrt lambda) ≤ C * (K * ‖V‖ * lambda) := by
      rwa [hleft, hright]
    by_contra hnot
    have hlt : K * ‖V‖ * lambda < 4 * Real.sqrt lambda := lt_of_not_ge hnot
    have hpos := mul_pos hC (sub_pos.mpr hlt)
    nlinarith
  · intro h
    have hscaled := mul_le_mul_of_nonneg_left h hC.le
    rwa [hleft, hright] at hscaled

/-- A scale-explicit failure criterion for the zero-mode derivative window. -/
lemma zeroMode_derivativeWindow_false_of_sqrt {lambda K : ℝ}
    (hlambda : 0 < lambda) {V : E} (hV : V ≠ 0) (hS : P.S V = 0)
    (hsmall : K * ‖V‖ * Real.sqrt lambda < 4) :
    ¬ (4 * (-deriv (fun mu : ℝ => P.dualEnergyAtMass V mu) lambda) ≤
      K * P.hMinusEnergy hlambda V * Real.sqrt (P.hMinusEnergy hlambda V)) := by
  rw [zeroMode_derivativeWindow_iff P hlambda hV hS]
  intro h
  have hs : 0 < Real.sqrt lambda := Real.sqrt_pos.2 hlambda
  have hlt := mul_lt_mul_of_pos_right hsmall hs
  have hsquare := Real.sq_sqrt hlambda.le
  nlinarith

/-- For every positive `K`, an explicit failure occurs at `lambda = (K * ‖V‖ + 1)⁻²`, hence with `lambda ≤ 1`. -/
lemma zeroMode_exists_smallMass_derivativeWindow_failure {K : ℝ} (hK : 0 < K)
    {V : E} (hV : V ≠ 0) (hS : P.S V = 0) :
    ∃ lambda : ℝ, ∃ hlambda : 0 < lambda, lambda ≤ 1 ∧
      ¬ (4 * (-deriv (fun mu : ℝ => P.dualEnergyAtMass V mu) lambda) ≤
        K * P.hMinusEnergy hlambda V * Real.sqrt (P.hMinusEnergy hlambda V)) := by
  have hv : 0 < ‖V‖ := norm_pos_iff.mpr hV
  let r : ℝ := (K * ‖V‖ + 1)⁻¹
  have hden : 0 < K * ‖V‖ + 1 := by positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hrle : r ≤ 1 := by
    dsimp [r]
    rw [inv_eq_one_div]
    apply (div_le_one hden).2
    have := mul_pos hK hv
    linarith
  have hlambda : 0 < r ^ 2 := sq_pos_of_pos hr
  refine ⟨r ^ 2, hlambda, ?_, ?_⟩
  · nlinarith
  · apply zeroMode_derivativeWindow_false_of_sqrt P hlambda hV hS
    rw [Real.sqrt_sq hr.le]
    have hlt : K * ‖V‖ * r < 1 := by
      dsimp [r]
      rw [show K * ‖V‖ * (K * ‖V‖ + 1)⁻¹ = (K * ‖V‖) / (K * ‖V‖ + 1) by ring]
      apply (div_lt_one hden).2
      have := mul_pos hK hv
      linarith
    linarith

/-- Testing against a symmetric-kernel vector commutes with the reversible resolvent, retaining the inverse-mass factor. -/
lemma inner_dualResolvent_of_symmetric_eq_zero {lambda : ℝ} (hlambda : 0 < lambda)
    {u : E} (hS : P.S u = 0) (V : E) :
    ⟪u, P.dualResolvent lambda V⟫_ℂ = ((lambda⁻¹ : ℝ) : ℂ) * ⟪u, V⟫_ℂ := by
  have hHu : P.H lambda u = (lambda : ℂ) • u := by
    simp [H, hS]
  have hsymm (x y : E) : ⟪x, P.H lambda y⟫_ℂ = ⟪P.H lambda x, y⟫_ℂ := by
    rw [← (P.H lambda).adjoint_inner_right x y,
      show (P.H lambda)† = P.H lambda from P.H_selfAdjoint lambda]
  have hV : P.H lambda (P.dualResolvent lambda V) = V := by
    rw [P.dualResolvent_eq_hInverse hlambda]
    exact P.H_apply_inverse hlambda V
  calc
    ⟪u, P.dualResolvent lambda V⟫_ℂ = ((lambda⁻¹ : ℝ) : ℂ) *
        ((lambda : ℂ) * ⟪u, P.dualResolvent lambda V⟫_ℂ) := by
      rw [← mul_assoc]
      have hcancel : ((lambda⁻¹ : ℝ) : ℂ) * (lambda : ℂ) = 1 := by
        exact_mod_cast inv_mul_cancel₀ (ne_of_gt hlambda)
      rw [hcancel, one_mul]
    _ = ((lambda⁻¹ : ℝ) : ℂ) * ⟪(lambda : ℂ) • u, P.dualResolvent lambda V⟫_ℂ := by
      simp
    _ = ((lambda⁻¹ : ℝ) : ℂ) * ⟪P.H lambda u, P.dualResolvent lambda V⟫_ℂ := by
      rw [hHu]
    _ = ((lambda⁻¹ : ℝ) : ℂ) * ⟪u, P.H lambda (P.dualResolvent lambda V)⟫_ℂ := by
      rw [hsymm]
    _ = ((lambda⁻¹ : ℝ) : ℂ) * ⟪u, V⟫_ℂ := by rw [hV]

omit [CompleteSpace E] in
/-- The explicit orthogonal complement relative to a unit vector. -/
lemma inner_jointKernelComplement {u V : E} (hu : ‖u‖ = 1) :
    ⟪u, V - ⟪u, V⟫_ℂ • u⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_smul_right]
  have huI : ⟪u, u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu]
    norm_num
  rw [huI]
  ring

/-- Cross terms vanish when adding a scalar symmetric-kernel component to an orthogonal source. -/
lemma dualEnergyAtMass_add_of_inner_eq_zero {lambda : ℝ} (hlambda : 0 < lambda)
    {u V : E} (hS : P.S u = 0) (huv : ⟪u, V⟫_ℂ = 0) (c : ℂ) :
    P.dualEnergyAtMass (c • u + V) lambda =
      P.dualEnergyAtMass (c • u) lambda + P.dualEnergyAtMass V lambda := by
  have hRu : P.dualResolvent lambda (c • u) = c • (((lambda⁻¹ : ℝ) : ℂ) • u) := by
    rw [map_smul, dualResolvent_of_symmetric_eq_zero P hlambda hS]
  have hR : P.dualResolvent lambda (c • u + V) =
      c • (((lambda⁻¹ : ℝ) : ℂ) • u) + P.dualResolvent lambda V := by
    rw [map_add, hRu]
  have hleft : ⟪c • u, P.dualResolvent lambda V⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_dualResolvent_of_symmetric_eq_zero P hlambda hS, huv]
    simp
  have hvu : ⟪V, u⟫_ℂ = 0 := inner_eq_zero_symm.mp huv
  have hright : ⟪V, c • (((lambda⁻¹ : ℝ) : ℂ) • u)⟫_ℂ = 0 := by
    rw [inner_smul_right, inner_smul_right, hvu]
    simp
  rw [dualEnergyAtMass, dualEnergyAtMass, dualEnergyAtMass, hR, hRu]
  simp only [inner_add_left, inner_add_right]
  rw [hleft, hright]
  simp only [add_zero, zero_add, map_add]

/-- Adding any scalar joint-kernel component leaves the dual-skew energy exactly unchanged. -/
lemma dualSkewEnergy_add_jointKernel {lambda : ℝ} (hlambda : 0 < lambda)
    {u : E} (hS : P.S u = 0) (hA : P.A u = 0) (c : ℂ) (V : E) :
    P.dualSkewEnergy hlambda (c • u + V) = P.dualSkewEnergy hlambda V := by
  rw [dualSkewEnergy, dualSkewEnergy]
  have hR : (P.hEquiv hlambda).symm (c • u + V) =
      c • (((lambda⁻¹ : ℝ) : ℂ) • u) + (P.hEquiv hlambda).symm V := by
    have hres : P.dualResolvent lambda (c • u + V) =
        c • (((lambda⁻¹ : ℝ) : ℂ) • u) + P.dualResolvent lambda V := by
      rw [map_add, map_smul, dualResolvent_of_symmetric_eq_zero P hlambda hS]
    rw [P.dualResolvent_eq_hInverse hlambda] at hres
    exact hres
  rw [hR]
  simp [map_add, map_smul, hA]

/-- A projected derivative window controls the original dual-skew energy.  The operator estimate `hAbound` and `K ≥ 0` remain explicit. -/
lemma dualSkewEnergy_le_of_derivativeWindow_off_jointKernel
    {lambda K : ℝ} (hlambda : 0 < lambda) (hK : 0 ≤ K) {u V : E}
    (hu : ‖u‖ = 1) (hS : P.S u = 0) (hA : P.A u = 0)
    (hAbound : ∀ v : E, ‖P.A v‖ ^ 2 ≤ 4 * P.hEnergy lambda v)
    (hwindow : 4 * (-deriv (fun mu : ℝ => P.dualEnergyAtMass
        (V - ⟪u, V⟫_ℂ • u) mu) lambda) ≤
      K * P.hMinusEnergy hlambda (V - ⟪u, V⟫_ℂ • u) *
        Real.sqrt (P.hMinusEnergy hlambda (V - ⟪u, V⟫_ℂ • u))) :
    P.dualSkewEnergy hlambda V ≤
      K * P.hMinusEnergy hlambda V * Real.sqrt (P.hMinusEnergy hlambda V) := by
  let c : ℂ := ⟪u, V⟫_ℂ
  let W : E := V - c • u
  have hdecomp : c • u + W = V := by dsimp [W]; abel
  have huW : ⟪u, W⟫_ℂ = 0 := by
    dsimp [W, c]
    exact inner_jointKernelComplement hu
  have hskew : P.dualSkewEnergy hlambda V = P.dualSkewEnergy hlambda W := by
    rw [← hdecomp]
    exact dualSkewEnergy_add_jointKernel P hlambda hS hA c W
  have henergyD : P.dualEnergyAtMass V lambda =
      P.dualEnergyAtMass (c • u) lambda + P.dualEnergyAtMass W lambda := by
    rw [← hdecomp]
    exact dualEnergyAtMass_add_of_inner_eq_zero P hlambda hS huW c
  have henergy : P.hMinusEnergy hlambda V =
      P.hMinusEnergy hlambda (c • u) + P.hMinusEnergy hlambda W := by
    simpa only [P.dualEnergyAtMass_eq_hMinusEnergy hlambda] using henergyD
  have haW : P.hMinusEnergy hlambda W ≤ P.hMinusEnergy hlambda V := by
    rw [henergy]
    exact le_add_of_nonneg_left (P.hMinusEnergy_nonneg hlambda _)
  rw [hskew]
  calc
    P.dualSkewEnergy hlambda W ≤
        K * P.hMinusEnergy hlambda W * Real.sqrt (P.hMinusEnergy hlambda W) := by
      exact P.dualSkewEnergy_le_of_derivative_window hlambda W hAbound hwindow
    _ ≤ K * P.hMinusEnergy hlambda V * Real.sqrt (P.hMinusEnergy hlambda V) := by
      have hsqrt := Real.sqrt_le_sqrt haW
      have hmul := mul_le_mul haW hsqrt (Real.sqrt_nonneg _)
        (P.hMinusEnergy_nonneg hlambda V)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul hK

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryModel.ZeroModeWindow

open SquareIce SquareIce.InfiniteVolume SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.NonperiodicWalkEnergy SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

variable (D : StationaryModel)

/-- The constant observable is a unit vector for every stationary probability law. -/
@[simp] lemma norm_one : ‖D.one‖ = 1 := by
  change ‖Lp.const 2 D.π (1 : ℂ)‖ = 1
  rw [Lp.norm_const 2 D.π (1 : ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
  simp [MeasureTheory.measureReal_def]

/-- The physical symmetric generator annihilates constants. -/
@[simp] lemma symmetricPart_one : D.symmetricPart D.one = 0 := by
  rw [D.symmetricPart_eq_explicit]
  simp [StationaryModel.explicitSymmetric]
  module

/-- The physical skew generator also annihilates constants. -/
lemma skewPart_one : D.skewPart D.one = 0 := by
  have h := congrArg (fun T : D.H →L[ℂ] D.H => T D.one) D.symmetricPart_add_skewPart
  simp only [add_apply, symmetricPart_one, zero_add, D.G_one] at h
  exact h

/-- The native constant observable is nonzero. -/
lemma one_ne_zero : D.one ≠ 0 := by
  intro h
  have hn := norm_one D
  rw [h, norm_zero] at hn
  norm_num at hn

/-- Constant-observable kernel identity in the dissipative/skew-pair interface. -/
lemma pair_symmetric_one : D.dissipativeSkewPair.S D.one = 0 := by
  exact symmetricPart_one D

/-- Constant-observable joint-kernel identity in the dissipative/skew-pair interface. -/
lemma pair_skew_one : D.dissipativeSkewPair.A D.one = 0 := by
  exact skewPart_one D

/-- Exact physical reversible energy of the constant observable. -/
lemma hMinusEnergy_one {lambda : ℝ} (hlambda : 0 < lambda) :
    D.dissipativeSkewPair.hMinusEnergy hlambda D.one = lambda⁻¹ := by
  rw [hMinusEnergy_of_symmetric_eq_zero D.dissipativeSkewPair hlambda (pair_symmetric_one D),
    norm_one]
  ring

/-- The physical constant observable has zero dual-skew energy. -/
lemma dualSkewEnergy_one {lambda : ℝ} (hlambda : 0 < lambda) :
    D.dissipativeSkewPair.dualSkewEnergy hlambda D.one = 0 := by
  exact dualSkewEnergy_of_jointKernel_eq_zero D.dissipativeSkewPair hlambda
    (pair_symmetric_one D) (pair_skew_one D)

/-- The nonperiodic even-lift zero mode, with augmented mass exactly `2 * lambda`. -/
lemma walkDualEnergy_evenLift_one {lambda : ℝ} (hlambda : 0 < lambda) :
    walkDualEnergy D (2 * lambda) (evenLift D 2 D.one) = (2 * lambda)⁻¹ := by
  have henergy := hMinusEnergy_eq_two_mul_walkDualEnergy_evenLift D hlambda D.one
  rw [hMinusEnergy_of_symmetric_eq_zero D.dissipativeSkewPair hlambda (pair_symmetric_one D),
    norm_one D] at henergy
  norm_num only [one_pow, mul_one] at henergy
  field_simp [ne_of_gt hlambda] at henergy ⊢
  nlinarith

/-- Actual square-ice specialization: the derivative window is required only after removing the constant component, and the ice rule discharges the operator estimate. -/
lemma dualSkewEnergy_le_of_derivativeWindow_off_one
    {lambda K : ℝ} (hlambda : 0 < lambda) (hK : 0 ≤ K) {V : D.H}
    (hwindow : 4 * (-deriv (fun mu : ℝ => D.dissipativeSkewPair.dualEnergyAtMass
        (V - ⟪D.one, V⟫_ℂ • D.one) mu) lambda) ≤
      K * D.dissipativeSkewPair.hMinusEnergy hlambda (V - ⟪D.one, V⟫_ℂ • D.one) *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda
          (V - ⟪D.one, V⟫_ℂ • D.one))) :
    D.dissipativeSkewPair.dualSkewEnergy hlambda V ≤
      K * D.dissipativeSkewPair.hMinusEnergy hlambda V *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V) := by
  apply dualSkewEnergy_le_of_derivativeWindow_off_jointKernel
    D.dissipativeSkewPair hlambda hK (norm_one D)
    (pair_symmetric_one D) (pair_skew_one D)
  · intro v
    have hice := norm_sq_skewPart_le_four_dirichletEnergy D v
    have hmass : 0 ≤ lambda * ‖v‖ ^ 2 := mul_nonneg hlambda.le (sq_nonneg _)
    rw [D.dissipativeSkewPair_hEnergy]
    exact hice.trans (by nlinarith)
  · exact hwindow


end SquareIce.InfiniteVolume.StationaryModel.ZeroModeWindow
