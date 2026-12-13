/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Convexity of the reversible resolvent energy and finite-increment windows.

The second-derivative calculation is independent new code.  It uses the
self-adjoint dissipative/skew resolvent interface originally ported from
`nitromannitol/Lattice-Probability` at commit
`0b6994229ccf31047ae7b654ecbec59496594700` (Apache-2.0).  No spectral
measure, finite-dimensional approximation, or smoothness of a physical law
is assumed.  The finite-increment criteria are proved consequences of
convexity, not new hypotheses asserting the desired derivative bound.
-/
import SquareIce.Analysis.Reversible.ActualDualSkewLowWeight
import Mathlib.Analysis.Convex.Deriv

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct
open Set

noncomputable section

namespace SquareIce.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- The real inner product is the real part of the complex one, used here to
differentiate squared norms. -/
local instance resolventConvexityNormedSpaceReal : NormedSpace ℝ E :=
  NormedSpace.restrictScalars ℝ ℂ E
local instance resolventConvexityInnerProductSpaceReal : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E

/-- At positive mass the symmetric resolvent applied twice is inverted by one
application of `H`. -/
lemma H_dualResolvent_sq {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    P.H lambda (P.dualResolvent lambda (P.dualResolvent lambda V)) =
      P.dualResolvent lambda V := by
  rw [P.dualResolvent_eq_hInverse hlambda]
  change P.H lambda ((P.hEquiv hlambda).symm ((P.hEquiv hlambda).symm V)) =
    (P.hEquiv hlambda).symm V
  exact P.H_apply_inverse hlambda _

/-- The first derivative in the resolvent (rather than bounded-equivalence)
form used in the second-derivative calculation. -/
lemma deriv_dualEnergyAtMass_eq_neg_norm_dualResolvent_sq {lambda : ℝ}
    (hlambda : 0 < lambda) (V : E) :
    deriv (fun mu : ℝ => P.dualEnergyAtMass V mu) lambda =
      -‖P.dualResolvent lambda V‖ ^ 2 := by
  rw [P.deriv_dualEnergyAtMass hlambda V, P.dualResolvent_eq_hInverse hlambda]
  rfl

/-- The negative squared minimizer norm is differentiable, with derivative
expressed as a positive `H`-energy. -/
lemma hasDerivAt_neg_norm_dualResolvent_sq {lambda : ℝ} (hlambda : 0 < lambda)
    (V : E) :
    HasDerivAt (fun mu : ℝ => -‖P.dualResolvent mu V‖ ^ 2)
      (2 * P.hEnergy lambda (P.dualResolvent lambda (P.dualResolvent lambda V)))
      lambda := by
  let evalV : (E →L[ℂ] E) →L[ℝ] E :=
    (ContinuousLinearMap.apply ℂ E V).restrictScalars ℝ
  have happly : HasDerivAt (fun mu : ℝ => P.dualResolvent mu V)
      (-(P.dualResolvent lambda (P.dualResolvent lambda V))) lambda := by
    simpa [evalV, Function.comp_def] using!
      (evalV.hasFDerivAt.comp lambda
        (P.hasDerivAt_dualResolvent hlambda).hasFDerivAt).hasDerivAt
  have hnorm := happly.norm_sq
  have hneg := hnorm.neg
  change HasDerivAt (fun mu : ℝ => -‖P.dualResolvent mu V‖ ^ 2) _ lambda at hneg
  have hH := P.H_dualResolvent_sq hlambda V
  convert hneg using 1
  simp only [hEnergy, hH, real_inner_eq_re_inner, inner_neg_right]
  ring

/-- **Exact second derivative of the reversible dual energy.**  Its value is
twice the positive `H`-energy of the second resolvent image, hence no spectral
representation is needed to establish its sign. -/
theorem hasDerivAt_deriv_dualEnergyAtMass {lambda : ℝ} (hlambda : 0 < lambda)
    (V : E) :
    HasDerivAt (fun mu : ℝ => deriv (fun nu : ℝ => P.dualEnergyAtMass V nu) mu)
      (2 * P.hEnergy lambda (P.dualResolvent lambda (P.dualResolvent lambda V)))
      lambda := by
  apply (P.hasDerivAt_neg_norm_dualResolvent_sq hlambda V).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hlambda] with mu hmu
  exact P.deriv_dualEnergyAtMass_eq_neg_norm_dualResolvent_sq hmu V

/-- `deriv` form of the exact second derivative. -/
theorem deriv_deriv_dualEnergyAtMass {lambda : ℝ} (hlambda : 0 < lambda)
    (V : E) :
    deriv (fun mu : ℝ => deriv (fun nu : ℝ => P.dualEnergyAtMass V nu) mu) lambda =
      2 * P.hEnergy lambda (P.dualResolvent lambda (P.dualResolvent lambda V)) :=
  (P.hasDerivAt_deriv_dualEnergyAtMass hlambda V).deriv

/-- The reversible dual energy is convex on the entire positive mass
half-line. -/
theorem convexOn_dualEnergyAtMass (V : E) :
    ConvexOn ℝ (Ioi 0) (fun mu : ℝ => P.dualEnergyAtMass V mu) := by
  apply convexOn_of_deriv2_nonneg' (convex_Ioi 0)
  · intro mu hmu
    exact (P.hasDerivAt_dualEnergyAtMass hmu V).differentiableAt.differentiableWithinAt
  · intro mu hmu
    exact (P.hasDerivAt_deriv_dualEnergyAtMass hmu V).differentiableAt.differentiableWithinAt
  · intro mu hmu
    change 0 ≤ deriv (fun eta : ℝ =>
      deriv (fun nu : ℝ => P.dualEnergyAtMass V nu) eta) mu
    rw [P.deriv_deriv_dualEnergyAtMass hmu V]
    exact mul_nonneg (by norm_num) (P.hEnergy_nonneg hmu.le _)

/-- Convexity controls the negative pointwise derivative by a finite left
secant.  Both secant endpoints remain in the genuine positive-mass region. -/
theorem neg_deriv_dualEnergyAtMass_le_left_slope {lambda mu : ℝ}
    (hmu : 0 < mu) (hmulambda : mu < lambda) (V : E) :
    -deriv (fun nu : ℝ => P.dualEnergyAtMass V nu) lambda ≤
      (P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda) / (lambda - mu) := by
  have hlambda : 0 < lambda := hmu.trans hmulambda
  have hs := (P.convexOn_dualEnergyAtMass V).slope_le_deriv hmu hlambda hmulambda
    (P.hasDerivAt_dualEnergyAtMass hlambda V).differentiableAt
  rw [slope_def_field] at hs
  calc
    -deriv (fun nu : ℝ => P.dualEnergyAtMass V nu) lambda ≤
        -((P.dualEnergyAtMass V lambda - P.dualEnergyAtMass V mu) /
          (lambda - mu)) := neg_le_neg hs
    _ = (P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda) /
          (lambda - mu) := by ring

/-- A finite left-mass increment implies exactly the derivative low-weight
window consumed by `dualSkewEnergy_le_of_derivative_window`. -/
theorem four_mul_neg_deriv_le_of_left_increment {lambda mu K : ℝ}
    (hmu : 0 < mu) (hmulambda : mu < lambda) (V : E)
    (hincrement :
      4 * (P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda) ≤
        (lambda - mu) *
          (K * P.dualEnergyAtMass V lambda * Real.sqrt (P.dualEnergyAtMass V lambda))) :
    4 * (-deriv (fun nu : ℝ => P.dualEnergyAtMass V nu) lambda) ≤
      K * P.dualEnergyAtMass V lambda * Real.sqrt (P.dualEnergyAtMass V lambda) := by
  have hden : 0 < lambda - mu := sub_pos.mpr hmulambda
  have hsec := mul_le_mul_of_nonneg_left
    (P.neg_deriv_dualEnergyAtMass_le_left_slope hmu hmulambda V) (by norm_num : (0 : ℝ) ≤ 4)
  apply hsec.trans
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hden).2
  simpa [mul_comm] using hincrement

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.FullPlaneWalk

noncomputable section

variable (D : StationaryModel)

/-- Actual full-plane dual-skew estimate from a finite left-mass increment.
The increment is between two genuine reversible energies; no derivative bound
or `S ≤ K*a^(3/2)` estimate is assumed. -/
theorem dualSkewEnergy_le_of_leftIncrementWindow {lambda mu : ℝ}
    (hlambda : 0 < lambda) (hmu : 0 < mu) (hmulambda : mu < lambda)
    (V : D.H) {K : ℝ}
    (hincrement : 4 *
        (D.dissipativeSkewPair.dualEnergyAtMass V mu -
          D.dissipativeSkewPair.dualEnergyAtMass V lambda) ≤
      (lambda - mu) * (K * D.dissipativeSkewPair.dualEnergyAtMass V lambda *
        Real.sqrt (D.dissipativeSkewPair.dualEnergyAtMass V lambda))) :
    D.dissipativeSkewPair.dualSkewEnergy hlambda V ≤
      K * D.dissipativeSkewPair.hMinusEnergy hlambda V *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V) := by
  apply D.dualSkewEnergy_le_of_derivative_window hlambda V
  have hwindow := D.dissipativeSkewPair.four_mul_neg_deriv_le_of_left_increment
    hmu hmulambda V hincrement
  simpa only [D.dissipativeSkewPair.dualEnergyAtMass_eq_hMinusEnergy hlambda V]
    using hwindow

/-- Actual-response consequence of a finite reversible left-mass increment. -/
theorem sqrt_dualEnergy_div_le_massiveResponse_of_leftIncrementWindow
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu) (hmulambda : mu < lambda)
    (V : D.H) {K : ℝ} (hK : 0 ≤ K)
    (ha1 : 1 ≤ D.dissipativeSkewPair.hMinusEnergy hlambda V)
    (hincrement : 4 *
        (D.dissipativeSkewPair.dualEnergyAtMass V mu -
          D.dissipativeSkewPair.dualEnergyAtMass V lambda) ≤
      (lambda - mu) * (K * D.dissipativeSkewPair.dualEnergyAtMass V lambda *
        Real.sqrt (D.dissipativeSkewPair.dualEnergyAtMass V lambda))) :
    2 * Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V) / (1 + K) ≤
      D.massiveResponse hlambda V := by
  exact D.sqrt_dualEnergy_div_le_massiveResponse hlambda V hK ha1
    (D.dualSkewEnergy_le_of_leftIncrementWindow hlambda hmu hmulambda V hincrement)

/-- Two-axis actual-response assembly from finite left-mass increments.  The
lower dual-energy window and scale-one premise remain explicit; this is not a
small-mass asymptotic or an upper-response estimate. -/
theorem sqrt_mul_le_massiveResponseTrace_of_leftIncrementWindow
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu) (hmulambda : mu < lambda)
    {c L K : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (ha1 : ∀ i : Axis, 1 ≤ D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i))
    (hca : ∀ i : Axis, c * L ≤ D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i))
    (hincrement : ∀ i : Axis, 4 *
        (D.dissipativeSkewPair.dualEnergyAtMass (D.phi i) mu -
          D.dissipativeSkewPair.dualEnergyAtMass (D.phi i) lambda) ≤
      (lambda - mu) *
        (K * D.dissipativeSkewPair.dualEnergyAtMass (D.phi i) lambda *
          Real.sqrt (D.dissipativeSkewPair.dualEnergyAtMass (D.phi i) lambda))) :
    2 + (4 * Real.sqrt c / (1 + K)) * Real.sqrt L ≤
      massiveResponseTrace D hlambda := by
  exact D.sqrt_mul_le_massiveResponseTrace_of_dualEnergy hlambda hc hL hK ha1 hca
    (fun i => D.dualSkewEnergy_le_of_leftIncrementWindow hlambda hmu hmulambda
      (D.phi i) (hincrement i))

end

end SquareIce.InfiniteVolume.StationaryModel
