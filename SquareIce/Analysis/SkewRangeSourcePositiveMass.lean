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

Skew-range forcings have nonzero reversible sources at every positive mass.
-/
import SquareIce.Analysis.ReversibleSourceLargeMassFloor

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- Coercivity and boundedness of `H = lambda I - S` give a lower bound for
the reversible dual energy of every forcing. -/
theorem mass_mul_norm_sq_div_add_opNorm_sq_le_hMinusEnergy
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    lambda * ‖V‖ ^ 2 / (lambda + ‖P.S‖) ^ 2 ≤ P.hMinusEnergy hlambda V := by
  let y : E := (P.hEquiv hlambda).symm V
  let B : ℝ := lambda + ‖P.S‖
  have hB : 0 < B := add_pos_of_pos_of_nonneg hlambda (norm_nonneg _)
  have hHy : P.H lambda y = V := P.H_apply_inverse hlambda V
  have hnorm : ‖V‖ ≤ B * ‖y‖ := by
    rw [← hHy]
    exact P.norm_H_apply_le_add_opNorm hlambda y
  have hnormsq : ‖V‖ ^ 2 ≤ B ^ 2 * ‖y‖ ^ 2 := by
    calc
      ‖V‖ ^ 2 ≤ (B * ‖y‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB.le (norm_nonneg _))).2 hnorm
      _ = B ^ 2 * ‖y‖ ^ 2 := by ring
  have henergy : P.hMinusEnergy hlambda V = P.hEnergy lambda y := by
    exact P.hMinusEnergy_eq_hEnergy_inverse hlambda V
  apply (div_le_iff₀ (sq_pos_of_pos hB)).2
  calc
    lambda * ‖V‖ ^ 2 ≤ lambda * (B ^ 2 * ‖y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hnormsq hlambda.le
    _ = B ^ 2 * (lambda * ‖y‖ ^ 2) := by ring
    _ ≤ B ^ 2 * P.hEnergy lambda y :=
      mul_le_mul_of_nonneg_left (P.hEnergy_lower lambda y) (sq_nonneg B)
    _ = P.hMinusEnergy hlambda V * B ^ 2 := by rw [henergy]; ring

/-- The reversible dual energy is definite, not merely nonnegative. -/
theorem hMinusEnergy_pos_of_ne_zero {lambda : ℝ} (hlambda : 0 < lambda)
    {V : E} (hV : V ≠ 0) : 0 < P.hMinusEnergy hlambda V := by
  apply lt_of_le_of_ne (P.hMinusEnergy_nonneg hlambda V)
  intro hzero
  apply hV
  exact (P.hMinusEnergy_eq_zero_iff hlambda V).1 hzero.symm

/-- Testing a skew-derived reversible source against its skew potential gives
exactly the negative reversible dual energy of the forcing. -/
theorem inner_skew_reversibleMinimizer_skewPotential
    {lambda : ℝ} (hlambda : 0 < lambda) (W : E) :
    ⟪P.A ((P.hEquiv hlambda).symm (P.A W)), W⟫_ℂ =
      -⟪P.A W, (P.hEquiv hlambda).symm (P.A W)⟫_ℂ := by
  exact P.inner_skew_reversibleMinimizer_eq_neg_inner_source hlambda (P.A W) W

/-- Quantitative all-mass source floor for a forcing with a genuine `L²` skew
potential.  The denominator is the norm of that potential, not a spectral or
response-window input. -/
theorem dualEnergy_div_skewPotential_norm_le_sourceNorm
    {lambda : ℝ} (hlambda : 0 < lambda) {W : E} (hW : W ≠ 0) :
    P.hMinusEnergy hlambda (P.A W) / ‖W‖ ≤
      ‖P.A ((P.hEquiv hlambda).symm (P.A W))‖ := by
  let F : E := P.A ((P.hEquiv hlambda).symm (P.A W))
  let a : ℝ := P.hMinusEnergy hlambda (P.A W)
  have hWnorm : 0 < ‖W‖ := norm_pos_iff.mpr hW
  have hid : re ⟪F, W⟫_ℂ = -a := by
    dsimp [F, a]
    change RCLike.re (K := ℂ) _ = -(RCLike.re (K := ℂ) _)
    rw [P.inner_skew_reversibleMinimizer_skewPotential hlambda W]
    simp
  have hcs := re_inner_le_norm (𝕜 := ℂ) (-F) W
  simp only [inner_neg_left, map_neg, norm_neg] at hcs
  change a / ‖W‖ ≤ ‖F‖
  apply (div_le_iff₀ hWnorm).2
  change a ≤ ‖F‖ * ‖W‖
  rw [hid] at hcs
  linarith

/-- A nonzero skew-range forcing has nonzero reversible-minimizer source at
every positive mass, including arbitrarily small masses. -/
theorem skew_reversibleMinimizer_skewPotential_ne_zero
    {lambda : ℝ} (hlambda : 0 < lambda) {W : E} (hAW : P.A W ≠ 0) :
    P.A ((P.hEquiv hlambda).symm (P.A W)) ≠ 0 := by
  have hW : W ≠ 0 := by
    intro hW
    apply hAW
    rw [hW, map_zero]
  have hlower := P.dualEnergy_div_skewPotential_norm_le_sourceNorm hlambda hW
  have ha : 0 < P.hMinusEnergy hlambda (P.A W) :=
    P.hMinusEnergy_pos_of_ne_zero hlambda hAW
  have hpos : 0 < P.hMinusEnergy hlambda (P.A W) / ‖W‖ :=
    div_pos ha (norm_pos_iff.mpr hW)
  intro hzero
  rw [hzero, norm_zero] at hlower
  linarith

/-- Consequently the dual-skew energy of a nonzero skew-range forcing is
strictly positive at every positive mass. -/
theorem dualSkewEnergy_pos_skewPotential
    {lambda : ℝ} (hlambda : 0 < lambda) {W : E} (hAW : P.A W ≠ 0) :
    0 < P.dualSkewEnergy hlambda (P.A W) := by
  exact (P.dualSkewEnergy_pos_iff_skew_reversibleMinimizer_ne_zero
    hlambda (P.A W)).2 (P.skew_reversibleMinimizer_skewPotential_ne_zero hlambda hAW)

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.FullPlaneWalk

variable (D : StationaryModel)

/-- Actual stationary-model response for a forcing that has a true `H`-space
skew potential.  This theorem does not assert that the physical drift itself
has such a potential. -/
theorem skew_range_dualSkewEnergy_pos {lambda : ℝ} (hlambda : 0 < lambda)
    {W : D.H} (hW : D.skewPart W ≠ 0) :
    0 < D.dissipativeSkewPair.dualSkewEnergy hlambda (D.skewPart W) := by
  exact D.dissipativeSkewPair.dualSkewEnergy_pos_skewPotential hlambda hW

/-- Strict response amplitude at every positive mass for a nonzero skew-range
forcing.  Full and reversible minimizers remain distinct in the proof. -/
theorem skew_range_responseAmplitude_pos {lambda : ℝ} (hlambda : 0 < lambda)
    {W : D.H} (hW : D.skewPart W ≠ 0) :
    0 < 2 * D.dissipativeSkewPair.hMinusEnergy hlambda (D.skewPart W) /
      D.massiveResponse hlambda (D.skewPart W) - 1 := by
  exact D.dualEnergy_responseAmplitude_pos_of_dualSkewEnergy_pos hlambda hW
    (D.skew_range_dualSkewEnergy_pos hlambda hW)

/-- An explicit rational response-amplitude floor for a skew-range forcing.
For small mass its numerator is `lambda^6`; all physical operator and potential
factors remain in the denominator. -/
theorem skew_range_responseAmplitude_floor {lambda : ℝ} (hlambda : 0 < lambda)
    {W : D.H} (hW : D.skewPart W ≠ 0) :
    lambda ^ 6 * ‖D.skewPart W‖ ^ 2 /
        ((lambda + ‖D.dissipativeSkewPair.S‖) ^ 6 *
          ((lambda + ‖D.dissipativeSkewPair.S‖ + 2 * Real.sqrt lambda) ^ 2 *
            ‖W‖ ^ 2)) ≤
      2 * D.dissipativeSkewPair.hMinusEnergy hlambda (D.skewPart W) /
        D.massiveResponse hlambda (D.skewPart W) - 1 := by
  let P := D.dissipativeSkewPair
  let V : D.H := D.skewPart W
  let F : D.H := D.skewPart ((P.hEquiv hlambda).symm V)
  let B : ℝ := lambda + ‖P.S‖
  let K : ℝ := lambda + ‖P.S‖ + 2 * Real.sqrt lambda
  let q : ℝ := (lambda * ‖V‖ ^ 2 / B ^ 2) / ‖W‖
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hWnorm : 0 < ‖W‖ := by
    apply norm_pos_iff.mpr
    intro hzero
    apply hW
    rw [hzero, map_zero]
  have hVnorm : 0 < ‖V‖ := norm_pos_iff.mpr hW
  have hWsq : 0 < ‖W‖ ^ 2 := sq_pos_of_pos hWnorm
  have hVsq : 0 < ‖V‖ ^ 2 := sq_pos_of_pos hVnorm
  have hdual := P.mass_mul_norm_sq_div_add_opNorm_sq_le_hMinusEnergy hlambda V
  change lambda * ‖V‖ ^ 2 / B ^ 2 ≤ P.hMinusEnergy hlambda V at hdual
  have hsource := P.dualEnergy_div_skewPotential_norm_le_sourceNorm hlambda
    (show W ≠ 0 from norm_pos_iff.mp hWnorm)
  change P.hMinusEnergy hlambda V / ‖W‖ ≤ ‖F‖ at hsource
  have hq : q ≤ ‖F‖ := by
    exact (div_le_div_of_nonneg_right hdual (norm_nonneg W)).trans hsource
  have hq0 : 0 ≤ q := by
    dsimp [q]
    positivity
  have hqsq : q ^ 2 ≤ ‖F‖ ^ 2 :=
    (sq_le_sq₀ hq0 (norm_nonneg F)).2 hq
  have hbase := ReversibleSourceLargeMass.source_norm_responseAmplitude_floor D hlambda hW
  change lambda ^ 4 * ‖F‖ ^ 2 / (B ^ 2 * (K ^ 2 * ‖V‖ ^ 2)) ≤
    2 * P.hMinusEnergy hlambda V / D.massiveResponse hlambda V - 1 at hbase
  have hnum : lambda ^ 4 * q ^ 2 ≤ lambda ^ 4 * ‖F‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hqsq (by positivity)
  have hdiv := div_le_div_of_nonneg_right hnum
    (mul_nonneg (sq_nonneg B) (mul_nonneg (sq_nonneg K) (sq_nonneg ‖V‖)))
  change lambda ^ 6 * ‖V‖ ^ 2 / (B ^ 6 * (K ^ 2 * ‖W‖ ^ 2)) ≤
    2 * P.hMinusEnergy hlambda V / D.massiveResponse hlambda V - 1
  calc
    lambda ^ 6 * ‖V‖ ^ 2 / (B ^ 6 * (K ^ 2 * ‖W‖ ^ 2)) =
        lambda ^ 4 * q ^ 2 / (B ^ 2 * (K ^ 2 * ‖V‖ ^ 2)) := by
      dsimp [q]
      field_simp [hB.ne', hK.ne', hWsq.ne', hVsq.ne']
    _ ≤ lambda ^ 4 * ‖F‖ ^ 2 / (B ^ 2 * (K ^ 2 * ‖V‖ ^ 2)) := hdiv
    _ ≤ _ := hbase

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.Analysis.SkewRangeSourcePositiveMass

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.ReversibleSourceLargeMass
open InfiniteVolume.StationaryModel

/-- On the actual uniform `3 × 3` ice torus, the nonzero skew-derived forcing
`A(phi 0)` has positive dual-skew energy at every positive mass. -/
theorem finiteVolume_three_skewDerived_dualSkewEnergy_pos
    {lambda : ℝ} (hlambda : 0 < lambda) :
    0 < (finiteVolumeStationaryModel 3).dissipativeSkewPair.dualSkewEnergy
      hlambda ((finiteVolumeStationaryModel 3).skewPart
        ((finiteVolumeStationaryModel 3).phi 0)) := by
  exact (finiteVolumeStationaryModel 3).skew_range_dualSkewEnergy_pos hlambda
    finiteVolume_three_skewPart_phi_zero_ne_zero

/-- The corresponding actual periodic response amplitude is strictly positive
at every positive mass.  This is a response to `A(phi 0)`, not to `phi 0`. -/
theorem finiteVolume_three_skewDerived_responseAmplitude_pos
    {lambda : ℝ} (hlambda : 0 < lambda) :
    0 < 2 * (finiteVolumeStationaryModel 3).dissipativeSkewPair.hMinusEnergy
        hlambda ((finiteVolumeStationaryModel 3).skewPart
          ((finiteVolumeStationaryModel 3).phi 0)) /
      (finiteVolumeStationaryModel 3).massiveResponse hlambda
        ((finiteVolumeStationaryModel 3).skewPart
          ((finiteVolumeStationaryModel 3).phi 0)) - 1 := by
  exact (finiteVolumeStationaryModel 3).skew_range_responseAmplitude_pos hlambda
    finiteVolume_three_skewPart_phi_zero_ne_zero

end SquareIce.Analysis.SkewRangeSourcePositiveMass
