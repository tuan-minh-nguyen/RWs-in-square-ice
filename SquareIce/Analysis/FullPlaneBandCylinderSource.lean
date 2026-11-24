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

Positive local cylinders and quantitative original-source response floors.
-/

import SquareIce.Analysis.ReversibleSourceLargeMassFloor

/-!
# Original physical source from a positive local skew witness

The only probabilistic input is positive mass for one explicit admissible
square-ice configuration.  Under that local finite-energy condition, the
original physical horizontal forcing has nonzero skew part.  Existing
resolvent estimates then give nonzero reversible-minimizer sources past an
explicit large-mass threshold.  At twice that threshold we obtain a
half-norm source lower bound and polynomial lower floors for the dual-skew
energy and the normalized physical response amplitude.

This is an original-`phi 0` result about the reversible-minimizer source,
not a theorem about the skew-derived forcing `A(phi 0)`.  It is not a
small-mass response window, a DKKLM/Gibbs-law identification, or a proof of
`MainMomentStatement` or `qip`.  Positivity of the witness cylinder under
any particular full-plane law remains an explicit hypothesis.
-/

open ComplexConjugate InnerProductSpace RCLike MeasureTheory
open scoped ComplexConjugate InnerProduct BigOperators ENNReal

noncomputable section

namespace SquareIce.Analysis.FullPlaneBandCylinderSource

open SquareIce SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew
open SquareIce.TorusLimit SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.ReversibleSourceLargeMass

/-- Positive mass of any environment with nonzero direct skew drift is a
primitive certificate that the corresponding physical `L²` skew vector is
nonzero. -/
theorem skewPart_phi_ne_zero_of_positive_witness
    (D : StationaryModel) (i : Axis) (η : Environment)
    (hη : directSkewDrift i η ≠ 0) (hpos : 0 < D.π {η}) :
    D.skewPart (D.phi i) ≠ 0 := by
  intro hzero
  have hs : D.skewPart (D.phi i) =ᵐ[D.π] (fun _ => (0 : ℂ)) := by
    rw [hzero]
    exact Lp.coeFn_zero ℂ 2 D.π
  have hae : directSkewDrift i =ᵐ[D.π] 0 :=
    (coeFn_skewPart_phi D i).symm.trans hs
  change ∀ᵐ ω ∂D.π, directSkewDrift i ω = 0 at hae
  rw [ae_iff] at hae
  have hsingleton : D.π {η} = 0 := by
    apply measure_mono_null (Set.singleton_subset_iff.mpr ?_) hae
    exact hη
  exact (ne_of_gt hpos) hsingleton

/-- Positive mass for the explicit local skew witness forces the original
horizontal physical drift to have nonzero skew part.  No full model law is
assumed beyond the `StationaryModel` structure and this cylinder condition. -/
theorem skewPart_phi_zero_ne_zero_of_bandCylinderPositive
    (D : StationaryModel)
    (hband : 0 < D.π {periodicLift bandEnvironment}) :
    D.skewPart (D.phi 0) ≠ 0 := by
  apply skewPart_phi_ne_zero_of_positive_witness D 0
    (periodicLift bandEnvironment) _ hband
  rw [directSkewDrift_bandEnvironment]
  exact one_ne_zero

/-- The ordinary physical forcing is nonzero whenever the local skew witness
has positive mass. -/
theorem phi_zero_ne_zero_of_bandCylinderPositive
    (D : StationaryModel)
    (hband : 0 < D.π {periodicLift bandEnvironment}) :
    D.phi 0 ≠ 0 := by
  intro hzero
  apply skewPart_phi_zero_ne_zero_of_bandCylinderPositive D hband
  rw [hzero, map_zero]

/-- The original reversible-minimizer source is nonzero past the explicit
first-order resolvent threshold from `ReversibleSourceLargeMassFloor`. -/
theorem original_reversibleSource_ne_zero_of_large_mass
    (D : StationaryModel)
    (hband : 0 < D.π {periodicLift bandEnvironment})
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hlarge : skewSourceLargeMassThreshold
      D.dissipativeSkewPair (D.phi 0) ≤ lambda) :
    D.skewPart
      ((D.dissipativeSkewPair.hEquiv hlambda).symm (D.phi 0)) ≠ 0 := by
  exact skew_reversibleMinimizer_ne_zero_of_large_mass
    D.dissipativeSkewPair (D.phi 0)
    (skewPart_phi_zero_ne_zero_of_bandCylinderPositive D hband)
    hlambda hlarge

/-- The original physical forcing has strictly positive dual-skew energy
past the explicit large-mass threshold. -/
theorem original_dualSkewEnergy_pos_of_large_mass
    (D : StationaryModel)
    (hband : 0 < D.π {periodicLift bandEnvironment})
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hlarge : skewSourceLargeMassThreshold
      D.dissipativeSkewPair (D.phi 0) ≤ lambda) :
    0 < D.dissipativeSkewPair.dualSkewEnergy hlambda (D.phi 0) := by
  exact (D.dissipativeSkewPair.dualSkewEnergy_pos_iff_skew_reversibleMinimizer_ne_zero
    hlambda (D.phi 0)).2
    (original_reversibleSource_ne_zero_of_large_mass D hband hlambda hlarge)

/-- The normalized physical response amplitude is strictly positive past the
explicit threshold.  This retains the full/reversible-minimizer distinction. -/
theorem original_responseAmplitude_pos_of_large_mass
    (D : StationaryModel)
    (hband : 0 < D.π {periodicLift bandEnvironment})
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hlarge : skewSourceLargeMassThreshold
      D.dissipativeSkewPair (D.phi 0) ≤ lambda) :
    0 < 2 * D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 0) /
      D.massiveResponse hlambda (D.phi 0) - 1 := by
  exact D.dualEnergy_responseAmplitude_pos_of_dualSkewEnergy_pos hlambda
    (phi_zero_ne_zero_of_bandCylinderPositive D hband)
    (original_dualSkewEnergy_pos_of_large_mass D hband hlambda hlarge)

/-- At twice the native threshold, half the original skew-drift norm is a
lower bound for the mass-scaled reversible-minimizer source norm. -/
theorem original_reversibleSource_half_norm_lower
    (D : StationaryModel)
    (hband : 0 < D.π {periodicLift bandEnvironment})
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hlarge : 2 * skewSourceLargeMassThreshold
      D.dissipativeSkewPair (D.phi 0) ≤ lambda) :
    ‖D.skewPart (D.phi 0)‖ / 2 ≤
      lambda * ‖D.skewPart
        ((D.dissipativeSkewPair.hEquiv hlambda).symm (D.phi 0))‖ := by
  let P := D.dissipativeSkewPair
  let V := D.phi 0
  let u := P.A ((P.hEquiv hlambda).symm V)
  let C : ℝ := ‖P.A‖ * ‖P.S‖ * ‖V‖
  have hAV : P.A V ≠ 0 := by
    change D.skewPart (D.phi 0) ≠ 0
    exact skewPart_phi_zero_ne_zero_of_bandCylinderPositive D hband
  have hAVpos : 0 < ‖P.A V‖ := norm_pos_iff.mpr hAV
  have hthreshold : C / ‖P.A V‖ < lambda / 2 := by
    calc
      C / ‖P.A V‖ < skewSourceLargeMassThreshold P V := by
        dsimp [C, skewSourceLargeMassThreshold]
        linarith
      _ ≤ lambda / 2 := by
        change 2 * skewSourceLargeMassThreshold D.dissipativeSkewPair (D.phi 0) ≤
          lambda at hlarge
        linarith
  have hC : C * lambda⁻¹ < ‖P.A V‖ / 2 := by
    have hlt : C < (lambda / 2) * ‖P.A V‖ :=
      (div_lt_iff₀ hAVpos).mp hthreshold
    calc
      C * lambda⁻¹ < ((lambda / 2) * ‖P.A V‖) * lambda⁻¹ :=
        mul_lt_mul_of_pos_right hlt (inv_pos.mpr hlambda)
      _ = ‖P.A V‖ / 2 := by
        field_simp [hlambda.ne']
  have hbase := scaled_skew_reversibleMinimizer_norm_lower P hlambda V
  have hbase' : ‖P.A V‖ - C * lambda⁻¹ ≤ lambda * ‖u‖ := by
    simpa only [C, mul_assoc, mul_left_comm, mul_comm] using hbase
  change ‖P.A V‖ / 2 ≤ lambda * ‖u‖
  linarith

/-- Quantitative dual-skew floor at twice the native threshold.  The source
norm in the numerator is that of the original physical skew drift, not a
postulated positive-source or logarithmic response premise. -/
theorem original_dualSkewEnergy_floor_of_double_large_mass
    (D : StationaryModel)
    (hband : 0 < D.π {periodicLift bandEnvironment})
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hlarge : 2 * skewSourceLargeMassThreshold
      D.dissipativeSkewPair (D.phi 0) ≤ lambda) :
    ‖D.skewPart (D.phi 0)‖ ^ 2 /
        (4 * lambda * (lambda + ‖D.dissipativeSkewPair.S‖) ^ 2) ≤
      D.dissipativeSkewPair.dualSkewEnergy hlambda (D.phi 0) := by
  let P := D.dissipativeSkewPair
  let V := D.phi 0
  let u := P.A ((P.hEquiv hlambda).symm V)
  let B : ℝ := lambda + ‖P.S‖
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hhalf := original_reversibleSource_half_norm_lower D hband hlambda hlarge
  change ‖P.A V‖ / 2 ≤ lambda * ‖u‖ at hhalf
  have hnonneg : 0 ≤ ‖P.A V‖ / 2 := by positivity
  have hSnonneg : 0 ≤ lambda * ‖u‖ := mul_nonneg hlambda.le (norm_nonneg _)
  have hsq : (‖P.A V‖ / 2) ^ 2 ≤ (lambda * ‖u‖) ^ 2 :=
    (sq_le_sq₀ hnonneg hSnonneg).2 hhalf
  have hbase := mass_mul_source_norm_sq_div_le_dualSkewEnergy P hlambda V
  change lambda * ‖u‖ ^ 2 / B ^ 2 ≤ P.dualSkewEnergy hlambda V at hbase
  change ‖P.A V‖ ^ 2 / (4 * lambda * B ^ 2) ≤ P.dualSkewEnergy hlambda V
  apply le_trans ?_ hbase
  rw [← div_div]
  apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hB)).2
  calc
    ‖P.A V‖ ^ 2 / (4 * lambda) = (‖P.A V‖ / 2) ^ 2 / lambda := by
      field_simp [hlambda.ne']
      ring
    _ ≤ (lambda * ‖u‖) ^ 2 / lambda :=
      div_le_div_of_nonneg_right hsq hlambda.le
    _ = lambda * ‖u‖ ^ 2 := by
      field_simp [hlambda.ne']

/-- Polynomial lower floor for the normalized physical response amplitude at
twice the native threshold.  This is not a small-mass estimate: its utility
is the explicit dependence on the original skew-drift norm and native model
operator norms. -/
theorem original_responseAmplitude_floor_of_double_large_mass
    (D : StationaryModel)
    (hband : 0 < D.π {periodicLift bandEnvironment})
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hlarge : 2 * skewSourceLargeMassThreshold
      D.dissipativeSkewPair (D.phi 0) ≤ lambda) :
    (lambda ^ 2 * ‖D.skewPart (D.phi 0)‖ ^ 2 / 4) /
        ((lambda + ‖D.dissipativeSkewPair.S‖) ^ 2 *
          ((lambda + ‖D.dissipativeSkewPair.S‖ + 2 * Real.sqrt lambda) ^ 2 *
            ‖D.phi 0‖ ^ 2)) ≤
      2 * D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 0) /
        D.massiveResponse hlambda (D.phi 0) - 1 := by
  let P := D.dissipativeSkewPair
  let V := D.phi 0
  let u := P.A ((P.hEquiv hlambda).symm V)
  let B : ℝ := lambda + ‖P.S‖
  let K : ℝ := lambda + ‖P.S‖ + 2 * Real.sqrt lambda
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hV : V ≠ 0 := by
    simpa only [V] using phi_zero_ne_zero_of_bandCylinderPositive D hband
  have hVnorm : 0 < ‖V‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hV)
  have hhalf := original_reversibleSource_half_norm_lower D hband hlambda hlarge
  change ‖P.A V‖ / 2 ≤ lambda * ‖u‖ at hhalf
  have hsq : (‖P.A V‖ / 2) ^ 2 ≤ (lambda * ‖u‖) ^ 2 :=
    (sq_le_sq₀ (by positivity) (mul_nonneg hlambda.le (norm_nonneg _))).2 hhalf
  have hnum : lambda ^ 2 * ‖P.A V‖ ^ 2 / 4 ≤ lambda ^ 4 * ‖u‖ ^ 2 := by
    calc
      lambda ^ 2 * ‖P.A V‖ ^ 2 / 4 = lambda ^ 2 * (‖P.A V‖ / 2) ^ 2 := by ring
      _ ≤ lambda ^ 2 * (lambda * ‖u‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg lambda)
      _ = lambda ^ 4 * ‖u‖ ^ 2 := by ring
  have hbase := source_norm_responseAmplitude_floor D hlambda hV
  change lambda ^ 4 * ‖u‖ ^ 2 / (B ^ 2 * (K ^ 2 * ‖V‖ ^ 2)) ≤
    2 * P.hMinusEnergy hlambda V / D.massiveResponse hlambda V - 1 at hbase
  change (lambda ^ 2 * ‖P.A V‖ ^ 2 / 4) / (B ^ 2 * (K ^ 2 * ‖V‖ ^ 2)) ≤ _
  exact (div_le_div_of_nonneg_right hnum
    (mul_nonneg (sq_nonneg B) (mul_nonneg (sq_nonneg K) (sq_nonneg ‖V‖)))).trans hbase

end SquareIce.Analysis.FullPlaneBandCylinderSource
