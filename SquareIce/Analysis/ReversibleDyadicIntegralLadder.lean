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

Exact mass-integral and normalized left-ladder inequalities for the reversible
resolvent and the actual square-ice massive response.
-/
import SquareIce.Analysis.ReversibleFiniteMassDefect
import SquareIce.Analysis.ActualSmallMassAssembly

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators
open Set MeasureTheory

noncomputable section

namespace SquareIce.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- Fundamental theorem of calculus for the reversible dual energy on a
strictly positive mass interval.  The derivative and all continuity facts come
from the proved resolvent equations, not from a spectral or smoothness premise. -/
theorem dualEnergy_sub_eq_intervalIntegral_norm_dualResolvent_sq
    {lambda mu : ℝ} (hmu : 0 < mu) (hmulambda : mu < lambda) (V : E) :
    P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda =
      ∫ nu in mu..lambda, ‖P.dualResolvent nu V‖ ^ 2 := by
  have huIcc : Set.uIcc mu lambda = Set.Icc mu lambda := Set.uIcc_of_le hmulambda.le
  have hpos : ∀ nu ∈ Set.uIcc mu lambda, 0 < nu := by
    intro nu hnu
    rw [huIcc] at hnu
    exact hmu.trans_le hnu.1
  have hderiv : ∀ nu ∈ Set.uIcc mu lambda,
      HasDerivAt (fun eta : ℝ => P.dualEnergyAtMass V eta)
        (-‖P.dualResolvent nu V‖ ^ 2) nu := by
    intro nu hnu
    have hd := P.hasDerivAt_dualEnergyAtMass (hpos nu hnu) V
    rw [P.dualResolvent_eq_hInverse (hpos nu hnu)]
    change HasDerivAt (fun eta : ℝ => P.dualEnergyAtMass V eta)
      (-‖(P.hEquiv (hpos nu hnu)).symm V‖ ^ 2) nu
    exact hd
  have hcontderiv : ContinuousOn
      (fun eta : ℝ => deriv (fun nu : ℝ => P.dualEnergyAtMass V nu) eta)
      (Set.uIcc mu lambda) := by
    intro nu hnu
    exact (P.hasDerivAt_deriv_dualEnergyAtMass (hpos nu hnu) V).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun nu : ℝ => -‖P.dualResolvent nu V‖ ^ 2)
      (Set.uIcc mu lambda) := by
    apply hcontderiv.congr
    intro nu hnu
    exact (P.deriv_dualEnergyAtMass_eq_neg_norm_dualResolvent_sq (hpos nu hnu) V).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    hcont.intervalIntegrable
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- The exact transition defect is the discrepancy between the mass integral
and its right-endpoint rectangle. -/
theorem intervalIntegral_norm_dualResolvent_sq_eq_rightRectangle_add_defect
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu)
    (hmulambda : mu < lambda) (V : E) :
    (∫ nu in mu..lambda, ‖P.dualResolvent nu V‖ ^ 2) =
      (lambda - mu) * ‖P.dualResolvent lambda V‖ ^ 2 +
        P.hEnergy mu (P.dualResolvent mu V - P.dualResolvent lambda V) := by
  rw [← P.dualEnergy_sub_eq_intervalIntegral_norm_dualResolvent_sq
    hmu hmulambda V]
  exact P.dualEnergy_sub_eq_mass_mul_norm_sq_add_defect hlambda hmu V

end SquareIce.Analysis.DissipativeSkewPair


namespace SquareIce.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- Coercivity makes the nonreversible resolvent quadratic form strictly
positive for every nonzero forcing. -/
theorem resolventQuadratic_pos {lambda : ℝ} (hlambda : 0 < lambda)
    {V : E} (hV : V ≠ 0) : 0 < P.resolventQuadratic hlambda V := by
  let x : E := (P.minusEquiv hlambda).symm V
  have hx : x ≠ 0 := by
    intro hx
    apply hV
    have h := P.minus_apply_inverse hlambda V
    change P.minus lambda x = V at h
    rw [← h, hx]
    simp
  have hxnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  exact (mul_pos hlambda hxnorm).trans_le (P.resolventQuadratic_lower hlambda V)

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.FullPlaneWalk

noncomputable section

variable (D : StationaryModel)

/-- Strict positivity of the literal physical massive response for nonzero
bounded observables. -/
theorem massiveResponse_pos {lambda : ℝ} (hlambda : 0 < lambda)
    {V : D.H} (hV : V ≠ 0) : 0 < D.massiveResponse hlambda V := by
  rw [D.massiveResponse_eq_two_schurResponse,
    ← D.dissipativeSkewPair.resolventQuadratic_eq_schurResponse]
  exact mul_pos zero_lt_two (D.dissipativeSkewPair.resolventQuadratic_pos hlambda hV)

/-- Response-normalized two-mass increment.  This is the exact Schur-trial
bound after the nonnegative transition defect is discarded; the mass factor
and actual factor-two response normalization are unchanged. -/
theorem massStep_mul_dualEnergy_responseAmplitude_le_four_dualEnergy_sub
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu)
    (hmulambda : mu < lambda) {V : D.H} (hV : V ≠ 0) :
    let P := D.dissipativeSkewPair
    (lambda - mu) * P.hMinusEnergy hlambda V *
        (2 * P.hMinusEnergy hlambda V / D.massiveResponse hlambda V - 1) ≤
      4 * (P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda) := by
  let P := D.dissipativeSkewPair
  let a : ℝ := P.hMinusEnergy hlambda V
  let R : ℝ := D.massiveResponse hlambda V
  let d : ℝ := lambda - mu
  let I : ℝ := P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda
  let e : ℝ := P.hEnergy mu (P.dualResolvent mu V - P.dualResolvent lambda V)
  have hR : 0 < R := D.massiveResponse_pos hlambda hV
  have he : 0 ≤ e := P.hEnergy_nonneg hmu.le _
  have htwo := D.two_mass_mul_dualEnergy_sq_le_massiveResponse_mul_twoMassDenominator
    hlambda hmu hmulambda V
  change 2 * d * a ^ 2 ≤ R * (d * a + 4 * I - 4 * e) at htwo
  have hRe : 0 ≤ R * e := mul_nonneg hR.le he
  have hpoly : d * a * (2 * a - R) ≤ 4 * R * I := by
    nlinarith [htwo, hRe]
  change d * a * (2 * a / R - 1) ≤ 4 * I
  calc
    d * a * (2 * a / R - 1) = (d * a * (2 * a - R)) / R := by
      field_simp [ne_of_gt hR]
    _ ≤ (4 * R * I) / R := div_le_div_of_nonneg_right hpoly hR.le
    _ = 4 * I := by field_simp [ne_of_gt hR]

/-- Mass-integral form of the normalized two-mass increment. -/
theorem massStep_mul_dualEnergy_responseAmplitude_le_four_intervalIntegral
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu)
    (hmulambda : mu < lambda) {V : D.H} (hV : V ≠ 0) :
    let P := D.dissipativeSkewPair
    (lambda - mu) * P.hMinusEnergy hlambda V *
        (2 * P.hMinusEnergy hlambda V / D.massiveResponse hlambda V - 1) ≤
      4 * ∫ nu in mu..lambda, ‖P.dualResolvent nu V‖ ^ 2 := by
  dsimp only
  rw [← D.dissipativeSkewPair.dualEnergy_sub_eq_intervalIntegral_norm_dualResolvent_sq
    hmu hmulambda V]
  exact D.massStep_mul_dualEnergy_responseAmplitude_le_four_dualEnergy_sub
    hlambda hmu hmulambda hV

/-- The normalized increments telescope along every strictly decreasing mass
ladder.  No scale-growth law or arbitrary left-increment constant is assumed. -/
theorem sum_massStep_mul_dualEnergy_responseAmplitude_le_four_dualEnergy_sub
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hmstep : ∀ n, m (n + 1) < m n)
    {V : D.H} (hV : V ≠ 0) (N : ℕ) :
    let P := D.dissipativeSkewPair
    (∑ n ∈ Finset.range N, (m n - m (n + 1)) * P.hMinusEnergy (hm n) V *
        (2 * P.hMinusEnergy (hm n) V / D.massiveResponse (hm n) V - 1)) ≤
      4 * (P.dualEnergyAtMass V (m N) - P.dualEnergyAtMass V (m 0)) := by
  let P := D.dissipativeSkewPair
  have hterm (n : ℕ) :
      (m n - m (n + 1)) * P.hMinusEnergy (hm n) V *
          (2 * P.hMinusEnergy (hm n) V / D.massiveResponse (hm n) V - 1) ≤
        4 * (P.dualEnergyAtMass V (m (n + 1)) - P.dualEnergyAtMass V (m n)) :=
    D.massStep_mul_dualEnergy_responseAmplitude_le_four_dualEnergy_sub
      (hm n) (hm (n + 1)) (hmstep n) hV
  change (∑ n ∈ Finset.range N, _) ≤ _
  calc
    (∑ n ∈ Finset.range N, (m n - m (n + 1)) * P.hMinusEnergy (hm n) V *
        (2 * P.hMinusEnergy (hm n) V / D.massiveResponse (hm n) V - 1)) ≤
        ∑ n ∈ Finset.range N,
          4 * (P.dualEnergyAtMass V (m (n + 1)) - P.dualEnergyAtMass V (m n)) :=
      Finset.sum_le_sum (fun n _ => hterm n)
    _ = 4 * (P.dualEnergyAtMass V (m N) - P.dualEnergyAtMass V (m 0)) := by
      rw [← Finset.mul_sum]
      exact congrArg (fun x : ℝ => 4 * x)
        (Finset.sum_range_sub (fun n => P.dualEnergyAtMass V (m n)) N)

/-- Concrete dyadic left-mass ladder.  The endpoint energies are at
`dyadicResponseMass N = (1/2)^N` and at mass one. -/
theorem dyadic_sum_massStep_mul_dualEnergy_responseAmplitude_le
    {V : D.H} (hV : V ≠ 0) (N : ℕ) :
    let P := D.dissipativeSkewPair
    (∑ n ∈ Finset.range N,
        (dyadicResponseMass n - dyadicResponseMass (n + 1)) *
          P.hMinusEnergy (dyadicResponseMass_pos n) V *
          (2 * P.hMinusEnergy (dyadicResponseMass_pos n) V /
            D.massiveResponse (dyadicResponseMass_pos n) V - 1)) ≤
      4 * (P.dualEnergyAtMass V (dyadicResponseMass N) -
        P.dualEnergyAtMass V 1) := by
  have hmstep : ∀ n, dyadicResponseMass (n + 1) < dyadicResponseMass n := by
    intro n
    rw [← dyadicResponseMass_ratio n]
    have h := dyadicResponseMass_pos n
    linarith
  have h := D.sum_massStep_mul_dualEnergy_responseAmplitude_le_four_dualEnergy_sub
    dyadicResponseMass dyadicResponseMass_pos hmstep hV N
  simpa only [dyadicResponseMass, pow_zero] using h

/-- Direct lower-energy form of the dyadic ladder.  Any later positive lower
estimate for the normalized response amplitudes therefore transfers
immediately to the physical reversible energy at `(1/2)^N`. -/
theorem dualEnergy_one_add_dyadicAmplitude_div_four_le
    {V : D.H} (hV : V ≠ 0) (N : ℕ) :
    let P := D.dissipativeSkewPair
    P.dualEnergyAtMass V 1 +
        (1 / 4 : ℝ) * (∑ n ∈ Finset.range N,
          (dyadicResponseMass n - dyadicResponseMass (n + 1)) *
            P.hMinusEnergy (dyadicResponseMass_pos n) V *
            (2 * P.hMinusEnergy (dyadicResponseMass_pos n) V /
              D.massiveResponse (dyadicResponseMass_pos n) V - 1)) ≤
      P.dualEnergyAtMass V (dyadicResponseMass N) := by
  have h := D.dyadic_sum_massStep_mul_dualEnergy_responseAmplitude_le hV N
  dsimp only at h ⊢
  linarith

end

end SquareIce.InfiniteVolume.StationaryModel
