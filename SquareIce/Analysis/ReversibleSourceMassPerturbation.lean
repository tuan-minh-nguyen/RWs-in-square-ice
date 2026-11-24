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

Finite-mass propagation of the original reversible-minimizer source.
-/
import SquareIce.Analysis.FullPlaneLocalBandSource
import SquareIce.Analysis.ReversibleFiniteMassDefect

/-!
# A finite-mass source and response window

The large-mass estimate for the original physical drift is propagated to
neighbouring positive masses by the exact symmetric-resolvent identity.  The
new bounds concern the source at the reversible minimizer and the response at
the full minimizer separately.  They use no singleton-environment premise and
no logarithmic response hypothesis.  The resulting window is finite and
explicit; it is not a small-mass asymptotic, a Gibbs-support proof, or a proof
of `qip`/`MainMomentStatement`.
-/

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.Analysis.DissipativeSkewPair

open SquareIce.Analysis
open SquareIce.Analysis.ReversibleSourceLargeMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- A two-mass Lipschitz estimate for the literal skew field at the reversible
minimizer.  The denominator contains both positive masses; no derivative or
spectral representation is used. -/
theorem norm_skew_reversibleMinimizer_sub_le_of_two_masses
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu) (V : E) :
    ‖P.A ((P.hEquiv hmu).symm V) - P.A ((P.hEquiv hlambda).symm V)‖ ≤
      |lambda - mu| * mu⁻¹ * lambda⁻¹ * ‖P.A‖ * ‖V‖ := by
  let x : E := (P.hEquiv hmu).symm V
  let y : E := (P.hEquiv hlambda).symm V
  let z : E := ((lambda - mu : ℝ) : ℂ) • y
  have hdiff : P.H mu (x - y) = z := by
    have h := P.H_sub_dualResolvent_apply hlambda hmu V
    rw [P.dualResolvent_eq_hInverse hmu, P.dualResolvent_eq_hInverse hlambda] at h
    exact h
  have hxinv : (P.hEquiv hmu).symm z = x - y := by
    apply (P.H_bijective hmu).1
    rw [P.H_apply_inverse]
    exact hdiff.symm
  have hnorm := norm_hInverse_le P hmu z
  rw [hxinv] at hnorm
  have hy : ‖y‖ ≤ lambda⁻¹ * ‖V‖ := norm_hInverse_le P hlambda V
  have hz : ‖z‖ = |lambda - mu| * ‖y‖ := by
    simp [z, norm_smul]
  have hzbound : mu⁻¹ * ‖z‖ ≤
      mu⁻¹ * (|lambda - mu| * (lambda⁻¹ * ‖V‖)) := by
    rw [hz]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _)) (inv_nonneg.mpr hmu.le)
  change ‖P.A x - P.A y‖ ≤ _
  rw [← map_sub]
  calc
    ‖P.A (x - y)‖ ≤ ‖P.A‖ * ‖x - y‖ := P.A.le_opNorm _
    _ ≤ ‖P.A‖ * (mu⁻¹ * ‖z‖) :=
      mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ ≤ ‖P.A‖ * (mu⁻¹ * (|lambda - mu| * (lambda⁻¹ * ‖V‖))) :=
      mul_le_mul_of_nonneg_left hzbound (norm_nonneg _)
    _ = |lambda - mu| * mu⁻¹ * lambda⁻¹ * ‖P.A‖ * ‖V‖ := by ring

/-- At twice the native large-mass threshold, the mass-scaled reversible
source retains half the primitive skew-forcing norm.  This proof needs only
`A V ≠ 0`; in particular it has no positive-singleton hypothesis. -/
theorem scaled_skew_reversibleMinimizer_half_norm_lower
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) (hAV : P.A V ≠ 0)
    (hlarge : 2 * skewSourceLargeMassThreshold P V ≤ lambda) :
    ‖P.A V‖ / 2 ≤ lambda * ‖P.A ((P.hEquiv hlambda).symm V)‖ := by
  let C : ℝ := ‖P.A‖ * ‖P.S‖ * ‖V‖
  have hAVpos : 0 < ‖P.A V‖ := norm_pos_iff.mpr hAV
  have hthreshold : C / ‖P.A V‖ < lambda / 2 := by
    calc
      C / ‖P.A V‖ < skewSourceLargeMassThreshold P V := by
        dsimp [C, skewSourceLargeMassThreshold]
        linarith
      _ ≤ lambda / 2 := by linarith
  have hC : C * lambda⁻¹ < ‖P.A V‖ / 2 := by
    have hlt : C < (lambda / 2) * ‖P.A V‖ :=
      (div_lt_iff₀ hAVpos).mp hthreshold
    calc
      C * lambda⁻¹ < ((lambda / 2) * ‖P.A V‖) * lambda⁻¹ :=
        mul_lt_mul_of_pos_right hlt (inv_pos.mpr hlambda)
      _ = ‖P.A V‖ / 2 := by field_simp [hlambda.ne']
  have hbase := scaled_skew_reversibleMinimizer_norm_lower P hlambda V
  have hbase' : ‖P.A V‖ - C * lambda⁻¹ ≤
      lambda * ‖P.A ((P.hEquiv hlambda).symm V)‖ := by
    simpa only [C, mul_assoc, mul_left_comm, mul_comm] using hbase
  linarith

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.Analysis.DissipativeSkewPair

open SquareIce.Analysis
open SquareIce.Analysis.ReversibleSourceLargeMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- Reverse-triangle form of the finite-mass resolvent perturbation bound. -/
theorem skew_reversibleMinimizer_norm_lower_of_two_masses
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu) (V : E) :
    ‖P.A ((P.hEquiv hlambda).symm V)‖ -
        |lambda - mu| * mu⁻¹ * lambda⁻¹ * ‖P.A‖ * ‖V‖ ≤
      ‖P.A ((P.hEquiv hmu).symm V)‖ := by
  have htri := norm_sub_norm_le (P.A ((P.hEquiv hlambda).symm V))
    (P.A ((P.hEquiv hmu).symm V))
  rw [norm_sub_rev] at htri
  have hbound := P.norm_skew_reversibleMinimizer_sub_le_of_two_masses
    hlambda hmu V
  linarith

/-- A primitive skew-forcing floor persists in an explicit two-sided mass
window.  At the centre, `lambda` is at least twice the existing large-mass
threshold.  The window is genuine whenever `A V ≠ 0`. -/
theorem primitive_skew_norm_div_four_mass_le_reversibleMinimizer
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu) (V : E)
    (hAV : P.A V ≠ 0)
    (hlarge : 2 * skewSourceLargeMassThreshold P V ≤ lambda)
    (hnear : 4 * ‖P.A‖ * ‖V‖ * |lambda - mu| ≤ mu * ‖P.A V‖) :
    ‖P.A V‖ / (4 * lambda) ≤ ‖P.A ((P.hEquiv hmu).symm V)‖ := by
  have hfour : 0 < 4 * lambda := by positivity
  have hsource := P.scaled_skew_reversibleMinimizer_half_norm_lower
    hlambda V hAV hlarge
  have hsource' : ‖P.A V‖ / (2 * lambda) ≤
      ‖P.A ((P.hEquiv hlambda).symm V)‖ := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * lambda)).2
    nlinarith
  have herr : |lambda - mu| * mu⁻¹ * lambda⁻¹ * ‖P.A‖ * ‖V‖ ≤
      ‖P.A V‖ / (4 * lambda) := by
    apply (le_div_iff₀ hfour).2
    calc
      (|lambda - mu| * mu⁻¹ * lambda⁻¹ * ‖P.A‖ * ‖V‖) * (4 * lambda) =
          (4 * ‖P.A‖ * ‖V‖ * |lambda - mu|) * mu⁻¹ := by
            field_simp [hlambda.ne', hmu.ne']
      _ ≤ (mu * ‖P.A V‖) * mu⁻¹ :=
        mul_le_mul_of_nonneg_right hnear (inv_nonneg.mpr hmu.le)
      _ = ‖P.A V‖ := by field_simp [hmu.ne']
  have hlower := P.skew_reversibleMinimizer_norm_lower_of_two_masses
    hlambda hmu V
  have harith : ‖P.A V‖ / (2 * lambda) =
      ‖P.A V‖ / (4 * lambda) + ‖P.A V‖ / (4 * lambda) := by ring
  linarith

/-- In particular, the reversible-minimizer source cannot vanish anywhere in
that finite-mass window. -/
theorem skew_reversibleMinimizer_ne_zero_of_massWindow
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu) (V : E)
    (hAV : P.A V ≠ 0)
    (hlarge : 2 * skewSourceLargeMassThreshold P V ≤ lambda)
    (hnear : 4 * ‖P.A‖ * ‖V‖ * |lambda - mu| ≤ mu * ‖P.A V‖) :
    P.A ((P.hEquiv hmu).symm V) ≠ 0 := by
  have hAVpos : 0 < ‖P.A V‖ := norm_pos_iff.mpr hAV
  have hlower := P.primitive_skew_norm_div_four_mass_le_reversibleMinimizer
    hlambda hmu V hAV hlarge hnear
  exact norm_pos_iff.mp ((div_pos hAVpos (by positivity)).trans_le hlower)

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.ReversibleSourceLargeMass
open SquareIce.FullPlaneWalk

variable (D : StationaryModel)

/-- Quantitative full-minimizer response-amplitude floor on the reversible
source's finite-mass window.  The numerator contains the primitive skew
forcing, not the source at either minimizer. -/
theorem responseAmplitude_floor_of_massWindow
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu) {V : D.H}
    (hV : V ≠ 0) (hAV : D.skewPart V ≠ 0)
    (hlarge : 2 * skewSourceLargeMassThreshold D.dissipativeSkewPair V ≤ lambda)
    (hnear : 4 * ‖D.dissipativeSkewPair.A‖ * ‖V‖ * |lambda - mu| ≤
      mu * ‖D.skewPart V‖) :
    (mu ^ 4 * ‖D.skewPart V‖ ^ 2 / (16 * lambda ^ 2)) /
        ((mu + ‖D.dissipativeSkewPair.S‖) ^ 2 *
          ((mu + ‖D.dissipativeSkewPair.S‖ + 2 * Real.sqrt mu) ^ 2 *
            ‖V‖ ^ 2)) ≤
      2 * D.dissipativeSkewPair.hMinusEnergy hmu V /
        D.massiveResponse hmu V - 1 := by
  let P := D.dissipativeSkewPair
  have hAV' : P.A V ≠ 0 := hAV
  have hlower : ‖D.skewPart V‖ / (4 * lambda) ≤
      ‖D.skewPart ((P.hEquiv hmu).symm V)‖ :=
    P.primitive_skew_norm_div_four_mass_le_reversibleMinimizer
      hlambda hmu V hAV' hlarge hnear
  have hAVpos : 0 < ‖D.skewPart V‖ := norm_pos_iff.mpr hAV
  have hq : 0 < ‖D.skewPart V‖ / (4 * lambda) := div_pos hAVpos (by positivity)
  have hsq : (‖D.skewPart V‖ / (4 * lambda)) ^ 2 ≤
      ‖D.skewPart ((P.hEquiv hmu).symm V)‖ ^ 2 :=
    (sq_le_sq₀ hq.le (norm_nonneg _)).2 hlower
  have hnum : mu ^ 4 * ‖D.skewPart V‖ ^ 2 / (16 * lambda ^ 2) ≤
      mu ^ 4 * ‖D.skewPart ((P.hEquiv hmu).symm V)‖ ^ 2 := by
    calc
      mu ^ 4 * ‖D.skewPart V‖ ^ 2 / (16 * lambda ^ 2) =
          mu ^ 4 * (‖D.skewPart V‖ / (4 * lambda)) ^ 2 := by
            field_simp [hlambda.ne']
            ring
      _ ≤ mu ^ 4 * ‖D.skewPart ((P.hEquiv hmu).symm V)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
  have hbase := source_norm_responseAmplitude_floor D hmu hV
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans hbase

/-- Strict physical response amplitude throughout the same window. -/
theorem responseAmplitude_pos_of_massWindow
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu) {V : D.H}
    (hV : V ≠ 0) (hAV : D.skewPart V ≠ 0)
    (hlarge : 2 * skewSourceLargeMassThreshold D.dissipativeSkewPair V ≤ lambda)
    (hnear : 4 * ‖D.dissipativeSkewPair.A‖ * ‖V‖ * |lambda - mu| ≤
      mu * ‖D.skewPart V‖) :
    0 < 2 * D.dissipativeSkewPair.hMinusEnergy hmu V /
      D.massiveResponse hmu V - 1 := by
  let P := D.dissipativeSkewPair
  have hAV' : P.A V ≠ 0 := hAV
  have hsource : D.skewPart ((P.hEquiv hmu).symm V) ≠ 0 :=
    P.skew_reversibleMinimizer_ne_zero_of_massWindow
      hlambda hmu V hAV' hlarge hnear
  apply D.dualEnergy_responseAmplitude_pos_of_dualSkewEnergy_pos hmu hV
  exact (P.dualSkewEnergy_pos_iff_skew_reversibleMinimizer_ne_zero hmu V).2 hsource

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.Analysis.FullPlaneLocalBandSource

open SquareIce SquareIce.Analysis
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.ReversibleSourceLargeMass

/-- The literal original horizontal physical response has an explicit rational
lower floor on the finite-mass resolvent window.  Open support is used only to
obtain primitive nondegeneracy from the clopen local band; no positive atomic
or periodic-singleton event is assumed. -/
theorem original_responseAmplitude_floor_of_massWindow_of_openPos
    (D : StationaryModel) [D.π.IsOpenPosMeasure]
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu)
    (hlarge : 2 * skewSourceLargeMassThreshold
      D.dissipativeSkewPair (D.phi 0) ≤ lambda)
    (hnear : 4 * ‖D.dissipativeSkewPair.A‖ * ‖D.phi 0‖ * |lambda - mu| ≤
      mu * ‖D.skewPart (D.phi 0)‖) :
    (mu ^ 4 * ‖D.skewPart (D.phi 0)‖ ^ 2 / (16 * lambda ^ 2)) /
        ((mu + ‖D.dissipativeSkewPair.S‖) ^ 2 *
          ((mu + ‖D.dissipativeSkewPair.S‖ + 2 * Real.sqrt mu) ^ 2 *
            ‖D.phi 0‖ ^ 2)) ≤
      2 * D.dissipativeSkewPair.hMinusEnergy hmu (D.phi 0) /
        D.massiveResponse hmu (D.phi 0) - 1 := by
  exact D.responseAmplitude_floor_of_massWindow hlambda hmu
    (phi_zero_ne_zero_of_openPos D) (skewPart_phi_zero_ne_zero_of_openPos D)
    hlarge hnear

/-- Strict positivity of the original `phi 0` response amplitude on the same
explicit finite-mass window. -/
theorem original_responseAmplitude_pos_of_massWindow_of_openPos
    (D : StationaryModel) [D.π.IsOpenPosMeasure]
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu)
    (hlarge : 2 * skewSourceLargeMassThreshold
      D.dissipativeSkewPair (D.phi 0) ≤ lambda)
    (hnear : 4 * ‖D.dissipativeSkewPair.A‖ * ‖D.phi 0‖ * |lambda - mu| ≤
      mu * ‖D.skewPart (D.phi 0)‖) :
    0 < 2 * D.dissipativeSkewPair.hMinusEnergy hmu (D.phi 0) /
      D.massiveResponse hmu (D.phi 0) - 1 := by
  exact D.responseAmplitude_pos_of_massWindow hlambda hmu
    (phi_zero_ne_zero_of_openPos D) (skewPart_phi_zero_ne_zero_of_openPos D)
    hlarge hnear

/-- A centre-indexed, genuinely two-sided sufficient form of the mass window.
The displacement bound has `lambda` on the right, while `lambda ≤ 2*mu`
prevents the asymmetric left endpoint from degenerating. -/
theorem original_responseAmplitude_pos_of_fixedRateWindow_of_openPos
    (D : StationaryModel) [D.π.IsOpenPosMeasure]
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu)
    (hlarge : 2 * skewSourceLargeMassThreshold
      D.dissipativeSkewPair (D.phi 0) ≤ lambda)
    (hmu_lower : lambda ≤ 2 * mu)
    (hnear : 8 * ‖D.dissipativeSkewPair.A‖ * ‖D.phi 0‖ * |lambda - mu| ≤
      lambda * ‖D.skewPart (D.phi 0)‖) :
    0 < 2 * D.dissipativeSkewPair.hMinusEnergy hmu (D.phi 0) /
      D.massiveResponse hmu (D.phi 0) - 1 := by
  have hscale := mul_le_mul_of_nonneg_right hmu_lower
    (norm_nonneg (D.skewPart (D.phi 0)))
  have hnear' : 4 * ‖D.dissipativeSkewPair.A‖ * ‖D.phi 0‖ * |lambda - mu| ≤
      mu * ‖D.skewPart (D.phi 0)‖ := by
    nlinarith
  exact original_responseAmplitude_pos_of_massWindow_of_openPos D
    hlambda hmu hlarge hnear'

end SquareIce.Analysis.FullPlaneLocalBandSource
