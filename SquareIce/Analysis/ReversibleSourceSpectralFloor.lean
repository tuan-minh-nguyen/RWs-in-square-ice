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

Exact physical Fourier floors for the reversible-minimizer source energy.
-/

import SquareIce.Analysis.PeriodicPhysicalSpectral
import SquareIce.Analysis.ReversibleSourceVanishing

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.Analysis.PeriodicPhysicalSpectral

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.StationaryModel
open SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair
open TranslationPeriod

/-- The literal skew field at the reversible resolvent minimizer. -/
noncomputable def reversibleSourceField (D : StationaryModel) {lambda : ℝ}
    (hlambda : 0 < lambda) (V : D.H) : D.H :=
  D.skewPart ((D.dissipativeSkewPair.hEquiv hlambda).symm V)

/-- Physical Fourier weight of the literal reversible-minimizer source field. -/
noncomputable def sourceSpectralWeight {n : ℕ} [NeZero n]
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    (q : Freq n) (V : D.H) : ℝ :=
  spectralWeight D q (reversibleSourceField D hlambda V)

@[simp] theorem sourceSpectralWeight_nonneg {n : ℕ} [NeZero n]
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    (q : Freq n) (V : D.H) :
    0 ≤ sourceSpectralWeight D hlambda q V := by
  exact spectralWeight_nonneg _ _ _

/-- A source mode has zero spectral weight exactly when the mode itself is
zero; no positivity of the dual energy is included in this definition. -/
theorem sourceSpectralWeight_eq_zero_iff {n : ℕ} [NeZero n]
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    (q : Freq n) (V : D.H) :
    sourceSpectralWeight D hlambda q V = 0 ↔
      TranslationPeriod.modeOperator D q (reversibleSourceField D hlambda V) = 0 := by
  change ‖TranslationPeriod.modeOperator D q
    (reversibleSourceField D hlambda V)‖ ^ 2 = 0 ↔ _
  rw [sq_eq_zero_iff, norm_eq_zero]

namespace TranslationPeriod

variable {D : StationaryModel} {n : ℕ} [NeZero n]

/-- **Exact physical spectral formula for the reversible-source energy.**
The weights are those of the actual field `A H⁻¹ V`, not those of `V` or of
`A V`.  The mass and nearest-neighbour Laplacian eigenvalues are unchanged. -/
theorem dualSkewEnergy_eq_source_resolventSum (P : TranslationPeriod D n)
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.dissipativeSkewPair.dualSkewEnergy hlambda V =
      SpectralWindow.resolventSum (Finset.univ : Finset (Freq n)) lambda
        (spectralLambda (n := n))
        (fun q => sourceSpectralWeight D hlambda q V) := by
  change D.dissipativeSkewPair.hMinusEnergy hlambda
    (reversibleSourceField D hlambda V) = _
  exact P.hMinusEnergy_eq_physical_resolventSum hlambda
    (reversibleSourceField D hlambda V)

/-- Every individual source mode gives a quantitative lower bound on the
whole dual-skew energy. -/
theorem sourceMode_div_le_dualSkewEnergy (P : TranslationPeriod D n)
    {lambda : ℝ} (hlambda : 0 < lambda) (q : Freq n) (V : D.H) :
    sourceSpectralWeight D hlambda q V / (lambda + spectralLambda q) ≤
      D.dissipativeSkewPair.dualSkewEnergy hlambda V := by
  rw [P.dualSkewEnergy_eq_source_resolventSum hlambda V]
  unfold SpectralWindow.resolventSum
  apply Finset.single_le_sum (s := (Finset.univ : Finset (Freq n)))
    (f := fun r : Freq n =>
      sourceSpectralWeight D hlambda r V / (lambda + spectralLambda r))
  · intro r hr
    exact div_nonneg (sourceSpectralWeight_nonneg D hlambda r V)
      (add_nonneg hlambda.le (spectralLambda_nonneg r))
  · exact Finset.mem_univ q

/-- A nonzero physical source mode gives strict positivity, with the explicit
preceding mode/denominator bound supplying the quantitative scale. -/
theorem dualSkewEnergy_pos_of_sourceMode_ne_zero (P : TranslationPeriod D n)
    {lambda : ℝ} (hlambda : 0 < lambda) (q : Freq n) (V : D.H)
    (hmode : modeOperator D q (reversibleSourceField D hlambda V) ≠ 0) :
    0 < D.dissipativeSkewPair.dualSkewEnergy hlambda V := by
  have hw : 0 < sourceSpectralWeight D hlambda q V := by
    rw [Ne, ← sourceSpectralWeight_eq_zero_iff] at hmode
    exact lt_of_le_of_ne (sourceSpectralWeight_nonneg D hlambda q V) (Ne.symm hmode)
  have hden : 0 < lambda + spectralLambda q :=
    add_pos_of_pos_of_nonneg hlambda (spectralLambda_nonneg q)
  exact (div_pos hw hden).trans_le (P.sourceMode_div_le_dualSkewEnergy hlambda q V)

/-- Nonvanishing of a source mode already forces the original forcing to be
nonzero.  Thus the response theorem needs no separate nonzero-`V` premise. -/
theorem forcing_ne_zero_of_sourceMode_ne_zero (_P : TranslationPeriod D n)
    {lambda : ℝ} (hlambda : 0 < lambda) (q : Freq n) (V : D.H)
    (hmode : modeOperator D q (reversibleSourceField D hlambda V) ≠ 0) : V ≠ 0 := by
  intro hV
  apply hmode
  rw [hV]
  simp [reversibleSourceField]

/-- A source-mode lower bound transported to the Wave 61 physical response
amplitude.  The exact `(‖S‖ + 3)² ‖V‖²` denominator and the factor `λ³` are
retained; this is valid throughout `0 < λ ≤ 1`. -/
theorem cube_mass_mul_sourceMode_div_uniform_le_responseAmplitude
    (P : TranslationPeriod D n) {lambda : ℝ} (hlambda : 0 < lambda)
    (hlambda1 : lambda ≤ 1) {V : D.H} (hV : V ≠ 0) (q : Freq n) :
    lambda ^ 3 *
        (sourceSpectralWeight D hlambda q V / (lambda + spectralLambda q)) /
        ((‖D.dissipativeSkewPair.S‖ + 3) ^ 2 * ‖V‖ ^ 2) ≤
      2 * D.dissipativeSkewPair.hMinusEnergy hlambda V /
        D.massiveResponse hlambda V - 1 := by
  have hbase := D.cube_mass_mul_dualSkewEnergy_div_uniform_le_responseAmplitude
    hlambda hlambda1 hV
  have hmode := P.sourceMode_div_le_dualSkewEnergy hlambda q V
  have hnum : lambda ^ 3 *
      (sourceSpectralWeight D hlambda q V / (lambda + spectralLambda q)) ≤
      lambda ^ 3 * D.dissipativeSkewPair.dualSkewEnergy hlambda V :=
    mul_le_mul_of_nonneg_left hmode (by positivity)
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans hbase

/-- Strict physical response from one nonzero source mode, with no separate
assumption that the forcing or the dual-skew energy is positive. -/
theorem dualEnergy_responseAmplitude_pos_of_sourceMode_ne_zero
    (P : TranslationPeriod D n) {lambda : ℝ} (hlambda : 0 < lambda)
    (q : Freq n) (V : D.H)
    (hmode : modeOperator D q (reversibleSourceField D hlambda V) ≠ 0) :
    0 < 2 * D.dissipativeSkewPair.hMinusEnergy hlambda V /
      D.massiveResponse hlambda V - 1 := by
  have hV : V ≠ 0 := P.forcing_ne_zero_of_sourceMode_ne_zero hlambda q V hmode
  exact D.dualEnergy_responseAmplitude_pos_of_dualSkewEnergy_pos hlambda hV
    (P.dualSkewEnergy_pos_of_sourceMode_ne_zero hlambda q V hmode)

end TranslationPeriod

open TranslationPeriod

/-- The exact source-energy formula for the concrete lifted finite-volume
stationary law on the full-plane environment. -/
theorem finiteVolume_dualSkewEnergy_eq_source_resolventSum {n : ℕ} [NeZero n]
    {lambda : ℝ} (hlambda : 0 < lambda)
    (V : (finiteVolumeStationaryModel n).H) :
    (finiteVolumeStationaryModel n).dissipativeSkewPair.dualSkewEnergy hlambda V =
      SpectralWindow.resolventSum (Finset.univ : Finset (Freq n)) lambda
        (spectralLambda (n := n))
        (fun q => sourceSpectralWeight (finiteVolumeStationaryModel n) hlambda q V) :=
  finiteVolumeTranslationPeriod.dualSkewEnergy_eq_source_resolventSum hlambda V

/-- A concrete physical-`phi` response test for the lifted finite-volume law.
The sole nondegeneracy input is nonvanishing of one Fourier mode of the actual
reversible-minimizer field. -/
theorem finiteVolume_responseAmplitude_pos_of_phi_sourceMode_ne_zero
    {n : ℕ} [NeZero n] {lambda : ℝ} (hlambda : 0 < lambda)
    (i : Axis) (q : Freq n)
    (hmode : modeOperator (finiteVolumeStationaryModel n) q
      (reversibleSourceField (finiteVolumeStationaryModel n) hlambda
        ((finiteVolumeStationaryModel n).phi i)) ≠ 0) :
    0 < 2 * (finiteVolumeStationaryModel n).dissipativeSkewPair.hMinusEnergy
        hlambda ((finiteVolumeStationaryModel n).phi i) /
      (finiteVolumeStationaryModel n).massiveResponse hlambda
        ((finiteVolumeStationaryModel n).phi i) - 1 :=
  finiteVolumeTranslationPeriod.dualEnergy_responseAmplitude_pos_of_sourceMode_ne_zero
    hlambda q ((finiteVolumeStationaryModel n).phi i) hmode

end SquareIce.Analysis.PeriodicPhysicalSpectral
