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

Exact vanishing and quantitative source windows at the reversible minimizer.
-/

import SquareIce.Analysis.ReversibleSourceResponseWindow

open ComplexConjugate InnerProductSpace RCLike MeasureTheory
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- The inverse symmetric-resolvent form is definite, not merely nonnegative. -/
theorem hMinusEnergy_eq_zero_iff {lambda : ℝ} (hlambda : 0 < lambda) (u : E) :
    P.hMinusEnergy hlambda u = 0 ↔ u = 0 := by
  let z : E := (P.hEquiv hlambda).symm u
  rw [P.hMinusEnergy_eq_hEnergy_inverse]
  change P.hEnergy lambda z = 0 ↔ u = 0
  have hz : z = 0 ↔ u = 0 := by
    constructor
    · intro h
      calc
        u = P.H lambda z := (P.H_apply_inverse hlambda u).symm
        _ = 0 := by rw [h, map_zero]
    · intro h
      simp [z, h]
  rw [← hz]
  constructor
  · intro hzero
    have hle := P.hEnergy_lower lambda z
    change lambda * ‖z‖ ^ 2 ≤ P.hEnergy lambda z at hle
    rw [hzero] at hle
    have hsq : ‖z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    simp [hEnergy, h]

/-- The dual-skew energy tests exactly whether the literal source field
vanishes at the reversible resolvent solution. -/
theorem dualSkewEnergy_eq_zero_iff_skew_reversibleMinimizer
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    P.dualSkewEnergy hlambda V = 0 ↔
      P.A ((P.hEquiv hlambda).symm V) = 0 := by
  exact P.hMinusEnergy_eq_zero_iff hlambda _

/-- Positivity of the dual-skew energy is the same as nonvanishing of the
literal source field at the reversible resolvent solution. -/
theorem dualSkewEnergy_pos_iff_skew_reversibleMinimizer_ne_zero
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    0 < P.dualSkewEnergy hlambda V ↔
      P.A ((P.hEquiv hlambda).symm V) ≠ 0 := by
  constructor
  · intro hpos hzero
    have hszero := (P.dualSkewEnergy_eq_zero_iff_skew_reversibleMinimizer hlambda V).2 hzero
    linarith
  · intro hne
    apply lt_of_le_of_ne (P.dualSkewEnergy_nonneg hlambda V)
    intro hzero
    apply hne
    exact (P.dualSkewEnergy_eq_zero_iff_skew_reversibleMinimizer hlambda V).1 hzero.symm

/-- The adjoint source identity: testing the skew field at `H⁻¹V` is,
up to the required sign, testing `V` against `H⁻¹` of a skew test field. -/
theorem inner_skew_reversibleMinimizer_eq_neg_inner_source
    {lambda : ℝ} (hlambda : 0 < lambda) (V z : E) :
    ⟪P.A ((P.hEquiv hlambda).symm V), z⟫_ℂ =
      -⟪V, (P.hEquiv hlambda).symm (P.A z)⟫_ℂ := by
  let y : E := (P.hEquiv hlambda).symm V
  let w : E := (P.hEquiv hlambda).symm (P.A z)
  have hy : P.H lambda y = V := P.H_apply_inverse hlambda V
  have hw : P.H lambda w = P.A z := P.H_apply_inverse hlambda (P.A z)
  have hadj := P.A.adjoint_inner_right y z
  rw [P.skewAdjoint_A] at hadj
  simp only [neg_apply, inner_neg_right] at hadj
  change ⟪P.A y, z⟫_ℂ = -⟪V, w⟫_ℂ
  calc
    ⟪P.A y, z⟫_ℂ = -⟪y, P.A z⟫_ℂ := hadj.symm
    _ = -⟪y, P.H lambda w⟫_ℂ := by rw [hw]
    _ = -⟪P.H lambda y, w⟫_ℂ := by
      rw [← (P.H lambda).adjoint_inner_right y w,
        show (P.H lambda)† = P.H lambda from P.H_selfAdjoint lambda]
    _ = -⟪V, w⟫_ℂ := by rw [hy]

/-- A necessary and sufficient source-only test for `Ay=0`; no hypothesis on
the full resolvent minimizer is used. -/
theorem skew_reversibleMinimizer_eq_zero_iff_inner_source
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    P.A ((P.hEquiv hlambda).symm V) = 0 ↔
      ∀ z : E, ⟪V, (P.hEquiv hlambda).symm (P.A z)⟫_ℂ = 0 := by
  constructor
  · intro h z
    have hid := P.inner_skew_reversibleMinimizer_eq_neg_inner_source hlambda V z
    rw [h, inner_zero_left] at hid
    exact neg_eq_zero.mp hid.symm
  · intro h
    apply ext_inner_right ℂ
    intro z
    rw [inner_zero_left,
      P.inner_skew_reversibleMinimizer_eq_neg_inner_source hlambda V z, h, neg_zero]

/-- Coercivity turns positive dual-skew energy into a quantitative lower bound
on the literal source norm at the reversible resolvent solution. -/
theorem mass_mul_dualSkewEnergy_le_norm_sq_skew_reversibleMinimizer
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    lambda * P.dualSkewEnergy hlambda V ≤
      ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 := by
  have h := P.hMinusEnergy_le_inv_mass_norm_sq hlambda
    (P.A ((P.hEquiv hlambda).symm V))
  change P.dualSkewEnergy hlambda V ≤
    lambda⁻¹ * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 at h
  calc
    lambda * P.dualSkewEnergy hlambda V ≤
        lambda * (lambda⁻¹ * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h hlambda.le
    _ = ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 := by field_simp [hlambda.ne']

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel

noncomputable section

/-- For the actual square-ice generator, vanishing of the skew field is exactly
the almost-everywhere four-arrow equation on oriented translation increments. -/
theorem skewPart_eq_zero_iff_fourArrow_ae
    (D : StationaryModel) (v : D.H) :
    D.skewPart v = 0 ↔
      (fun ω => ∑ k : Fin 4, (iceArrowCoefficient ω k : ℂ) *
        (v (translate (iceNeighborStep k) ω) - v ω)) =ᵐ[D.π] 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  constructor
  · intro h
    filter_upwards [coeFn_skewPart_ice D v, h] with ω hskew hzero
    exact hskew.symm.trans hzero
  · intro h
    filter_upwards [coeFn_skewPart_ice D v, h] with ω hskew hzero
    exact hskew.trans hzero

/-- Exact local characterization of source degeneracy for an actual physical
forcing, including `D.phi i`. -/
theorem dualSkewEnergy_eq_zero_iff_fourArrow_ae
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.dissipativeSkewPair.dualSkewEnergy hlambda V = 0 ↔
      (fun ω => ∑ k : Fin 4, (iceArrowCoefficient ω k : ℂ) *
        (((D.dissipativeSkewPair.hEquiv hlambda).symm V)
            (translate (iceNeighborStep k) ω) -
          ((D.dissipativeSkewPair.hEquiv hlambda).symm V) ω)) =ᵐ[D.π] 0 := by
  rw [D.dissipativeSkewPair.dualSkewEnergy_eq_zero_iff_skew_reversibleMinimizer hlambda]
  exact skewPart_eq_zero_iff_fourArrow_ae D _

/-- The source-only adjoint test specialized to the actual physical `phi i`. -/
theorem skew_reversibleMinimizer_phi_eq_zero_iff_inner_source
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (i : Axis) :
    D.skewPart ((D.dissipativeSkewPair.hEquiv hlambda).symm (D.phi i)) = 0 ↔
      ∀ z : D.H, ⟪D.phi i,
        (D.dissipativeSkewPair.hEquiv hlambda).symm (D.skewPart z)⟫_ℂ = 0 := by
  exact D.dissipativeSkewPair.skew_reversibleMinimizer_eq_zero_iff_inner_source
    hlambda (D.phi i)

end

end SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.FullPlaneWalk
open SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

noncomputable section

variable (D : StationaryModel)

/-- The dual-skew lower norm estimate strengthens the physical source window.
The exact factor-two response normalization and the literal symmetric
denominator are unchanged. -/
theorem cube_mass_mul_dualSkewEnergy_div_le_responseAmplitude
    {lambda : ℝ} (hlambda : 0 < lambda) {V : D.H} (hV : V ≠ 0) :
    lambda ^ 3 * D.dissipativeSkewPair.dualSkewEnergy hlambda V /
        ((lambda + ‖D.dissipativeSkewPair.S‖ + 2 * Real.sqrt lambda) ^ 2 * ‖V‖ ^ 2) ≤
      2 * D.dissipativeSkewPair.hMinusEnergy hlambda V /
        D.massiveResponse hlambda V - 1 := by
  let P := D.dissipativeSkewPair
  have hsource := P.mass_mul_dualSkewEnergy_le_norm_sq_skew_reversibleMinimizer hlambda V
  have hbase := D.sq_mass_mul_skew_reversibleMinimizer_norm_sq_div_le_responseAmplitude
    hlambda hV
  have hnum : lambda ^ 3 * P.dualSkewEnergy hlambda V ≤
      lambda ^ 2 * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 := by
    calc
      lambda ^ 3 * P.dualSkewEnergy hlambda V =
          lambda ^ 2 * (lambda * P.dualSkewEnergy hlambda V) := by ring
      _ ≤ lambda ^ 2 * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsource (sq_nonneg lambda)
  exact (div_le_div_of_nonneg_right hnum (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans hbase

/-- Fixed-denominator unit-mass form of the dual-skew source window. -/
theorem cube_mass_mul_dualSkewEnergy_div_uniform_le_responseAmplitude
    {lambda : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1)
    {V : D.H} (hV : V ≠ 0) :
    lambda ^ 3 * D.dissipativeSkewPair.dualSkewEnergy hlambda V /
        ((‖D.dissipativeSkewPair.S‖ + 3) ^ 2 * ‖V‖ ^ 2) ≤
      2 * D.dissipativeSkewPair.hMinusEnergy hlambda V /
        D.massiveResponse hlambda V - 1 := by
  let P := D.dissipativeSkewPair
  have hsource := P.mass_mul_dualSkewEnergy_le_norm_sq_skew_reversibleMinimizer hlambda V
  have hbase :=
    D.sq_mass_mul_skew_reversibleMinimizer_norm_sq_div_uniform_le_responseAmplitude
      hlambda hlambda1 hV
  have hnum : lambda ^ 3 * P.dualSkewEnergy hlambda V ≤
      lambda ^ 2 * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 := by
    calc
      lambda ^ 3 * P.dualSkewEnergy hlambda V =
          lambda ^ 2 * (lambda * P.dualSkewEnergy hlambda V) := by ring
      _ ≤ lambda ^ 2 * ‖P.A ((P.hEquiv hlambda).symm V)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsource (sq_nonneg lambda)
  exact (div_le_div_of_nonneg_right hnum (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans hbase

/-- Positive dual-skew energy gives a strict physical response amplitude at
that mass.  No converse is asserted: the reversible-source and full-minimizer
fields remain distinct. -/
theorem dualEnergy_responseAmplitude_pos_of_dualSkewEnergy_pos
    {lambda : ℝ} (hlambda : 0 < lambda) {V : D.H} (hV : V ≠ 0)
    (hskew : 0 < D.dissipativeSkewPair.dualSkewEnergy hlambda V) :
    0 < 2 * D.dissipativeSkewPair.hMinusEnergy hlambda V /
      D.massiveResponse hlambda V - 1 := by
  let P := D.dissipativeSkewPair
  have hsource : P.A ((P.hEquiv hlambda).symm V) ≠ 0 :=
    (P.dualSkewEnergy_pos_iff_skew_reversibleMinimizer_ne_zero hlambda V).1 hskew
  have hg := ActualDualSkew.responseMinimizerDefect_pos_of_skew_reversibleMinimizer_ne_zero
    D hlambda V hsource
  rw [D.dualEnergy_responseAmplitude_eq_two_defect_div_massiveResponse hlambda hV]
  exact div_pos (mul_pos zero_lt_two hg) (D.massiveResponse_pos hlambda hV)

end

end SquareIce.InfiniteVolume.StationaryModel
