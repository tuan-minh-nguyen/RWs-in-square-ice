import SquareIce.InfiniteVolume.StationaryStreamEstimates
import SquareIce.InfiniteVolume.TiledResidualDual
import SquareIce.Analysis.CellMassiveResidual

/-!
# Exact scaled stream residual and its massive dual energy

This file keeps the symmetric rate `nu` visible.  We use the existing
`DissipativeSkewPair.scaleSymmetric`, so no new generator or response proxy is
introduced.  If `m = 2 * lambda`, the literal stream residual is twice the
actual residual of the scaled generator.  Consequently twice its inverse-`H`
energy is exactly the dual energy of `m I + nu D*D`.

The decomposition estimates are operator-algebraic.  They do not assert that a
tiled trial has been projected to arrow-only `L²`; that compatibility is a
separate geometric input.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates

local instance scaledStreamFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

noncomputable section

variable (D : StationaryModel)

/-- The literal massive stream operator with symmetric rate `nu`. -/
noncomputable def scaledStreamMassiveOperator (m nu : ℝ) : D.H →L[ℂ] D.H :=
  (m : ℂ) • ContinuousLinearMap.id ℂ D.H +
    (nu : ℂ) • ((D.faceMap)†.comp D.faceMap) + D.fullStream

/-- Expanded generator form, with the same skew part and `nu` times the same
symmetric part as the actual environment generator. -/
theorem scaledStreamMassiveOperator_eq (m nu : ℝ) :
    D.scaledStreamMassiveOperator m nu =
      (m : ℂ) • ContinuousLinearMap.id ℂ D.H -
        (2 * nu : ℂ) • D.symmetricPart - (2 : ℂ) • D.skewPart := by
  unfold scaledStreamMassiveOperator
  rw [D.faceMap_adjoint_comp_eq_neg_two_symmetricPart,
    D.fullStream_eq_neg_two_skewPart]
  module

/-- The exact factor-two dictionary for the existing `scaleSymmetric` pair. -/
theorem scaledStreamMassiveOperator_two_lambda
    {nu lambda : ℝ} (hnu : 0 ≤ nu) :
    D.scaledStreamMassiveOperator (2 * lambda) nu =
      (2 : ℂ) • (D.dissipativeSkewPair.scaleSymmetric nu hnu).minus lambda := by
  rw [D.scaledStreamMassiveOperator_eq]
  simp only [Analysis.DissipativeSkewPair.minus,
    Analysis.DissipativeSkewPair.H, Analysis.DissipativeSkewPair.scaleSymmetric]
  push_cast
  change (2 * (lambda : ℂ)) • ContinuousLinearMap.id ℂ D.H -
      (2 * (nu : ℂ)) • D.symmetricPart - (2 : ℂ) • D.skewPart =
    (2 : ℂ) • ((lambda : ℂ) • ContinuousLinearMap.id ℂ D.H -
      (nu : ℂ) • D.symmetricPart - D.skewPart)
  module

/-- The equation error used by the stream form of the cell trial. -/
def scaledStreamResidual (m nu : ℝ) (xi : Axis → ℝ) (u : D.H) : D.H :=
  D.scaledStreamMassiveOperator m nu u + D.fullForcing xi

/-- At mass `m = 2 lambda`, the stream equation error is exactly twice the
actual resolvent residual for the scaled generator and forcing `driftXi`. -/
theorem scaledStreamResidual_eq_two_actualResidual
    {nu lambda : ℝ} (hnu : 0 ≤ nu) (xi : Axis → ℝ) (u : D.H) :
    D.scaledStreamResidual (2 * lambda) nu xi u =
      (2 : ℂ) • ((D.dissipativeSkewPair.scaleSymmetric nu hnu).minus lambda u -
        D.driftXi xi) := by
  unfold scaledStreamResidual
  rw [D.scaledStreamMassiveOperator_two_lambda hnu,
    D.fullForcing_eq_neg_two_driftXi]
  simp only [smul_apply, smul_sub]
  module

/-- The genuine dual energy of `m I + nu D*D`, written through the existing
inverse-`H` form.  With `m = 2 lambda` this is one half of inverse-`H` energy. -/
noncomputable def scaledStreamDualEnergy {nu : ℝ} (hnu : 0 ≤ nu)
    {m : ℝ} (hm : 0 < m) (F : D.H) : ℝ :=
  (1 / 2 : ℝ) * (D.dissipativeSkewPair.scaleSymmetric nu hnu).hMinusEnergy
    (half_pos hm) F

lemma scaled_hMinusEnergy_eq_two_scaledStreamDualEnergy
    {nu m : ℝ} (hnu : 0 ≤ nu) (hm : 0 < m) (F : D.H) :
    (D.dissipativeSkewPair.scaleSymmetric nu hnu).hMinusEnergy (half_pos hm) F =
      2 * D.scaledStreamDualEnergy hnu hm F := by
  unfold scaledStreamDualEnergy
  ring

lemma scaledStreamDualEnergy_nonneg {nu m : ℝ} (hnu : 0 ≤ nu)
    (hm : 0 < m) (F : D.H) : 0 ≤ D.scaledStreamDualEnergy hnu hm F := by
  unfold scaledStreamDualEnergy
  exact mul_nonneg (by norm_num)
    ((D.dissipativeSkewPair.scaleSymmetric nu hnu).hMinusEnergy_nonneg (half_pos hm) F)

/-- Exact factor-two conversion needed by the massive-response comparison:
its `2 * hMinusEnergy` residual is the stream dual energy, not twice or half
of it. -/
theorem two_scaled_hMinusEnergy_actualResidual_eq_scaledStreamDualEnergy
    {nu lambda : ℝ} (hnu : 0 ≤ nu) (hlambda : 0 < lambda)
    (xi : Axis → ℝ) (u : D.H) :
    2 * (D.dissipativeSkewPair.scaleSymmetric nu hnu).hMinusEnergy hlambda
        ((D.dissipativeSkewPair.scaleSymmetric nu hnu).minus lambda u -
          D.driftXi xi) =
      D.scaledStreamDualEnergy hnu (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda)
        (D.scaledStreamResidual (2 * lambda) nu xi u) := by
  let P := D.dissipativeSkewPair.scaleSymmetric nu hnu
  let r := P.minus lambda u - D.driftXi xi
  have hm : 0 < 2 * lambda := mul_pos (by norm_num) hlambda
  have hs := P.hMinusEnergy_real_smul hlambda (2 : ℝ) r
  norm_num at hs
  have hmass : (2 * lambda) / 2 = lambda := by ring
  change 2 * P.hMinusEnergy hlambda r =
    D.scaledStreamDualEnergy hnu hm (D.scaledStreamResidual (2 * lambda) nu xi u)
  rw [D.scaledStreamResidual_eq_two_actualResidual hnu]
  unfold scaledStreamDualEnergy
  simp only [hmass]
  change 2 * P.hMinusEnergy hlambda r =
    (1 / 2 : ℝ) * P.hMinusEnergy hlambda ((2 : ℂ) • r)
  rw [hs]
  ring

/-- The usual mass-only upper bound, with the stream operator's actual
normalization `m I + nu D*D`. -/
theorem scaledStreamDualEnergy_le_inv_mass_norm_sq
    {nu m : ℝ} (hnu : 0 ≤ nu) (hm : 0 < m) (F : D.H) :
    D.scaledStreamDualEnergy hnu hm F ≤ m⁻¹ * ‖F‖ ^ 2 := by
  let P := D.dissipativeSkewPair.scaleSymmetric nu hnu
  have h := P.hMinusEnergy_le_inv_mass_norm_sq (half_pos hm) F
  unfold scaledStreamDualEnergy
  change (1 / 2 : ℝ) * P.hMinusEnergy (half_pos hm) F ≤ _
  calc
    (1 / 2 : ℝ) * P.hMinusEnergy (half_pos hm) F ≤
        (1 / 2 : ℝ) * ((m / 2)⁻¹ * ‖F‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = m⁻¹ * ‖F‖ ^ 2 := by field_simp [hm.ne']

/-- Exact primal energy of the scaled symmetric/skew pair. -/
theorem scaleSymmetric_hEnergy_explicit {nu : ℝ} (hnu : 0 ≤ nu)
    (lambda : ℝ) (v : D.H) :
    (D.dissipativeSkewPair.scaleSymmetric nu hnu).hEnergy lambda v =
      lambda * ‖v‖ ^ 2 + nu * D.dirichletEnergy v := by
  rw [Analysis.DissipativeSkewPair.hEnergy,
    Analysis.DissipativeSkewPair.re_inner_H_apply]
  change lambda * ‖v‖ ^ 2 - re ⟪(nu : ℂ) • D.symmetricPart v, v⟫_ℂ = _
  simp only [inner_smul_left, Complex.conj_ofReal]
  rw [show re ((nu : ℂ) * ⟪D.symmetricPart v, v⟫_ℂ) =
      nu * re ⟪D.symmetricPart v, v⟫_ℂ by simp]
  rw [D.re_inner_symmetricPart]
  ring

/-- At `m = 2 lambda`, twice the inverse-`H` primal energy is precisely
`m ‖v‖² + nu ‖D v‖²`. -/
theorem two_scaleSymmetric_hEnergy_half_mass
    {nu m : ℝ} (hnu : 0 ≤ nu) (v : D.H) :
    2 * (D.dissipativeSkewPair.scaleSymmetric nu hnu).hEnergy (m / 2) v =
      m * ‖v‖ ^ 2 + nu * ‖D.faceMap v‖ ^ 2 := by
  rw [D.scaleSymmetric_hEnergy_explicit hnu, D.faceMap_norm_sq]
  ring

/-- Optimizer-free dual estimate in the coefficient-`nu` massive norm. -/
theorem scaledStreamDualEnergy_le_of_face_weak
    {nu m : ℝ} (hnu : 0 < nu) (hm : 0 < m) (F : D.H)
    {K : ℝ} (_hK : 0 ≤ K)
    (hweak : ∀ g : D.H, |re ⟪F, g⟫_ℂ| ≤ K * ‖D.faceMap g‖) :
    D.scaledStreamDualEnergy hnu.le hm F ≤ K ^ 2 / nu := by
  let P := D.dissipativeSkewPair.scaleSymmetric nu hnu.le
  let x : D.H := (P.hEquiv (half_pos hm)).symm F
  have hobj : P.hDualObjective (m / 2) F x = P.hMinusEnergy (half_pos hm) F :=
    P.hDualObjective_inverse (half_pos hm) F
  have hw := hweak x
  have hwre : re ⟪F, x⟫_ℂ ≤ K * ‖D.faceMap x‖ := (le_abs_self _).trans hw
  have hE := D.two_scaleSymmetric_hEnergy_half_mass (m := m) hnu.le x
  have hmass : 0 ≤ (m / 2) * ‖x‖ ^ 2 := by positivity
  have hgrad : nu * ‖D.faceMap x‖ ^ 2 ≤ 2 * P.hEnergy (m / 2) x := by
    rw [hE]
    nlinarith [mul_nonneg hm.le (sq_nonneg ‖x‖)]
  rw [D.scaled_hMinusEnergy_eq_two_scaledStreamDualEnergy hnu.le hm F] at hobj
  unfold Analysis.DissipativeSkewPair.hDualObjective at hobj
  change 2 * re ⟪F, x⟫_ℂ - P.hEnergy (m / 2) x =
    2 * D.scaledStreamDualEnergy hnu.le hm F at hobj
  apply (le_div_iff₀ hnu).2
  have hsquare := sq_nonneg (nu * ‖D.faceMap x‖ - 2 * K)
  nlinarith

/-- The exact Hodge/divergence bound `‖D*Z‖_{-1,m,nu}² ≤ nu⁻¹ ‖Z‖²`. -/
theorem scaledStreamDualEnergy_adjoint_faceMap_le
    {nu m : ℝ} (hnu : 0 < nu) (hm : 0 < m)
    (Z : PiLp 2 (fun _ : Fin 4 => D.H)) :
    D.scaledStreamDualEnergy hnu.le hm (((D.faceMap)†) Z) ≤ ‖Z‖ ^ 2 / nu := by
  apply D.scaledStreamDualEnergy_le_of_face_weak hnu hm _ (norm_nonneg Z)
  intro g
  rw [(D.faceMap).adjoint_inner_left]
  calc
    |re ⟪Z, D.faceMap g⟫_ℂ| ≤ ‖⟪Z, D.faceMap g⟫_ℂ‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖Z‖ * ‖D.faceMap g‖ := norm_inner_le_norm _ _

/-- The commutator estimate `flx1`, with the correct `nu⁻¹` dual factor. -/
theorem scaledStreamDualEnergy_streamOperator_first
    (psi : StreamBoundedFace D) {nu m : ℝ} (hnu : 0 < nu) (hm : 0 < m)
    (u : Lp ℂ 4 D.π) :
    D.scaledStreamDualEnergy hnu.le hm
        (streamOperator D psi (fourToTwo D u)) ≤
      ((16 * ‖psi.toLp 4‖ * streamGradientNorm D 4 u) ^ 2) / nu := by
  apply D.scaledStreamDualEnergy_le_of_face_weak hnu hm _
    (by have hg := streamGradientNorm_nonneg D 4 u; positivity)
  intro g
  rw [inner_re_symm]
  exact abs_re_inner_streamOperator_le_first D psi u g

/-- The three-exact-commutator estimate `flx2`, with `nu⁻¹`, not `nu`.
Its underlying strong identity is `streamOperator_eq_adjoint_commutators` and
`streamOperator_eq_increments`; no joint-`L²` bound is used here. -/
theorem scaledStreamDualEnergy_streamOperator_second
    (psi : StreamBoundedFace D) {nu m : ℝ} (hnu : 0 < nu) (hm : 0 < m)
    (u : Lp ℂ 4 D.π) :
    D.scaledStreamDualEnergy hnu.le hm
        (streamOperator D psi (fourToTwo D u)) ≤
      ((16 * Real.sqrt 2 * streamDFaceNorm D psi * ‖u‖) ^ 2) / nu := by
  apply D.scaledStreamDualEnergy_le_of_face_weak hnu hm _
    (by have hd := streamDFaceNorm_nonneg D psi; positivity)
  intro g
  rw [inner_re_symm]
  exact abs_re_inner_streamOperator_le_second D psi u g

/-- Real homogeneity of the scaled stream dual energy. -/
theorem scaledStreamDualEnergy_real_smul
    {nu m : ℝ} (hnu : 0 ≤ nu) (hm : 0 < m) (c : ℝ) (F : D.H) :
    D.scaledStreamDualEnergy hnu hm ((c : ℂ) • F) =
      c ^ 2 * D.scaledStreamDualEnergy hnu hm F := by
  unfold scaledStreamDualEnergy
  rw [(D.dissipativeSkewPair.scaleSymmetric nu hnu).hMinusEnergy_real_smul]
  ring

/-- The local mass term `m u` has dual energy at most `m ‖u‖²`. -/
theorem scaledStreamDualEnergy_mass_smul_le
    {nu m : ℝ} (hnu : 0 ≤ nu) (hm : 0 < m) (u : D.H) :
    D.scaledStreamDualEnergy hnu hm ((m : ℂ) • u) ≤ m * ‖u‖ ^ 2 := by
  rw [D.scaledStreamDualEnergy_real_smul hnu hm]
  have h := D.scaledStreamDualEnergy_le_inv_mass_norm_sq hnu hm u
  calc
    m ^ 2 * D.scaledStreamDualEnergy hnu hm u ≤
        m ^ 2 * (m⁻¹ * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg m)
    _ = m * ‖u‖ ^ 2 := by field_simp [hm.ne']

/-- Parallelogram bound retaining mass, residual current, and omitted-stream
terms separately. -/
theorem scaledStreamDualEnergy_fluxGluing_le
    {nu m : ℝ} (hnu : 0 ≤ nu) (hm : 0 < m) (rho : ℝ)
    (r q z w : D.H) (hr : r = q + ((rho : ℂ) • z + w)) :
    D.scaledStreamDualEnergy hnu hm r ≤
      2 * D.scaledStreamDualEnergy hnu hm q +
        4 * rho ^ 2 * D.scaledStreamDualEnergy hnu hm z +
        4 * D.scaledStreamDualEnergy hnu hm w := by
  let P := D.dissipativeSkewPair.scaleSymmetric nu hnu
  have h := P.hMinusEnergy_fluxGluing_le (half_pos hm) rho r q z w hr
  unfold scaledStreamDualEnergy
  nlinarith

/-- **Exact massive `H⁻¹` cell-residual gate.**  If the stream equation error
is `m u + nu D*Z + w`, then twice its actual inverse-`H` residual energy is
bounded by the mass term, the physical residual current, and the omitted
stream, with the literal constants.  No bound for `w` is assumed. -/
theorem two_scaled_hMinusEnergy_actualResidual_le_of_decomposition
    {nu lambda : ℝ} (hnu : 0 < nu) (hlambda : 0 < lambda)
    (xi : Axis → ℝ) (u w : D.H) (Z : PiLp 2 (fun _ : Fin 4 => D.H))
    (hdecomp : D.scaledStreamResidual (2 * lambda) nu xi u =
        ((2 * lambda : ℝ) : ℂ) • u +
          ((nu : ℂ) • ((D.faceMap)†) Z + w)) :
    2 * (D.dissipativeSkewPair.scaleSymmetric nu hnu.le).hMinusEnergy hlambda
        ((D.dissipativeSkewPair.scaleSymmetric nu hnu.le).minus lambda u -
          D.driftXi xi) ≤
      2 * (2 * lambda) * ‖u‖ ^ 2 + 4 * nu * ‖Z‖ ^ 2 +
        4 * D.scaledStreamDualEnergy hnu.le
          (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda) w := by
  let m := 2 * lambda
  have hm : 0 < m := mul_pos (by norm_num) hlambda
  rw [D.two_scaled_hMinusEnergy_actualResidual_eq_scaledStreamDualEnergy
    hnu.le hlambda]
  have h := D.scaledStreamDualEnergy_fluxGluing_le hnu.le hm nu
    (D.scaledStreamResidual m nu xi u) ((m : ℂ) • u) (((D.faceMap)†) Z) w hdecomp
  have hq := D.scaledStreamDualEnergy_mass_smul_le hnu.le hm u
  have hz := D.scaledStreamDualEnergy_adjoint_faceMap_le hnu hm Z
  have hnu0 : 0 ≤ nu := hnu.le
  have hz' : 4 * nu ^ 2 * D.scaledStreamDualEnergy hnu.le hm (((D.faceMap)†) Z) ≤
      4 * nu * ‖Z‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hz (show 0 ≤ 4 * nu ^ 2 by positivity)
    calc
      _ ≤ 4 * nu ^ 2 * (‖Z‖ ^ 2 / nu) := hmul
      _ = 4 * nu * ‖Z‖ ^ 2 := by field_simp [hnu.ne']
  dsimp [m] at h hq hz' ⊢
  nlinarith

end
end SquareIce.InfiniteVolume.StationaryModel

#print axioms SquareIce.InfiniteVolume.StationaryModel.scaledStreamMassiveOperator_two_lambda
#print axioms SquareIce.InfiniteVolume.StationaryModel.scaledStreamResidual_eq_two_actualResidual
#print axioms SquareIce.InfiniteVolume.StationaryModel.two_scaled_hMinusEnergy_actualResidual_eq_scaledStreamDualEnergy
#print axioms SquareIce.InfiniteVolume.StationaryModel.scaledStreamDualEnergy_le_of_face_weak
#print axioms SquareIce.InfiniteVolume.StationaryModel.scaledStreamDualEnergy_adjoint_faceMap_le
#print axioms SquareIce.InfiniteVolume.StationaryModel.scaledStreamDualEnergy_streamOperator_first
#print axioms SquareIce.InfiniteVolume.StationaryModel.scaledStreamDualEnergy_streamOperator_second
#print axioms SquareIce.InfiniteVolume.StationaryModel.two_scaled_hMinusEnergy_actualResidual_le_of_decomposition
