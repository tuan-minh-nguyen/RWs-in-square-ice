import SquareIce.InfiniteVolume.TiledResidualIntegration

/-!
# Fixed-mass response gate for a compatible tiled trial

This file gives the response version of the residual identities.  The response
is twice the `resolventQuadratic` of the existing `scaleSymmetric` pair, hence
has exactly the same normalization as `StationaryModel.massiveResponse`, but
with the symmetric coefficient `nu` retained explicitly.  There is no small-mass
assertion and no identification with the rate-one response unless `nu = 1` is
proved separately.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis

noncomputable section

variable (D : StationaryModel)

/-- Massive response of the actual generator with its symmetric coefficient
scaled by `nu`, using the existing variational response of its scaled pair. -/
noncomputable def scaledMassiveResponse {nu : ℝ} (hnu : 0 ≤ nu)
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) : ℝ :=
  2 * (D.dissipativeSkewPair.scaleSymmetric nu hnu).resolventQuadratic hlambda V

/-- At rate one this is literally the previously defined actual massive
response, not a second response convention. -/
theorem scaledMassiveResponse_one {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.scaledMassiveResponse (show (0 : ℝ) ≤ 1 by norm_num) hlambda V =
      D.massiveResponse hlambda V := by
  unfold scaledMassiveResponse
  rw [D.massiveResponse_eq_two_schurResponse,
    ← D.dissipativeSkewPair.resolventQuadratic_eq_schurResponse]
  congr 2
  have hpair : D.dissipativeSkewPair.scaleSymmetric 1 (by norm_num) =
      D.dissipativeSkewPair := by
    cases D.dissipativeSkewPair
    simp [Analysis.DissipativeSkewPair.scaleSymmetric]
  rw [hpair]

/-- Fixed-mass response comparison for the scaled generator.  All three inputs
have the same factor-two convention: twice primal trial energy and twice the
actual inverse-`H` residual. -/
theorem abs_scaledMassiveResponse_sub_cellResponse_le
    {nu : ℝ} (hnu : 0 ≤ nu) {lambda epsilon : ℝ}
    (hlambda : 0 < lambda) (hepsilon : 0 < epsilon)
    (V u : D.H) (a e M delta : ℝ)
    (hcell : |2 * (D.dissipativeSkewPair.scaleSymmetric nu hnu).hEnergy lambda u-a| ≤ e)
    (hM : 2 * (D.dissipativeSkewPair.scaleSymmetric nu hnu).hEnergy lambda u≤M)
    (hdelta : 2 * (D.dissipativeSkewPair.scaleSymmetric nu hnu).hMinusEnergy hlambda
      ((D.dissipativeSkewPair.scaleSymmetric nu hnu).minus lambda u - V) ≤ delta) :
    |D.scaledMassiveResponse hnu hlambda V - a| ≤
      e + epsilon * M + (1 + epsilon⁻¹) * delta := by
  let P := D.dissipativeSkewPair.scaleSymmetric nu hnu
  have hres := P.abs_hEnergy_sub_response_le hlambda hepsilon V u
  have hmul := mul_le_mul_of_nonneg_left hres (show (0 : ℝ) ≤ 2 by norm_num)
  have hres2 : |2 * P.hEnergy lambda u - 2 * P.resolventQuadratic hlambda V| ≤
      epsilon * (2 * P.hEnergy lambda u) +
        (1 + epsilon⁻¹) * (2 * P.hMinusEnergy hlambda (P.minus lambda u - V)) := by
    calc
      |2 * P.hEnergy lambda u - 2 * P.resolventQuadratic hlambda V| =
          2 * |P.hEnergy lambda u - P.resolventQuadratic hlambda V| := by
        rw [← mul_sub, abs_mul]
        norm_num
      _ ≤ 2 * (epsilon * P.hEnergy lambda u + (1 + epsilon⁻¹) *
          P.hMinusEnergy hlambda (P.minus lambda u - V)) := hmul
      _ = _ := by ring
  unfold scaledMassiveResponse
  change |2 * P.resolventQuadratic hlambda V - a| ≤ _
  have heinv : 0 ≤ 1 + epsilon⁻¹ := by positivity
  calc
    |2 * P.resolventQuadratic hlambda V - a| =
        |(2 * P.hEnergy lambda u - a) -
          (2 * P.hEnergy lambda u - 2 * P.resolventQuadratic hlambda V)| := by
      congr 1
      ring
    _ ≤ |2 * P.hEnergy lambda u - a| +
        |2 * P.hEnergy lambda u - 2 * P.resolventQuadratic hlambda V| := abs_sub _ _
    _ ≤ e + (epsilon * (2 * P.hEnergy lambda u) + (1 + epsilon⁻¹) *
        (2 * P.hMinusEnergy hlambda (P.minus lambda u - V))) :=
      add_le_add hcell hres2
    _ ≤ e + (epsilon * M + (1 + epsilon⁻¹) * delta) := by
      exact add_le_add (le_refl e)
        (add_le_add (mul_le_mul_of_nonneg_left hM hepsilon.le)
          (mul_le_mul_of_nonneg_left hdelta heinv))
    _ = _ := by ring

end
end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates

local instance scaledResponseFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

noncomputable section

variable {D : StationaryModel} {G : FiniteRangeFaceField} {U : Rect}
  {ν : ℝ} {hν : 0 < ν} {Q : Datum2}
  (B : TiledResidualArrowBridge D G U ν hν Q)

/-- Actual primal trial energy is controlled by the exact joint potential and
rectangular offset energy.  This is the energy-side counterpart of the residual
moment theorem. -/
theorem two_scaleSymmetric_hEnergy_trial_le_offset
    {m : ℝ} (hm : 0 ≤ m) :
    2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hEnergy (m / 2) B.trial ≤
      m * (∫ a, (tiledPotentialValue G U ν hν Q a 0) ^ 2 ∂jointLaw D U) +
        ν * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) Q)‖ ^ 2 ∂jointLaw D U) := by
  rw [D.two_scaleSymmetric_hEnergy_half_mass hν.le]
  have hu := B.norm_projection_apply (tiledPotentialL2 D G U ν hν Q 0)
    |> (fun hh => by rw [B.trial_eq] at hh; exact hh)
  have hu2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hu
  have hgrad := B.faceMap_trial_norm_sq_le
  calc
    m * ‖B.trial‖ ^ 2 + ν * ‖D.faceMap B.trial‖ ^ 2 ≤
        m * ‖tiledPotentialL2 D G U ν hν Q 0‖ ^ 2 +
          ν * ‖jointFaceMap D U (tiledPotentialL2 D G U ν hν Q 0)‖ ^ 2 := by
      nlinarith
    _ = _ := by rw [norm_tiledPotentialL2_sq,
      integral_tiledGradient_energy_eq_jointFaceMap_norm_sq]

/-- **Fixed-mass physical tiled-response gate.**  Given the exact scaled
corrector equation with one omitted strong stream term, plus independent cell
energy comparison and an upper trial-energy bound, the actual scaled massive
Schur response is controlled by the literal tiled residual moments and the
explicit commutator bound. -/
theorem abs_scaledMassiveResponse_sub_cellResponse_le_of_tiledResidual
    {lambda epsilon : ℝ} (hlambda : 0 < lambda) (hepsilon : 0 < epsilon)
    (xi : Axis → ℝ) (psi : StreamBoundedFace D) (u4 : Lp ℂ 4 D.π)
    (a e M : ℝ)
    (hdecomp : D.scaledStreamResidual (2 * lambda) ν xi B.trial =
        ((2 * lambda : ℝ) : ℂ) • B.trial +
          ((ν : ℂ) • forwardDivergence D B.residualZero B.residualOne +
            streamOperator D psi (fourToTwo D u4)))
    (hcell : |2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hEnergy lambda
      B.trial - a| ≤ e)
    (hM : 2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hEnergy lambda
      B.trial ≤ M) :
    |D.scaledMassiveResponse hν.le hlambda (D.driftXi xi) - a| ≤
      e + epsilon * M + (1 + epsilon⁻¹) *
        (2 * (2 * lambda) *
            (∫ a, (tiledPotentialValue G U ν hν Q a 0) ^ 2 ∂jointLaw D U) +
          8 * ν * ((∫ a, (tiledResidualZValue G U ν hν Q 0 a 0) ^ 2
            ∂jointLaw D U) + ∫ a, (tiledResidualZValue G U ν hν Q 1 a 0) ^ 2
            ∂jointLaw D U) +
          4 * (((16 * Real.sqrt 2 * streamDFaceNorm D psi * ‖u4‖) ^ 2) / ν)) := by
  apply D.abs_scaledMassiveResponse_sub_cellResponse_le hν.le hlambda hepsilon
    (D.driftXi xi) B.trial a e M _ hcell hM
  exact B.two_scaled_hMinusEnergy_actualResidual_le_omittedStream
    hlambda xi psi u4 hdecomp

end
end SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge

#print axioms SquareIce.InfiniteVolume.StationaryModel.abs_scaledMassiveResponse_sub_cellResponse_le
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge.two_scaleSymmetric_hEnergy_trial_le_offset
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge.abs_scaledMassiveResponse_sub_cellResponse_le_of_tiledResidual
