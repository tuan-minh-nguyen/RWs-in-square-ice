/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeFairResponseComparison
import SquareIce.Analysis.ActualDualSkewEnergy

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Fixed-mass physical control of an arbitrary trial's skew energy

The inverse symmetric resolvent applied to the skew field of any trial is
controlled first by the trial's Dirichlet energy.  The centred version retains
the squared symmetric part rather than discarding it through a
positive-part/ReLU estimate.  For positive symmetric rate, the Dirichlet
energy is in turn controlled by the exact scaled primal trial energy.

A second, sharper dual estimate uses skew-adjointness on the test field and
the face-divergence dual norm.  It removes the inverse-mass factor and controls
the same trial-skew energy by `4 * ‖u‖² / ν`.  Both response comparisons retain
the literal residual.  These are fixed-mass estimates: neither proves a
small-mass rate, normalized trial-moment convergence, nor a full-minimizer
identity.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace InnerProduct ComplexConjugate Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryModel.TrialSkewControl

open SquareIce SquareIce.Analysis
open ComplexConjugate InnerProductSpace RCLike
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

noncomputable section

/-- Mass-coercivity and the centred ice rule control the dual skew energy of
an arbitrary trial for every nonnegative symmetric rate.  The symmetric-part
correction is retained exactly on the left. -/
theorem mass_mul_scaleSymmetric_trialSkew_add_symmetricPart_sq_le
    (D : StationaryModel) {ν lambda : ℝ} (hν : 0 ≤ ν)
    (hlambda : 0 < lambda) (u : D.H) :
    let S := D.dissipativeSkewPair.scaleSymmetric ν hν
    lambda * S.hMinusEnergy hlambda (S.A u) +
        ‖D.symmetricPart u‖ ^ 2 ≤ 4 * D.dirichletEnergy u := by
  dsimp only
  let S := D.dissipativeSkewPair.scaleSymmetric ν hν
  have hcoarse := S.hMinusEnergy_le_inv_mass_norm_sq hlambda (S.A u)
  have hmass : lambda * S.hMinusEnergy hlambda (S.A u) ≤ ‖S.A u‖ ^ 2 := by
    calc
      lambda * S.hMinusEnergy hlambda (S.A u) ≤
          lambda * (lambda⁻¹ * ‖S.A u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcoarse hlambda.le
      _ = ‖S.A u‖ ^ 2 := by field_simp [hlambda.ne']
  have hice := norm_sq_skewPart_le_four_dirichletEnergy_sub_symmetricPart D u
  change lambda * S.hMinusEnergy hlambda (S.A u) +
    ‖D.symmetricPart u‖ ^ 2 ≤ 4 * D.dirichletEnergy u
  change ‖S.A u‖ ^ 2 ≤
    4 * D.dirichletEnergy u - ‖D.symmetricPart u‖ ^ 2 at hice
  linarith

/-- The dual skew energy of an arbitrary trial is bounded by its exact scaled
primal energy, with the explicit fixed-mass coefficient `4 / (lambda * ν)`.
No cell-minimizer identity or small-mass hypothesis is used. -/
theorem scaleSymmetric_trialSkew_le_four_mul_trialEnergy_div
    (D : StationaryModel) {ν lambda : ℝ} (hν : 0 < ν)
    (hlambda : 0 < lambda) (u : D.H) :
    let S := D.dissipativeSkewPair.scaleSymmetric ν hν.le
    S.hMinusEnergy hlambda (S.A u) ≤
      4 * S.hEnergy lambda u / (lambda * ν) := by
  dsimp only
  let S := D.dissipativeSkewPair.scaleSymmetric ν hν.le
  have hcenter := mass_mul_scaleSymmetric_trialSkew_add_symmetricPart_sq_le
    D hν.le hlambda u
  have hmass : lambda * S.hMinusEnergy hlambda (S.A u) ≤
      4 * D.dirichletEnergy u := by
    dsimp only at hcenter
    change lambda * S.hMinusEnergy hlambda (S.A u) +
      ‖D.symmetricPart u‖ ^ 2 ≤ 4 * D.dirichletEnergy u at hcenter
    nlinarith [sq_nonneg ‖D.symmetricPart u‖]
  have henergy : S.hEnergy lambda u =
      lambda * ‖u‖ ^ 2 + ν * D.dirichletEnergy u :=
    D.scaleSymmetric_hEnergy_explicit hν.le lambda u
  have hdir : ν * D.dirichletEnergy u ≤ S.hEnergy lambda u := by
    rw [henergy]
    nlinarith [mul_nonneg hlambda.le (sq_nonneg ‖u‖)]
  have hscaled := mul_le_mul_of_nonneg_left hmass hν.le
  apply (le_div_iff₀ (mul_pos hlambda hν)).2
  change S.hMinusEnergy hlambda (S.A u) * (lambda * ν) ≤
    4 * S.hEnergy lambda u
  nlinarith

/-- The response comparison with its formerly separate trial-skew term
controlled by the actual scaled trial energy.  The residual remains the exact
inverse-`H` residual; no residual-smallness premise is hidden here. -/
theorem abs_scaledMassiveResponse_sub_two_hMinusEnergy_le_trialEnergy_add_residual
    (D : StationaryModel) {ν lambda : ℝ} (hν : 0 < ν)
    (hlambda : 0 < lambda) (V u : D.H) :
    let S := D.dissipativeSkewPair.scaleSymmetric ν hν.le
    |D.scaledMassiveResponse hν.le hlambda V - 2 * S.hMinusEnergy hlambda V| ≤
      16 * S.hEnergy lambda u / (lambda * ν) +
        4 * S.hMinusEnergy hlambda (S.minus lambda u - V) := by
  dsimp only
  let S := D.dissipativeSkewPair.scaleSymmetric ν hν.le
  have hmain := D.abs_scaledMassiveResponse_sub_two_hMinusEnergy_le_trialSkew_add_residual
    hν.le hlambda V u
  have hskew := scaleSymmetric_trialSkew_le_four_mul_trialEnergy_div D hν hlambda u
  dsimp only at hmain hskew
  change |D.scaledMassiveResponse hν.le hlambda V - 2 * S.hMinusEnergy hlambda V| ≤
    16 * S.hEnergy lambda u / (lambda * ν) +
      4 * S.hMinusEnergy hlambda (S.minus lambda u - V)
  change |D.scaledMassiveResponse hν.le hlambda V - 2 * S.hMinusEnergy hlambda V| ≤
    4 * S.hMinusEnergy hlambda (S.A u) +
      4 * S.hMinusEnergy hlambda (S.minus lambda u - V) at hmain
  change S.hMinusEnergy hlambda (S.A u) ≤
    4 * S.hEnergy lambda u / (lambda * ν) at hskew
  have hfour := mul_le_mul_of_nonneg_left hskew (show (0 : ℝ) ≤ 4 by norm_num)
  have hrewrite : 4 * (4 * S.hEnergy lambda u / (lambda * ν)) =
      16 * S.hEnergy lambda u / (lambda * ν) := by ring
  rw [hrewrite] at hfour
  linarith

/-- Skew-adjointness and the ice rule give an inverse-mass-free dual bound:
the trial-skew energy is at most four times the trial's squared `L²` norm,
divided by the symmetric rate.  This is often sharper than the preceding
mass-coercivity bound near zero mass, but its smallness still requires a
separate normalized trial-moment estimate. -/
theorem scaleSymmetric_trialSkew_le_four_norm_sq_div
    (D : StationaryModel) {ν lambda : ℝ} (hν : 0 < ν)
    (hlambda : 0 < lambda) (u : D.H) :
    let S := D.dissipativeSkewPair.scaleSymmetric ν hν.le
    S.hMinusEnergy hlambda (S.A u) ≤ 4 * ‖u‖ ^ 2 / ν := by
  dsimp only
  let S := D.dissipativeSkewPair.scaleSymmetric ν hν.le
  have hweak : ∀ g : D.H, |re ⟪S.A u, g⟫_ℂ| ≤
      (Real.sqrt 2 * ‖u‖) * ‖D.faceMap g‖ := by
    intro g
    have ha := congrArg re (S.A.adjoint_inner_left u g)
    rw [S.skewAdjoint_A] at ha
    simp only [neg_apply] at ha
    have ha' : re ⟪S.A u, g⟫_ℂ = -re ⟪u, S.A g⟫_ℂ := by
      calc
        re ⟪S.A u, g⟫_ℂ = re ⟪g, S.A u⟫_ℂ := inner_re_symm _ _
        _ = re ⟪-S.A g, u⟫_ℂ := ha.symm
        _ = -re ⟪u, S.A g⟫_ℂ := by
          simp only [inner_neg_left, map_neg, inner_re_symm]
    have hice := norm_sq_skewPart_le_four_dirichletEnergy D g
    have hface := D.faceMap_norm_sq g
    have hsquare : ‖S.A g‖ ^ 2 ≤ 2 * ‖D.faceMap g‖ ^ 2 := by
      change ‖D.skewPart g‖ ^ 2 ≤ 2 * ‖D.faceMap g‖ ^ 2
      nlinarith
    have hnorm : ‖S.A g‖ ≤ Real.sqrt 2 * ‖D.faceMap g‖ := by
      apply (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))).mp
      calc
        ‖S.A g‖ ^ 2 ≤ 2 * ‖D.faceMap g‖ ^ 2 := hsquare
        _ = (Real.sqrt 2 * ‖D.faceMap g‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      |re ⟪S.A u, g⟫_ℂ| = |re ⟪u, S.A g⟫_ℂ| := by rw [ha', abs_neg]
      _ ≤ ‖⟪u, S.A g⟫_ℂ‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖u‖ * ‖S.A g‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (Real.sqrt 2 * ‖D.faceMap g‖) :=
        mul_le_mul_of_nonneg_left hnorm (norm_nonneg u)
      _ = (Real.sqrt 2 * ‖u‖) * ‖D.faceMap g‖ := by ring
  have hm : 0 < 2 * lambda := mul_pos (by norm_num) hlambda
  have hdual := D.scaledStreamDualEnergy_le_of_face_weak hν hm (S.A u)
    (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg u)) hweak
  have heq := D.scaled_hMinusEnergy_eq_two_scaledStreamDualEnergy
    (nu := ν) (m := 2 * lambda) hν.le hm (S.A u)
  have hmass : 2 * lambda / 2 = lambda := by ring
  simp only [hmass] at heq
  change S.hMinusEnergy hlambda (S.A u) ≤ 4 * ‖u‖ ^ 2 / ν
  rw [heq]
  have hksq : (Real.sqrt 2 * ‖u‖) ^ 2 = 2 * ‖u‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * D.scaledStreamDualEnergy hν.le hm (S.A u) ≤
        2 * ((Real.sqrt 2 * ‖u‖) ^ 2 / ν) :=
      mul_le_mul_of_nonneg_left hdual (by norm_num)
    _ = 4 * ‖u‖ ^ 2 / ν := by rw [hksq]; ring

/-- Inverse-mass-free response comparison obtained from skew-adjoint duality.
The exact residual is unchanged and remains independently necessary. -/
theorem abs_scaledMassiveResponse_sub_two_hMinusEnergy_le_norm_add_residual
    (D : StationaryModel) {ν lambda : ℝ} (hν : 0 < ν)
    (hlambda : 0 < lambda) (V u : D.H) :
    let S := D.dissipativeSkewPair.scaleSymmetric ν hν.le
    |D.scaledMassiveResponse hν.le hlambda V - 2 * S.hMinusEnergy hlambda V| ≤
      16 * ‖u‖ ^ 2 / ν +
        4 * S.hMinusEnergy hlambda (S.minus lambda u - V) := by
  dsimp only
  let S := D.dissipativeSkewPair.scaleSymmetric ν hν.le
  have hmain := D.abs_scaledMassiveResponse_sub_two_hMinusEnergy_le_trialSkew_add_residual
    hν.le hlambda V u
  have hskew := scaleSymmetric_trialSkew_le_four_norm_sq_div D hν hlambda u
  dsimp only at hmain hskew
  change |D.scaledMassiveResponse hν.le hlambda V - 2 * S.hMinusEnergy hlambda V| ≤
    16 * ‖u‖ ^ 2 / ν + 4 * S.hMinusEnergy hlambda (S.minus lambda u - V)
  change |D.scaledMassiveResponse hν.le hlambda V - 2 * S.hMinusEnergy hlambda V| ≤
    4 * S.hMinusEnergy hlambda (S.A u) +
      4 * S.hMinusEnergy hlambda (S.minus lambda u - V) at hmain
  change S.hMinusEnergy hlambda (S.A u) ≤ 4 * ‖u‖ ^ 2 / ν at hskew
  have hfour := mul_le_mul_of_nonneg_left hskew (show (0 : ℝ) ≤ 4 by norm_num)
  have hrewrite : 4 * (4 * ‖u‖ ^ 2 / ν) = 16 * ‖u‖ ^ 2 / ν := by ring
  rw [hrewrite] at hfour
  linarith

end

end SquareIce.InfiniteVolume.StationaryModel.TrialSkewControl
