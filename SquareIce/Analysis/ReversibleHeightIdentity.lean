import SquareIce.Analysis.NonperiodicEvenLiftResponse
import SquareIce.Analysis.ActualDualSkewLowWeight
import SquareIce.Analysis.ReversibleFiniteMassDefect
import SquareIce.Analysis.ReversibleHeightResolvent

/-!
# Reversible height/resolvent identity and its exact mass normalization

This private development uses the original `StationaryModel.phi`.  The first
part identifies its reversible energy with the nonperiodic lattice covariance
series at augmented mass `2 * lambda`.  No positive-covariance, independence,
periodicity, or spectral-measure hypothesis is used.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter
open Classical

namespace SquareIce.Analysis.ReversibleHeightIdentity

open SquareIce SquareIce.InfiniteVolume
open SquareIce.Analysis.NonperiodicWalkEnergy
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.MassiveHeat
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section

/-- Reversible energy of one literal physical drift component. -/
noncomputable def reversibleEnergy (D : StationaryModel) (i : Axis) (lambda : ℝ) : ℝ :=
  D.dissipativeSkewPair.dualEnergyAtMass (D.phi i) lambda

/-- One arbitrary-sign term in the base (not phase-augmented) covariance
series.  Translation is the canonical base translation on `D.H`. -/
noncomputable def baseCovarianceTerm (D : StationaryModel) (μ : ℝ) (V : D.H)
    (z : Lattice) : ℂ :=
  (massiveWalkKernel μ z : ℂ) * ⟪V, D.translateL z V⟫_ℂ

/-- The real covariance summand, kept separate so its absolute summability is
visible in the statements exchanging lattice sums. -/
noncomputable def realCovarianceTerm (D : StationaryModel) (μ : ℝ) (V : D.H)
    (z : Lattice) : ℝ :=
  massiveWalkKernel μ z * re ⟪V, D.translateL z V⟫_ℂ

lemma reversibleEnergy_eq_hMinusEnergy (D : StationaryModel) (i : Axis)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    reversibleEnergy D i lambda =
      D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) := by
  exact D.dissipativeSkewPair.dualEnergyAtMass_eq_hMinusEnergy hlambda (D.phi i)

lemma baseCovarianceTerm_eq_evenLift (D : StationaryModel) (μ : ℝ) (V : D.H)
    (z : Lattice) :
    baseCovarianceTerm D μ V z =
      covarianceTerm D μ (evenLift D 2 V) z := by
  rw [baseCovarianceTerm, covarianceTerm, covariance_evenLift]

lemma summable_baseCovarianceTerm (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (V : D.H) : Summable (baseCovarianceTerm D μ V) := by
  apply (summable_covarianceTerm D hμ (evenLift D 2 V)).congr
  intro z
  exact (baseCovarianceTerm_eq_evenLift D μ V z).symm

lemma tsum_baseCovarianceTerm (D : StationaryModel) {μ : ℝ} (_hμ : 0 < μ)
    (V : D.H) :
    ∑' z, baseCovarianceTerm D μ V z =
      ∑' z, covarianceTerm D μ (evenLift D 2 V) z := by
  apply tsum_congr
  intro z
  exact baseCovarianceTerm_eq_evenLift D μ V z

lemma summable_realCovarianceTerm (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (V : D.H) : Summable (realCovarianceTerm D μ V) := by
  apply Summable.of_norm_bounded
    ((summable_massiveWalkKernel hμ).norm.mul_right (‖V‖ ^ 2))
  intro z
  calc
    ‖realCovarianceTerm D μ V z‖ =
        ‖massiveWalkKernel μ z‖ * |re ⟪V, D.translateL z V⟫_ℂ| := by
      simp only [realCovarianceTerm, norm_mul, Real.norm_eq_abs]
    _ ≤ ‖massiveWalkKernel μ z‖ * ‖⟪V, D.translateL z V⟫_ℂ‖ := by
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (norm_nonneg _)
    _ ≤ ‖massiveWalkKernel μ z‖ * (‖V‖ * ‖D.translateL z V‖) := by
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖massiveWalkKernel μ z‖ * ‖V‖ ^ 2 := by
      rw [D.norm_translateL]
      ring

/-- The actual drift's reversible energy is twice its absolutely summable
base-lattice covariance series at augmented mass `2 * lambda`. -/
theorem reversibleEnergy_eq_two_tsum_covariance (D : StationaryModel) (i : Axis)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    reversibleEnergy D i lambda =
      2 * ∑' z, realCovarianceTerm D (2 * lambda) (D.phi i) z := by
  have hmass : 0 < 2 * lambda := by positivity
  rw [reversibleEnergy_eq_hMinusEnergy D i hlambda,
    hMinusEnergy_eq_two_mul_walkDualEnergy_evenLift D hlambda,
    walkDualEnergy_eq_tsum_real_covariance D hmass]
  congr 1
  apply tsum_congr
  intro z
  rw [realCovarianceTerm, covariance_evenLift]

/-- Exact covariance representation of a reversible two-mass increment.  The
subtracted kernels remain at masses `2 * mu` and `2 * lambda`, respectively. -/
theorem reversibleEnergy_sub_eq_two_tsum_covariance_sub
    (D : StationaryModel) (i : Axis) {lambda mu : ℝ}
    (hlambda : 0 < lambda) (hmu : 0 < mu) :
    reversibleEnergy D i mu - reversibleEnergy D i lambda =
      2 * ∑' z, (realCovarianceTerm D (2 * mu) (D.phi i) z -
        realCovarianceTerm D (2 * lambda) (D.phi i) z) := by
  have hm : 0 < 2 * mu := by positivity
  have hl : 0 < 2 * lambda := by positivity
  rw [reversibleEnergy_eq_two_tsum_covariance D i hmu,
    reversibleEnergy_eq_two_tsum_covariance D i hlambda]
  rw [← mul_sub, (summable_realCovarianceTerm D hm (D.phi i)).tsum_sub
    (summable_realCovarianceTerm D hl (D.phi i))]

/-- The same two-mass formula with the two kernels combined under one lattice
sum.  No covariance cancellation or sign assumption is used. -/
theorem reversibleEnergy_sub_eq_two_tsum_kernel_mul_covariance
    (D : StationaryModel) (i : Axis) {lambda mu : ℝ}
    (hlambda : 0 < lambda) (hmu : 0 < mu) :
    reversibleEnergy D i mu - reversibleEnergy D i lambda =
      2 * ∑' z, (massiveWalkKernel (2 * mu) z - massiveWalkKernel (2 * lambda) z) *
        re ⟪D.phi i, D.translateL z (D.phi i)⟫_ℂ := by
  rw [reversibleEnergy_sub_eq_two_tsum_covariance_sub D i hlambda hmu]
  congr 1
  apply tsum_congr
  intro z
  simp only [realCovarianceTerm]
  ring

/-- Under the actual global arrow-reversal invariance, each original drift is
already its own projection off constants. -/
theorem phi_sub_mean_smul_one (D : StationaryModel)
    (hrev : MeasurePreserving (reverse : Environment → Environment) D.π D.π)
    (i : Axis) :
    D.phi i - D.expectation (D.phi i) • D.one = D.phi i := by
  rw [D.expectation_phi hrev, zero_smul, sub_zero]

/-- Forcing `F_i = -2 Phi_i` on the same reversible resolvent has energy four
times `a_i`; after the augmented-mass operator scale `1/2` this is `2*a_i`. -/
theorem hMinusEnergy_neg_two_phi (D : StationaryModel) (i : Axis)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    D.dissipativeSkewPair.hMinusEnergy hlambda (((-2 : ℝ) : ℂ) • D.phi i) =
      4 * reversibleEnergy D i lambda := by
  rw [D.dissipativeSkewPair.hMinusEnergy_real_smul hlambda,
    reversibleEnergy_eq_hMinusEnergy D i hlambda]
  norm_num

/-- Real homogeneity of the actual full (nonreversible) resolvent quadratic
form, used for the manuscript source `F = -2 Phi`. -/
lemma resolventQuadratic_real_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : DissipativeSkewPair E) {lambda : ℝ} (hlambda : 0 < lambda)
    (nu : ℝ) (q : E) :
    P.resolventQuadratic hlambda ((nu : ℂ) • q) =
      nu ^ 2 * P.resolventQuadratic hlambda q := by
  rw [DissipativeSkewPair.resolventQuadratic, DissipativeSkewPair.resolventQuadratic]
  simp only [map_smul, inner_smul_left, inner_smul_right]
  simp [pow_two]
  ring

/-- At `m = 2 * lambda`, the full-generator augmented response with source
`F_i = -2 Phi_i` is one half of this full quadratic form.  Written against the
current root's `massiveResponse`, the exact dictionary is therefore the
following equality, with no factor-two loss. -/
theorem massiveResponse_eq_half_resolventQuadratic_neg_two_phi
    (D : StationaryModel) (i : Axis) {lambda : ℝ} (hlambda : 0 < lambda) :
    D.massiveResponse hlambda (D.phi i) = (1 / 2 : ℝ) *
      D.dissipativeSkewPair.resolventQuadratic hlambda (-(2 : ℂ) • D.phi i) := by
  let P := D.dissipativeSkewPair
  have hquad := resolventQuadratic_real_smul P hlambda (-2 : ℝ) (D.phi i)
  norm_num at hquad
  rw [D.massiveResponse_eq_two_schurResponse,
    ← P.resolventQuadratic_eq_schurResponse, neg_smul, hquad]
  ring

/-- The original nonreversible response is bounded by twice the corresponding
reversible energy, with no change of source or mass. -/
theorem massiveResponse_le_two_mul_reversibleEnergy
    (D : StationaryModel) (i : Axis) {lambda : ℝ} (hlambda : 0 < lambda) :
    D.massiveResponse hlambda (D.phi i) ≤ 2 * reversibleEnergy D i lambda := by
  let P := D.dissipativeSkewPair
  have hupper := P.resolventQuadratic_le_hMinusEnergy hlambda (D.phi i)
  calc
    D.massiveResponse hlambda (D.phi i) = 2 * P.resolventQuadratic hlambda (D.phi i) := by
      rw [D.massiveResponse_eq_two_schurResponse,
        ← P.resolventQuadratic_eq_schurResponse]
    _ ≤ 2 * P.hMinusEnergy hlambda (D.phi i) :=
      mul_le_mul_of_nonneg_left hupper (by norm_num)
    _ = 2 * reversibleEnergy D i lambda := by
      rw [reversibleEnergy_eq_hMinusEnergy D i hlambda]

/-- Exact Schur lower comparison for the same original drift and mass. -/
theorem two_mul_reversibleEnergy_sq_div_le_massiveResponse
    (D : StationaryModel) (i : Axis) {lambda : ℝ} (hlambda : 0 < lambda) :
    2 * (reversibleEnergy D i lambda ^ 2 /
      (reversibleEnergy D i lambda +
        D.dissipativeSkewPair.dualSkewEnergy hlambda (D.phi i))) ≤
      D.massiveResponse hlambda (D.phi i) := by
  rw [reversibleEnergy_eq_hMinusEnergy D i hlambda]
  exact D.dualEnergy_sq_div_add_dualSkewEnergy_le_massiveResponse hlambda (D.phi i)

/-- The one-step simple symmetric lattice walk, transported to observables by
the original base translation representation. -/
noncomputable def simpleWalkOperator (D : StationaryModel) : D.H →L[ℂ] D.H :=
  ((1 / 4 : ℝ) : ℂ) • ∑ i : Axis,
    (D.translateL (step i) + D.translateL (-step i))

lemma simpleWalkOperator_eq_resolventLatticeAverage (D : StationaryModel) :
    simpleWalkOperator D = ReversibleHeightResolvent.latticeAverage D := by
  unfold simpleWalkOperator ReversibleHeightResolvent.latticeAverage
  congr 1
  norm_num

lemma simpleWalkOperator_apply (D : StationaryModel) (v : D.H) :
    simpleWalkOperator D v = ((1 / 4 : ℝ) : ℂ) •
      ∑ i : Axis, (D.translateL (step i) v + D.translateL (-step i) v) := by
  simp only [simpleWalkOperator, smul_apply, sum_apply, add_apply]

lemma norm_translateL_operator_le (D : StationaryModel) (z : Lattice) :
    ‖D.translateL z‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [D.norm_translateL, one_mul]

lemma norm_simpleWalkOperator_le (D : StationaryModel) : ‖simpleWalkOperator D‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [simpleWalkOperator_apply]
  have hnorm :
      ‖∑ i : Axis, (D.translateL (step i) v + D.translateL (-step i) v)‖ ≤
        4 * ‖v‖ := by
    rw [Fin.sum_univ_two]
    calc
      ‖D.translateL (step 0) v + D.translateL (-step 0) v +
          (D.translateL (step 1) v + D.translateL (-step 1) v)‖ ≤
          ‖D.translateL (step 0) v‖ + ‖D.translateL (-step 0) v‖ +
          (‖D.translateL (step 1) v‖ + ‖D.translateL (-step 1) v‖) := by
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ = 4 * ‖v‖ := by rw [D.norm_translateL, D.norm_translateL,
        D.norm_translateL, D.norm_translateL]; ring
  calc
    ‖((1 / 4 : ℝ) : ℂ) •
        ∑ i : Axis, (D.translateL (step i) v + D.translateL (-step i) v)‖ =
        (1 / 4 : ℝ) * ‖∑ i : Axis,
          (D.translateL (step i) v + D.translateL (-step i) v)‖ := by
      rw [norm_smul]
      norm_num
    _ ≤ (1 / 4 : ℝ) * (4 * ‖v‖) :=
      mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = 1 * ‖v‖ := by ring

/-- The literal symmetric generator is exactly `2 (M-I)` for the transported
nearest-neighbor simple walk. -/
theorem symmetricPart_eq_two_simpleWalk_sub (D : StationaryModel) (v : D.H) :
    D.symmetricPart v = (2 : ℂ) • (simpleWalkOperator D v - v) := by
  rw [D.symmetricPart_eq_explicit]
  simp only [StationaryModel.explicitSymmetric, simpleWalkOperator_apply,
    Fin.sum_univ_two, smul_apply, add_apply, sub_apply,
    ContinuousLinearMap.id_apply]
  push_cast
  module

/-- The actual reversible resolvent has the stated simple-walk Neumann series. -/
theorem dualResolvent_apply_eq_geometric_actual (D : StationaryModel)
    {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    D.dissipativeSkewPair.dualResolvent lambda f =
      ((lambda + 2 : ℝ) : ℂ)⁻¹ •
        (∑' n : ℕ, (((ReversibleHeightResolvent.geometricRatio lambda : ℝ) : ℂ) •
          simpleWalkOperator D) ^ n) f := by
  apply ReversibleHeightResolvent.dualResolvent_apply_eq_geometric
    D.dissipativeSkewPair (simpleWalkOperator D) hlambda
    (norm_simpleWalkOperator_le D) _ f
  intro v
  exact symmetricPart_eq_two_simpleWalk_sub D v

lemma summable_geometric_simpleWalk_covariance (D : StationaryModel)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f : D.H) :
    Summable (fun n : ℕ => r ^ n * re ⟪f, (simpleWalkOperator D ^ n) f⟫_ℂ) := by
  exact ReversibleHeightResolvent.summable_geometric_covariance
    (simpleWalkOperator D) hr0 hr1 (norm_simpleWalkOperator_le D) f

/-- Real-part form of the actual Neumann covariance series. -/
theorem dualEnergyAtMass_eq_geometric_covariance_actual (D : StationaryModel)
    {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    D.dissipativeSkewPair.dualEnergyAtMass f lambda =
      (lambda + 2)⁻¹ * ∑' n : ℕ,
        (ReversibleHeightResolvent.geometricRatio lambda) ^ n *
          re ⟪f, (simpleWalkOperator D ^ n) f⟫_ℂ := by
  exact ReversibleHeightResolvent.dualEnergyAtMass_eq_geometric_covariance
    D.dissipativeSkewPair (simpleWalkOperator D) hlambda
    (norm_simpleWalkOperator_le D) (symmetricPart_eq_two_simpleWalk_sub D) f

end

end SquareIce.Analysis.ReversibleHeightIdentity
