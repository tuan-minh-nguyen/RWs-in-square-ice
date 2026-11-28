import SquareIce.Analysis.ReversibleHeightIdentity
import SquareIce.Analysis.ReversibleGeometricBridge
import SquareIce.TorusLimit.BalancedPlaneE1
import SquareIce.WalkSymmetry.Transpose
import SquareIce.Components.BandCoarseTranspose

/-!
# Square-axis interchange for the actual balanced-plane reversible energy

The proof uses the canonical absolute covariance-series identity.  Raw drift
components interchange axes without a sign; normalized heights retain their
actual transposition sign, which disappears only after squaring a height
increment.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.Analysis.BalancedPlaneReversibleTranspose

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.TorusLimit.E1
open SquareIce.MassiveHeat
open SquareIce.Analysis.ReversibleHeightIdentity
open SquareIce.Analysis.ReversibleGeometricLog
open SquareIce.InfiniteVolume.StationaryModel.ReversibleHeight

noncomputable section

/-- The original physical drift interchanges axes under transposition, with
no normalized-height sign. -/
lemma drift_transposeEnvironment (i : Axis) (ω : Environment) :
    drift i (transposeEnvironment ω) = drift (axisSwap i) ω := by
  simp only [drift, FullPlaneWalk.arrow_transposeEnvironment,
    FullPlaneWalk.swapPoint_zero, FullPlaneWalk.swapPoint_neg,
    FullPlaneWalk.swapPoint_step]

/-- Transposition of a translated environment, in the orientation used by the
translation representation on observables. -/
lemma translate_transposeEnvironment (z : Lattice) (ω : Environment) :
    translate z (transposeEnvironment ω) =
      transposeEnvironment (translate (swapPoint z) ω) := by
  simpa using
    (CelisoTranspose.BandResponse.transposeEnvironment_translate (swapPoint z) ω).symm

/-- Literal raw-drift covariance on the common balanced-plane model. -/
lemma inner_phi_translate_transpose (E : BalancedPlaneLimit) (i : Axis) (z : Lattice) :
    inner ℂ (E.model.phi i) (E.model.translateL z (E.model.phi i)) =
      inner ℂ (E.model.phi (axisSwap i))
        (E.model.translateL (swapPoint z) (E.model.phi (axisSwap i))) := by
  rw [L2.inner_def, L2.inner_def]
  calc
    (∫ ω, inner ℂ (E.model.phi i ω)
        ((E.model.translateL z (E.model.phi i)) ω) ∂E.model.π) =
        ∫ ω, inner ℂ (drift i ω) (drift i (translate z ω)) ∂E.model.π := by
      apply integral_congr_ae
      filter_upwards [E.model.coeFn_phi i, E.model.coeFn_translateL z (E.model.phi i),
        E.model.ae_translate z (E.model.coeFn_phi i)] with ω hphi htrans hphi'
      rw [htrans, hphi, hphi']
    _ = ∫ ω, inner ℂ (drift i (transposeEnvironment ω))
        (drift i (translate z (transposeEnvironment ω))) ∂E.model.π := by
      symm
      exact MeasurePreserving.integral_comp'
        (f := CelisoSymmetry.transposeMeasurableEquiv) E.measurePreserving_transpose
        (fun ω => inner ℂ (drift i ω) (drift i (translate z ω)))
    _ = ∫ ω, inner ℂ (drift (axisSwap i) ω)
        (drift (axisSwap i) (translate (swapPoint z) ω)) ∂E.model.π := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [translate_transposeEnvironment]
      simp only [drift_transposeEnvironment]
    _ = ∫ ω, inner ℂ (E.model.phi (axisSwap i) ω)
        ((E.model.translateL (swapPoint z) (E.model.phi (axisSwap i))) ω)
        ∂E.model.π := by
      apply integral_congr_ae
      filter_upwards [E.model.coeFn_phi (axisSwap i),
        E.model.coeFn_translateL (swapPoint z) (E.model.phi (axisSwap i)),
        E.model.ae_translate (swapPoint z) (E.model.coeFn_phi (axisSwap i))]
        with ω hphi htrans hphi'
      rw [htrans, hphi, hphi']

/-- The isotropic nearest-neighbour heat product is invariant under square-axis
interchange at every time, hence so is its damped time integral. -/
lemma massiveWalkKernel_swapPoint (μ : ℝ) (z : Lattice) :
    massiveWalkKernel μ (swapPoint z) = massiveWalkKernel μ z := by
  apply integral_congr_ae
  filter_upwards [] with s
  simp only [productKernel, swapPoint]
  ring

/-- One term of the canonical reversible-energy covariance series transports
with the axis and the spatial point, without any sign. -/
lemma realCovarianceTerm_transpose (E : BalancedPlaneLimit) (μ : ℝ) (i : Axis)
    (z : Lattice) :
    realCovarianceTerm E.model μ (E.model.phi i) z =
      realCovarianceTerm E.model μ (E.model.phi (axisSwap i)) (swapPoint z) := by
  rw [realCovarianceTerm, realCovarianceTerm, inner_phi_translate_transpose,
    massiveWalkKernel_swapPoint]

/-- Actual square-axis interchange of reversible energy on the common
balanced-plane model. -/
theorem balancedPlane_reversibleEnergy_transpose (E : BalancedPlaneLimit) (i : Axis)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    reversibleEnergy E.model i lambda = reversibleEnergy E.model (axisSwap i) lambda := by
  rw [reversibleEnergy_eq_two_tsum_covariance E.model i hlambda,
    reversibleEnergy_eq_two_tsum_covariance E.model (axisSwap i) hlambda]
  congr 1
  calc
    (∑' z, realCovarianceTerm E.model (2 * lambda) (E.model.phi i) z) =
        ∑' z, realCovarianceTerm E.model (2 * lambda)
          (E.model.phi (axisSwap i)) (swapPoint z) := by
      apply tsum_congr
      exact realCovarianceTerm_transpose E (2 * lambda) i
    _ = ∑' z, realCovarianceTerm E.model (2 * lambda)
          (E.model.phi (axisSwap i)) z := by
      exact CelisoTranspose.transposePointEquiv.tsum_eq _

/-- In particular the two original physical drift components have the same
reversible dual energy at every positive mass. -/
theorem balancedPlane_reversibleEnergy_zero_eq_one (E : BalancedPlaneLimit)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    reversibleEnergy E.model 0 lambda = reversibleEnergy E.model 1 lambda := by
  simpa [axisSwap] using balancedPlane_reversibleEnergy_transpose E 0 hlambda

/-- The same equality in the literal `dualEnergyAtMass` API. -/
theorem balancedPlane_dualEnergyAtMass_zero_eq_one (E : BalancedPlaneLimit)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    E.model.dissipativeSkewPair.dualEnergyAtMass (E.model.phi 0) lambda =
      E.model.dissipativeSkewPair.dualEnergyAtMass (E.model.phi 1) lambda := by
  exact balancedPlane_reversibleEnergy_zero_eq_one E hlambda

/-- The requested `hMinusEnergy` interchange for the actual balanced-plane
physical drift. -/
theorem balancedPlane_hMinusEnergy_phi_zero_eq_one (E : BalancedPlaneLimit)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 0) =
      E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 1) := by
  rw [← reversibleEnergy_eq_hMinusEnergy E.model 0 hlambda,
    ← reversibleEnergy_eq_hMinusEnergy E.model 1 hlambda]
  exact balancedPlane_reversibleEnergy_zero_eq_one E hlambda

/-- Transposition negates both normalized heights in an increment; squaring
therefore preserves the increment exactly after swapping both points. -/
lemma heightSecondFunction_transpose (x y : Lattice) (ω : Environment) :
    heightSecondFunction x y (transposeEnvironment ω) =
      heightSecondFunction (swapPoint x) (swapPoint y) ω := by
  simp only [heightSecondFunction, heightDifferenceFunction]
  rw [BalancedPlaneLimit.normalizedHeight_transpose,
    BalancedPlaneLimit.normalizedHeight_transpose]
  push_cast
  ring

/-- The height second moment is invariant after swapping both spatial points. -/
theorem balancedPlane_heightSecondMoment_transpose (E : BalancedPlaneLimit)
    (x y : Lattice) :
    heightSecondMoment E.model.π x y =
      heightSecondMoment E.model.π (swapPoint x) (swapPoint y) := by
  unfold heightSecondMoment
  calc
    (∫ ω, heightSecondFunction x y ω ∂E.model.π) =
        ∫ ω, heightSecondFunction x y (transposeEnvironment ω) ∂E.model.π := by
      symm
      exact MeasurePreserving.integral_comp'
        (f := CelisoSymmetry.transposeMeasurableEquiv) E.measurePreserving_transpose
        (heightSecondFunction x y)
    _ = ∫ ω, heightSecondFunction (swapPoint x) (swapPoint y) ω ∂E.model.π := by
      apply integral_congr_ae
      filter_upwards [] with ω
      exact heightSecondFunction_transpose x y ω

/-- The displacement-form height second moment used by the geometric stopped
walk is exactly square-axis invariant. -/
theorem balancedPlane_V_swapPoint (E : BalancedPlaneLimit) (z : Lattice) :
    V E.model z = V E.model (swapPoint z) := by
  unfold V
  simpa only [FullPlaneWalk.swapPoint_zero] using
    balancedPlane_heightSecondMoment_transpose E z 0

/-- Before squaring, the actual height increment transports with a minus sign. -/
lemma heightDifferenceFunction_transpose (x y : Lattice) (ω : Environment) :
    heightDifferenceFunction x y (transposeEnvironment ω) =
      -heightDifferenceFunction (swapPoint x) (swapPoint y) ω := by
  simp only [heightDifferenceFunction]
  rw [BalancedPlaneLimit.normalizedHeight_transpose,
    BalancedPlaneLimit.normalizedHeight_transpose]
  push_cast
  ring

/-- Sign erasure is not a generic alternative convention: at any increment
where it held together with the actual transposition law, that increment would
be forced to vanish. -/
lemma heightDifferenceFunction_eq_zero_of_transpose_without_sign
    (x y : Lattice) (ω : Environment)
    (h : heightDifferenceFunction x y (transposeEnvironment ω) =
      heightDifferenceFunction (swapPoint x) (swapPoint y) ω) :
    heightDifferenceFunction (swapPoint x) (swapPoint y) ω = 0 := by
  rw [heightDifferenceFunction_transpose] at h
  linarith

/-- Nonzero contrapositive form of the sign obstruction. -/
lemma heightDifferenceFunction_transpose_without_sign_ne_of_ne_zero
    (x y : Lattice) (ω : Environment)
    (hne : heightDifferenceFunction (swapPoint x) (swapPoint y) ω ≠ 0) :
    heightDifferenceFunction x y (transposeEnvironment ω) ≠
      heightDifferenceFunction (swapPoint x) (swapPoint y) ω := by
  intro h
  exact hne (heightDifferenceFunction_eq_zero_of_transpose_without_sign x y ω h)

/-- Conditional component logarithmic windows on the actual balanced-plane
model.  The exact geometric-time identity, its correction, and all stopped-walk
moments are supplied by the canonical bridge.  The only statistical inputs
left here are the two genuine full-plane height estimates. -/
theorem balancedPlane_components_hMinusEnergy_log_bounds
    (E : BalancedPlaneLimit) {lambda c C : ℝ}
    (hlambda : 0 < lambda) (hlambdaOne : lambda ≤ 1)
    (hc : 0 < c) (hC : 0 < C)
    (hVlower : ∀ z, c * Real.log (1 + stoppedWalkRadius z) ≤ V E.model z)
    (hVupper : ∀ z, V E.model z ≤ C * Real.log (1 + stoppedWalkRadius z)) :
    ((c / 18 * Real.log (1 + Real.sqrt lambda⁻¹) - 1) / 2 ≤
        E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 0) ∧
      E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 0) ≤
        C * Real.log (1 + Real.sqrt (2 / lambda)) / 2) ∧
      ((c / 18 * Real.log (1 + Real.sqrt lambda⁻¹) - 1) / 2 ≤
        E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 1) ∧
      E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 1) ≤
        C * Real.log (1 + Real.sqrt (2 / lambda)) / 2) := by
  apply stationaryModel_components_hMinusEnergy_log_bounds_of_sum E.model hlambda
    (balancedPlane_hMinusEnergy_phi_zero_eq_one E hlambda)
  exact ReversibleGeometricBridge.stationaryModel_actualHeight_log_bounds_on_stoppedWalk
    E.model hlambda hlambdaOne hc hC hVlower hVupper

/-- The corresponding two-sided logarithmic growth statement.  In addition to
the genuine height estimates, the canonical small-mass window and its
`72 / c ≤ log lambda⁻¹` premise are retained, not inferred from transposition. -/
theorem balancedPlane_components_hMinusEnergy_log_growth
    (E : BalancedPlaneLimit) {lambda c C : ℝ}
    (hlambda : 0 < lambda) (hlambdaHalf : lambda ≤ 1 / 2)
    (hc : 0 < c) (hC : 0 < C) (hlarge : 72 / c ≤ Real.log lambda⁻¹)
    (hVlower : ∀ z, c * Real.log (1 + stoppedWalkRadius z) ≤ V E.model z)
    (hVupper : ∀ z, V E.model z ≤ C * Real.log (1 + stoppedWalkRadius z)) :
    (c / 144 * Real.log lambda⁻¹ ≤
        E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 0) ∧
      E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 0) ≤
        C * Real.log lambda⁻¹) ∧
      (c / 144 * Real.log lambda⁻¹ ≤
        E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 1) ∧
      E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 1) ≤
        C * Real.log lambda⁻¹) := by
  apply stationaryModel_components_hMinusEnergy_log_growth_of_sum E.model hlambda
    hlambdaHalf hc hC hlarge (balancedPlane_hMinusEnergy_phi_zero_eq_one E hlambda)
  exact ReversibleGeometricBridge.stationaryModel_actualHeight_log_bounds_on_stoppedWalk
    E.model hlambda (by linarith) hc hC hVlower hVupper

end

end SquareIce.Analysis.BalancedPlaneReversibleTranspose
