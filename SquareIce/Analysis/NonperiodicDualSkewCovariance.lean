/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
http://www.apache.org/licenses/LICENSE-2.0
-/
import SquareIce.Analysis.NonperiodicGreenLowerWindow

/-!
# Nonperiodic Green covariance of the actual dual-skew energy

For a physical source `V`, let `x` be its reversible massive minimizer and
let `W = A x` be the literal skew field at that minimizer.  The dual-skew
energy is the reversible dual energy of `W`.  This module writes that energy
as the same nonperiodic Green--covariance series already available for the
physical source.  A pointwise comparison of the two lattice covariances then
implies the exact three-halves dual-skew estimate.

No period, spectral measure, reversible/full-response identification, or
nonnegativity of either covariance is assumed.  The covariance comparison in
the last theorem is an explicit remaining statistical estimate; it is not a
proof of that estimate.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology Real
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter Set
open Classical

namespace SquareIce.Analysis.NonperiodicWalkEnergy

open SquareIce SquareIce.InfiniteVolume SquareIce.FullPlaneWalk
open SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair
open SquareIce.MassiveHeat InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect

noncomputable section

/-- Nonnegative Green weights preserve a pointwise comparison of literal
base-field covariances.  Both nonperiodic series are summable, including when
some covariance coefficients are negative. -/
theorem walkDualEnergy_evenLift_le_of_baseCovariance_le
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (V W : D.H) (C : ℝ)
    (hcov : ∀ z : Lattice,
      re ⟪W, D.translateL z W⟫_ℂ ≤ C * re ⟪V, D.translateL z V⟫_ℂ) :
    walkDualEnergy D μ (evenLift D 2 W) ≤
      C * walkDualEnergy D μ (evenLift D 2 V) := by
  calc
    walkDualEnergy D μ (evenLift D 2 W) =
        ∑' z : Lattice, massiveWalkKernel μ z *
          re ⟪evenLift D 2 W,
            PhaseAugmented.translateLp D 2 z (evenLift D 2 W)⟫_ℂ :=
      walkDualEnergy_eq_tsum_real_covariance D hμ _
    _ ≤ ∑' z : Lattice, C * (massiveWalkKernel μ z *
          re ⟪evenLift D 2 V,
            PhaseAugmented.translateLp D 2 z (evenLift D 2 V)⟫_ℂ) := by
      apply (summable_real_covarianceTerm D hμ (evenLift D 2 W)).tsum_le_tsum
      · intro z
        rw [covariance_evenLift, covariance_evenLift]
        simpa only [mul_assoc, mul_comm, mul_left_comm] using
          mul_le_mul_of_nonneg_left (hcov z) (massiveWalkKernel_nonneg μ z)
      · exact (summable_real_covarianceTerm D hμ (evenLift D 2 V)).mul_left C
    _ = C * walkDualEnergy D μ (evenLift D 2 V) := by
      rw [tsum_mul_left, walkDualEnergy_eq_tsum_real_covariance D hμ]

/-- The actual dual-skew energy is twice the nonperiodic walk dual energy of
the literal skew field at the reversible minimizer. -/
theorem dualSkewEnergy_eq_two_mul_walkDualEnergy_skew_reversibleMinimizer
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.dissipativeSkewPair.dualSkewEnergy hlambda V =
      2 * walkDualEnergy D (2 * lambda)
        (evenLift D 2 (D.dissipativeSkewPair.A
          ((D.dissipativeSkewPair.hEquiv hlambda).symm V))) := by
  exact hMinusEnergy_eq_two_mul_walkDualEnergy_evenLift D hlambda _

/-- Exact full-plane Green--covariance series for the actual dual-skew energy.
The source field is `A H_lambda⁻¹ V`, not the original source `V`, and the
augmented walk mass is exactly `2 * lambda`. -/
theorem dualSkewEnergy_eq_two_tsum_baseCovariance_skew_reversibleMinimizer
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.dissipativeSkewPair.dualSkewEnergy hlambda V =
      2 * ∑' z : Lattice, massiveWalkKernel (2 * lambda) z *
        re ⟪D.dissipativeSkewPair.A
            ((D.dissipativeSkewPair.hEquiv hlambda).symm V),
          D.translateL z (D.dissipativeSkewPair.A
            ((D.dissipativeSkewPair.hEquiv hlambda).symm V))⟫_ℂ := by
  rw [dualSkewEnergy_eq_two_mul_walkDualEnergy_skew_reversibleMinimizer D hlambda,
    walkDualEnergy_eq_tsum_real_covariance D (by positivity : 0 < 2 * lambda)]
  congr 1
  apply tsum_congr
  intro z
  rw [covariance_evenLift]

/-- **Three-halves estimate from a full-plane covariance comparison.**
Writing `a = hMinusEnergy hlambda V` and `W = A H_lambda⁻¹ V`, pointwise
control of the covariance of `W` by `K * sqrt a` times that of `V` gives the
exact dual-skew input `dualSkewEnergy ≤ K * a * sqrt a`.  This is a criterion
for the actual nonperiodic physical operator, not a periodic or derivative
surrogate.  The displayed covariance estimate remains to be proved in any
application; no sign is imposed on the individual source covariances. -/
theorem dualSkewEnergy_le_of_skew_baseCovariance_le
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H)
    {K : ℝ}
    (hcov : ∀ z : Lattice,
      re ⟪D.dissipativeSkewPair.A
          ((D.dissipativeSkewPair.hEquiv hlambda).symm V),
        D.translateL z (D.dissipativeSkewPair.A
          ((D.dissipativeSkewPair.hEquiv hlambda).symm V))⟫_ℂ ≤
        (K * Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V)) *
          re ⟪V, D.translateL z V⟫_ℂ) :
    D.dissipativeSkewPair.dualSkewEnergy hlambda V ≤
      K * D.dissipativeSkewPair.hMinusEnergy hlambda V *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V) := by
  have hcompare := walkDualEnergy_evenLift_le_of_baseCovariance_le
    D (by positivity : 0 < 2 * lambda) V
      (D.dissipativeSkewPair.A
        ((D.dissipativeSkewPair.hEquiv hlambda).symm V))
      (K * Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V)) hcov
  calc
    D.dissipativeSkewPair.dualSkewEnergy hlambda V =
        2 * walkDualEnergy D (2 * lambda)
          (evenLift D 2 (D.dissipativeSkewPair.A
            ((D.dissipativeSkewPair.hEquiv hlambda).symm V))) :=
      dualSkewEnergy_eq_two_mul_walkDualEnergy_skew_reversibleMinimizer D hlambda V
    _ ≤ 2 * ((K * Real.sqrt
          (D.dissipativeSkewPair.hMinusEnergy hlambda V)) *
        walkDualEnergy D (2 * lambda) (evenLift D 2 V)) :=
      mul_le_mul_of_nonneg_left hcompare (by norm_num)
    _ = K * D.dissipativeSkewPair.hMinusEnergy hlambda V *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V) := by
      have hbase := hMinusEnergy_eq_two_mul_walkDualEnergy_evenLift D hlambda V
      calc
        _ = (K * Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V)) *
            (2 * walkDualEnergy D (2 * lambda) (evenLift D 2 V)) := by ring
        _ = (K * Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V)) *
            D.dissipativeSkewPair.hMinusEnergy hlambda V := by rw [← hbase]
        _ = _ := by ring

end

end SquareIce.Analysis.NonperiodicWalkEnergy
