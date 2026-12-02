/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.CorrectedNaturalPhysicalResidualMean
import SquareIce.Probability.NormalizedHermitianMeshTotalVariation

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Residual-free deterministic moments of physical occupation

The completed/holding residual has zero fixed-time mean.  Combining the
resulting exact ordered-interval covariance identity with complex `L²`
Cauchy--Schwarz gives estimates directly for the integrated literal physical
occupations.  In particular, an arbitrary ordered finite mesh controls the
absolute normalized mixed occupation increments by the two normalized
diagonal occupation increments.

These are deterministic-time expectation statements.  They do not construct a
predictable version, a pathwise bracket, a mesh limit, tightness, or any
sample-path convergence.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalOccupationMoments

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalResidualMean
open SquareIce.FullPlaneWalk.JointNormalizedCovariation

/-- On an ordered interval, the real normalized diagonal corrected second
moment is exactly the real part of the correspondingly scaled increment of
the integrated literal diagonal physical occupation. -/
theorem normalizedSecondMoment_eq_re_scaled_integral_occupation_sub
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) {r t : ℝ≥0} (hrt : r ≤ t) :
    normalizedRealizedCorrectedIncrementSecondMoment a i F ω start r t =
      (((a : ℂ)⁻¹ ^ 2 *
        ((∫ z, fixedTimeHermitianOccupation i i F ω start t z
            ∂independentQuenchedLaw ω start) -
          ∫ z, fixedTimeHermitianOccupation i i F ω start r z
            ∂independentQuenchedLaw ω start)).re) := by
  have h := normalizedRealizedCorrectedIncrementCovariance_eq_integral_occupation_sub
    a i i F ω start hrt
  rw [normalizedRealizedCorrectedIncrementCovariance_diag_eq_ofReal_secondMoment] at h
  rw [← h]
  simp

/-- The scaled diagonal physical-occupation mean increment is real on every
ordered interval.  The scale zero case uses Lean's inverse-at-zero convention. -/
theorem scaled_integral_occupation_self_sub_im_eq_zero
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) {r t : ℝ≥0} (hrt : r ≤ t) :
    (((a : ℂ)⁻¹ ^ 2 *
      ((∫ z, fixedTimeHermitianOccupation i i F ω start t z
          ∂independentQuenchedLaw ω start) -
        ∫ z, fixedTimeHermitianOccupation i i F ω start r z
          ∂independentQuenchedLaw ω start)).im) = 0 := by
  have h := normalizedRealizedCorrectedIncrementCovariance_diag_eq_ofReal_secondMoment
    a i F ω start r t
  rw [normalizedRealizedCorrectedIncrementCovariance_eq_integral_occupation_sub
    a i i F ω start hrt] at h
  simpa using congrArg Complex.im h

/-- The normalized diagonal physical-occupation mean increment is nonnegative. -/
theorem scaled_integral_occupation_self_sub_nonneg
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) {r t : ℝ≥0} (hrt : r ≤ t) :
    0 ≤ (((a : ℂ)⁻¹ ^ 2 *
      ((∫ z, fixedTimeHermitianOccupation i i F ω start t z
          ∂independentQuenchedLaw ω start) -
        ∫ z, fixedTimeHermitianOccupation i i F ω start r z
          ∂independentQuenchedLaw ω start)).re) := by
  rw [← normalizedSecondMoment_eq_re_scaled_integral_occupation_sub a i F ω start hrt]
  exact normalizedRealizedCorrectedIncrementSecondMoment_nonneg a i F ω start r t

/-- **Residual-free physical cross-occupation Cauchy--Schwarz.**  The actual
normalized mixed occupation mean on an ordered interval is bounded by the two
actual normalized diagonal occupation means.  No residual term remains. -/
theorem norm_scaled_integral_occupation_sub_sq_le
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) {r t : ℝ≥0} (hrt : r ≤ t) :
    ‖(a : ℂ)⁻¹ ^ 2 *
      ((∫ z, fixedTimeHermitianOccupation i j F ω start t z
          ∂independentQuenchedLaw ω start) -
        ∫ z, fixedTimeHermitianOccupation i j F ω start r z
          ∂independentQuenchedLaw ω start)‖ ^ 2 ≤
      (((a : ℂ)⁻¹ ^ 2 *
        ((∫ z, fixedTimeHermitianOccupation i i F ω start t z
            ∂independentQuenchedLaw ω start) -
          ∫ z, fixedTimeHermitianOccupation i i F ω start r z
            ∂independentQuenchedLaw ω start)).re) *
      (((a : ℂ)⁻¹ ^ 2 *
        ((∫ z, fixedTimeHermitianOccupation j j F ω start t z
            ∂independentQuenchedLaw ω start) -
          ∫ z, fixedTimeHermitianOccupation j j F ω start r z
            ∂independentQuenchedLaw ω start)).re) := by
  have h := norm_normalizedRealizedCorrectedIncrementCovariance_sq_le
    a i j F ω start r t
  rw [normalizedRealizedCorrectedIncrementCovariance_eq_integral_occupation_sub
      a i j F ω start hrt,
    normalizedSecondMoment_eq_re_scaled_integral_occupation_sub a i F ω start hrt,
    normalizedSecondMoment_eq_re_scaled_integral_occupation_sub a j F ω start hrt] at h
  exact h

/-- **Residual-free finite-mesh physical occupation total variation.**  The
squared sum of the absolute normalized mixed mean increments is bounded by the
product of the two full-window normalized diagonal mean increments. -/
theorem sum_norm_scaled_integral_occupation_sub_mesh_sq_le
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (q : ℕ → ℝ≥0) (hq : ∀ k, q k ≤ q (k + 1)) (n : ℕ) :
    (∑ k : Fin n, ‖(a : ℂ)⁻¹ ^ 2 *
      ((∫ z, fixedTimeHermitianOccupation i j F ω start (q (k + 1)) z
          ∂independentQuenchedLaw ω start) -
        ∫ z, fixedTimeHermitianOccupation i j F ω start (q k) z
          ∂independentQuenchedLaw ω start)‖) ^ 2 ≤
      (((a : ℂ)⁻¹ ^ 2 *
        ((∫ z, fixedTimeHermitianOccupation i i F ω start (q n) z
            ∂independentQuenchedLaw ω start) -
          ∫ z, fixedTimeHermitianOccupation i i F ω start (q 0) z
            ∂independentQuenchedLaw ω start)).re) *
      (((a : ℂ)⁻¹ ^ 2 *
        ((∫ z, fixedTimeHermitianOccupation j j F ω start (q n) z
            ∂independentQuenchedLaw ω start) -
          ∫ z, fixedTimeHermitianOccupation j j F ω start (q 0) z
            ∂independentQuenchedLaw ω start)).re) := by
  have h0n : q 0 ≤ q n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (hq n)
  have h := sum_norm_normalizedRealizedCorrectedIncrementCovariance_mesh_sq_le
    a i j F ω start q hq n
  rw [normalizedSecondMoment_eq_re_scaled_integral_occupation_sub a i F ω start h0n,
    normalizedSecondMoment_eq_re_scaled_integral_occupation_sub a j F ω start h0n] at h
  have heq (k : Fin n) :
      normalizedRealizedCorrectedIncrementCovariance a i j F ω start (q k) (q (k + 1)) =
        (a : ℂ)⁻¹ ^ 2 *
          ((∫ z, fixedTimeHermitianOccupation i j F ω start (q (k + 1)) z
              ∂independentQuenchedLaw ω start) -
            ∫ z, fixedTimeHermitianOccupation i j F ω start (q k) z
              ∂independentQuenchedLaw ω start) :=
    normalizedRealizedCorrectedIncrementCovariance_eq_integral_occupation_sub
      a i j F ω start (hq k)
  simp_rw [heq] at h
  exact h

end

end SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalOccupationMoments
