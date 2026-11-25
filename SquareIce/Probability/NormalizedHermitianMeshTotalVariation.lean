/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.JointNormalizedMeshCovariation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option maxHeartbeats 1000000

/-!
# Total variation of normalized Hermitian covariance on a finite mesh

Complex `L²` Cauchy--Schwarz controls every off-diagonal corrected-increment
covariance by the two literal diagonal second moments.  Summing this estimate
with finite Cauchy--Schwarz and using the exact covariance telescope controls
the sum of the *absolute* block covariances, not merely their signed sum.

No fourth-moment, independence, isotropy, bracket-convergence or tightness
assumption is introduced.  The conclusion is a deterministic covariance
estimate, not an `L²` estimate for the random predictable covariation.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.JointNormalizedCovariation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

/-- Complex `L²` Cauchy--Schwarz in the orientation `X * conj Y`. -/
private lemma norm_integral_mul_conj_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℂ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ‖∫ z, X z * conj (Y z) ∂μ‖ ^ 2 ≤
      (∫ z, ‖X z‖ ^ 2 ∂μ) * ∫ z, ‖Y z‖ ^ 2 ∂μ := by
  let x : Lp ℂ 2 μ := hX.toLp X
  let y : Lp ℂ 2 μ := hY.toLp Y
  have hx : x =ᵐ[μ] X := hX.coeFn_toLp
  have hy : y =ᵐ[μ] Y := hY.coeFn_toLp
  have hinner : inner ℂ y x = ∫ z, X z * conj (Y z) ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx, hy] with z hzX hzY
    simp only [RCLike.inner_apply, starRingEnd_apply]
    rw [hzY, hzX]
  have hnorm (Z : Ω → ℂ) (hZ : MemLp Z 2 μ) (w : Lp ℂ 2 μ)
      (hw : w = hZ.toLp Z) : ‖w‖ ^ 2 = ∫ z, ‖Z z‖ ^ 2 ∂μ := by
    subst w
    rw [Lp.norm_toLp, hZ.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    let I : ℝ := ∫ z, ‖Z z‖ ^ 2 ∂μ
    have hI : 0 ≤ I := integral_nonneg fun z => sq_nonneg _
    have hr : 0 ≤ I ^ (2 : ℝ)⁻¹ := Real.rpow_nonneg hI _
    change (ENNReal.ofReal (I ^ (2 : ℝ)⁻¹)).toReal ^ 2 = I
    rw [ENNReal.toReal_ofReal hr, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt hI]
  have hxnorm : ‖x‖ ^ 2 = ∫ z, ‖X z‖ ^ 2 ∂μ := hnorm X hX x rfl
  have hynorm : ‖y‖ ^ 2 = ∫ z, ‖Y z‖ ^ 2 ∂μ := hnorm Y hY y rfl
  have hc := norm_inner_le_norm (𝕜 := ℂ) y x
  rw [hinner] at hc
  have hsq : ‖∫ z, X z * conj (Y z) ∂μ‖ ^ 2 ≤ (‖y‖ * ‖x‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hc
  rw [mul_pow, hynorm, hxnorm] at hsq
  simpa only [mul_comm] using hsq

/-- The real diagonal second moment of a genuinely normalized corrected
increment.  Lean's inverse-at-zero convention is retained for every real `a`. -/
noncomputable def normalizedRealizedCorrectedIncrementSecondMoment
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s t : ℝ≥0) : ℝ :=
  ∫ z, ‖(a : ℂ)⁻¹ * realizedCorrectedVectorIncrement F ω start s t z i‖ ^ 2
    ∂independentQuenchedLaw ω start

lemma normalizedRealizedCorrectedIncrementSecondMoment_nonneg
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s t : ℝ≥0) :
    0 ≤ normalizedRealizedCorrectedIncrementSecondMoment a i F ω start s t :=
  integral_nonneg fun _z => sq_nonneg _

/-- The diagonal Hermitian entry is exactly the real normalized `L²` moment. -/
theorem normalizedRealizedCorrectedIncrementCovariance_diag_eq_ofReal_secondMoment
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s t : ℝ≥0) :
    normalizedRealizedCorrectedIncrementCovariance a i i F ω start s t =
      (normalizedRealizedCorrectedIncrementSecondMoment a i F ω start s t : ℂ) := by
  rw [← integral_inv_mul_increment_mul_conj_increment_eq_normalizedCovariance]
  unfold normalizedRealizedCorrectedIncrementSecondMoment
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

/-- **Per-block Hermitian Cauchy--Schwarz on the actual corrected path.**
The arbitrary off-diagonal entry is retained and bounded by the two actual
normalized diagonal second moments. -/
theorem norm_normalizedRealizedCorrectedIncrementCovariance_sq_le
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s t : ℝ≥0) :
    ‖normalizedRealizedCorrectedIncrementCovariance a i j F ω start s t‖ ^ 2 ≤
      normalizedRealizedCorrectedIncrementSecondMoment a i F ω start s t *
        normalizedRealizedCorrectedIncrementSecondMoment a j F ω start s t := by
  let P := independentQuenchedLaw ω start
  let D := realizedCorrectedVectorIncrement F ω start
  have hXi : MemLp (fun z => (a : ℂ)⁻¹ * D s t z i) 2 P := by
    change MemLp ((a : ℂ)⁻¹ • fun z => D s t z i) 2 P
    exact (memLp_realizedCorrectedIncrement_two i F ω start s t).const_smul (a : ℂ)⁻¹
  have hYj : MemLp (fun z => (a : ℂ)⁻¹ * D s t z j) 2 P := by
    change MemLp ((a : ℂ)⁻¹ • fun z => D s t z j) 2 P
    exact (memLp_realizedCorrectedIncrement_two j F ω start s t).const_smul (a : ℂ)⁻¹
  rw [← integral_inv_mul_increment_mul_conj_increment_eq_normalizedCovariance]
  exact norm_integral_mul_conj_sq_le hXi hYj

/-- Summing either diagonal second moment over an ordered mesh gives the
second moment of the whole increment. -/
theorem normalizedRealizedCorrectedIncrementSecondMoment_mesh
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (q : ℕ → ℝ≥0) (hq : ∀ k, q k ≤ q (k + 1)) (n : ℕ) :
    ∑ k : Fin n, normalizedRealizedCorrectedIncrementSecondMoment
      a i F ω start (q k) (q (k + 1)) =
    normalizedRealizedCorrectedIncrementSecondMoment a i F ω start (q 0) (q n) := by
  have h := normalizedRealizedCorrectedIncrementCovariance_mesh
    a i i F ω start q hq n
  rw [normalizedRealizedCorrectedIncrementCovariance_diag_eq_ofReal_secondMoment] at h
  simp_rw [normalizedRealizedCorrectedIncrementCovariance_diag_eq_ofReal_secondMoment] at h
  exact_mod_cast h.symm

/-- **Squared total-variation bound on an arbitrary ordered finite mesh.**
The left side sums absolute off-diagonal block covariances with no triangle
inequality discard.  The right side is the product of the two full-increment
normalized second moments. -/
theorem sum_norm_normalizedRealizedCorrectedIncrementCovariance_mesh_sq_le
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (q : ℕ → ℝ≥0) (hq : ∀ k, q k ≤ q (k + 1)) (n : ℕ) :
    (∑ k : Fin n, ‖normalizedRealizedCorrectedIncrementCovariance
      a i j F ω start (q k) (q (k + 1))‖) ^ 2 ≤
      normalizedRealizedCorrectedIncrementSecondMoment a i F ω start (q 0) (q n) *
        normalizedRealizedCorrectedIncrementSecondMoment a j F ω start (q 0) (q n) := by
  let C : Fin n → ℝ := fun k => ‖normalizedRealizedCorrectedIncrementCovariance
    a i j F ω start (q k) (q (k + 1))‖
  let Mi : Fin n → ℝ := fun k => normalizedRealizedCorrectedIncrementSecondMoment
    a i F ω start (q k) (q (k + 1))
  let Mj : Fin n → ℝ := fun k => normalizedRealizedCorrectedIncrementSecondMoment
    a j F ω start (q k) (q (k + 1))
  have hsum := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Fin n))
    (r := C) (f := Mi) (g := Mj)
    (fun k _ => normalizedRealizedCorrectedIncrementSecondMoment_nonneg
      a i F ω start (q k) (q (k + 1)))
    (fun k _ => normalizedRealizedCorrectedIncrementSecondMoment_nonneg
      a j F ω start (q k) (q (k + 1)))
    (fun k _ => norm_normalizedRealizedCorrectedIncrementCovariance_sq_le
      a i j F ω start (q k) (q (k + 1)))
  change (∑ k : Fin n, C k) ^ 2 ≤ (∑ k : Fin n, Mi k) * ∑ k : Fin n, Mj k at hsum
  rw [normalizedRealizedCorrectedIncrementSecondMoment_mesh a i F ω start q hq n,
    normalizedRealizedCorrectedIncrementSecondMoment_mesh a j F ω start q hq n] at hsum
  exact hsum

/-- Unsquared form of the mesh total-variation estimate. -/
theorem sum_norm_normalizedRealizedCorrectedIncrementCovariance_mesh_le
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (q : ℕ → ℝ≥0) (hq : ∀ k, q k ≤ q (k + 1)) (n : ℕ) :
    (∑ k : Fin n, ‖normalizedRealizedCorrectedIncrementCovariance
      a i j F ω start (q k) (q (k + 1))‖) ≤
      Real.sqrt (normalizedRealizedCorrectedIncrementSecondMoment
        a i F ω start (q 0) (q n)) *
      Real.sqrt (normalizedRealizedCorrectedIncrementSecondMoment
        a j F ω start (q 0) (q n)) := by
  have hs := sum_norm_normalizedRealizedCorrectedIncrementCovariance_mesh_sq_le
    a i j F ω start q hq n
  have hS : 0 ≤ ∑ k : Fin n, ‖normalizedRealizedCorrectedIncrementCovariance
      a i j F ω start (q k) (q (k + 1))‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hR : 0 ≤ Real.sqrt (normalizedRealizedCorrectedIncrementSecondMoment
        a i F ω start (q 0) (q n)) *
      Real.sqrt (normalizedRealizedCorrectedIncrementSecondMoment
        a j F ω start (q 0) (q n)) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ hS hR).mp
  calc
    _ ≤ normalizedRealizedCorrectedIncrementSecondMoment a i F ω start (q 0) (q n) *
        normalizedRealizedCorrectedIncrementSecondMoment a j F ω start (q 0) (q n) := hs
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (normalizedRealizedCorrectedIncrementSecondMoment_nonneg
        a i F ω start (q 0) (q n)), Real.sq_sqrt
        (normalizedRealizedCorrectedIncrementSecondMoment_nonneg a j F ω start (q 0) (q n))]

end

end SquareIce.FullPlaneWalk.JointNormalizedCovariation
