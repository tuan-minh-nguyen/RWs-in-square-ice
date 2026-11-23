import SquareIce.Probability.FullPlanePoissonResolvent
import SquareIce.InfiniteVolume.DirichletEnergy

/-!
# Laplace/resolvent bridge for the actual full-plane walk

The full-plane contraction on all of `L²` is not assumed here. For a bounded
measurable observable, the exact outgoing skeleton gives a uniform bound for
every power of `outgoingT0`. That single-orbit bound is enough for the
positive-time Laplace integral and for the fundamental-theorem-of-calculus
proof of the resolvent equation. Coercivity of the actual generator then
identifies the Laplace vector with `StationaryModel.resolventEquiv`.

Provenance: the single-orbit FTC lemmas adapt the proof pattern of the local
`SquareIce/Analysis/OperatorSemigroup.lean`; that file records its
Lattice-Probability/Apache-2.0 upstream provenance. The Poisson-norm argument
similarly generalizes the local `FinitePoisson.norm_poissonOrbit_le` proof.
The full-plane assembly and raw annealed-response consequences are new here;
no external code is vendored by this file.
-/

noncomputable section

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProduct ComplexConjugate

namespace SquareIce.Analysis.FinitePoisson

open SquareIce.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A Poisson mixture is bounded whenever the powers on its single orbit have
one common bound. Unlike `norm_poissonOrbit_le`, this does not require `Q` to
be a contraction on every vector. -/
theorem norm_poissonOrbit_le_of_pow_norm_le (Q : E →L[ℂ] E) (u : E)
    (M : ℝ) {t : ℝ} (ht : 0 ≤ t) (hpow : ∀ n : ℕ, ‖(Q ^ n) u‖ ≤ M) :
    ‖poissonOrbit Q t u‖ ≤ M := by
  let w : ℕ → ℝ := fun n => rateTwoPoissonWeight t n
  have hw (n : ℕ) : 0 ≤ w n := rateTwoPoissonWeight_nonneg ht n
  have hmajor : Summable (fun n => w n * M) :=
    (summable_rateTwoPoissonWeight t).mul_right M
  have hnorm (n : ℕ) : ‖w n • (Q ^ n) u‖ ≤ w n * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw n)]
    exact mul_le_mul_of_nonneg_left (hpow n) (hw n)
  have hnorms : Summable (fun n => ‖w n • (Q ^ n) u‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hnorm hmajor
  calc
    ‖poissonOrbit Q t u‖ = ‖∑' n : ℕ, w n • (Q ^ n) u‖ := rfl
    _ ≤ ∑' n : ℕ, ‖w n • (Q ^ n) u‖ := norm_tsum_le_tsum_norm hnorms
    _ ≤ ∑' n : ℕ, w n * M := Summable.tsum_le_tsum hnorm hnorms hmajor
    _ = M := by rw [tsum_mul_right, tsum_rateTwoPoissonWeight, one_mul]

end SquareIce.Analysis.FinitePoisson

namespace SquareIce.Analysis

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E

omit [CompleteSpace E] in
/-- A single semigroup orbit supplies the same damping majorant as a global
contraction hypothesis. -/
theorem dampedOrbit_norm_le_of_orbit (G : E →L[ℂ] E) (lambda : ℝ) (u : E)
    (M : ℝ) (horbit : ∀ t : ℝ, 0 ≤ t → ‖operatorSemigroup G t u‖ ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖dampedOrbit G lambda u t‖ ≤ Real.exp (-lambda * t) * M := by
  rw [dampedOrbit, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (horbit t ht) (Real.exp_pos _).le

/-- Positive-time integrability needs only a bound on the orbit being
integrated, not an operator-norm contraction estimate. -/
theorem integrableOn_dampedOrbit_of_orbit (G : E →L[ℂ] E) {lambda : ℝ}
    (hlambda : 0 < lambda) (u : E) (M : ℝ)
    (horbit : ∀ t : ℝ, 0 ≤ t → ‖operatorSemigroup G t u‖ ≤ M) :
    IntegrableOn (dampedOrbit G lambda u) (Set.Ioi 0) := by
  apply Integrable.mono'
    ((integrableOn_exp_mul_Ioi (a := -lambda) (by linarith) 0).mul_const M)
  · exact (continuous_iff_continuousAt.2 fun t =>
      (dampedOrbit_hasDerivAt G lambda t u).continuousAt).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [neg_mul] using dampedOrbit_norm_le_of_orbit G lambda u M horbit ht.le

omit [CompleteSpace E] in
/-- The damped orbit tends to zero under a single-orbit bound. -/
theorem tendsto_dampedOrbit_atTop_of_orbit (G : E →L[ℂ] E) {lambda : ℝ}
    (hlambda : 0 < lambda) (u : E) (M : ℝ)
    (horbit : ∀ t : ℝ, 0 ≤ t → ‖operatorSemigroup G t u‖ ≤ M) :
    Tendsto (dampedOrbit G lambda u) atTop (nhds 0) := by
  have hM : 0 ≤ M := (norm_nonneg (operatorSemigroup G 0 u)).trans (horbit 0 le_rfl)
  rw [Metric.tendsto_atTop]
  intro epsilon hepsilon
  have hexp : Tendsto (fun t : ℝ => Real.exp (-lambda * t) * M) atTop (nhds 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hlambda)).mul_const M
    simpa only [Function.comp_apply, id_eq, zero_mul, neg_mul] using h
  rw [Metric.tendsto_atTop] at hexp
  obtain ⟨a, ha⟩ := hexp epsilon hepsilon
  refine ⟨max a 0, fun b hb => ?_⟩
  rw [dist_zero_right]
  exact (dampedOrbit_norm_le_of_orbit G lambda u M horbit
    (le_trans (le_max_right _ _) hb)).trans_lt
    (by simpa [dist_zero_right, abs_of_nonneg hM] using
      ha b (le_trans (le_max_left _ _) hb))

/-- The resolvent applied to a damped orbit is integrable under the same
single-orbit hypothesis. -/
theorem integrableOn_resolvent_dampedOrbit_of_orbit (G : E →L[ℂ] E)
    {lambda : ℝ} (hlambda : 0 < lambda) (u : E) (M : ℝ)
    (horbit : ∀ t : ℝ, 0 ≤ t → ‖operatorSemigroup G t u‖ ≤ M) :
    IntegrableOn (fun t => resolventOperator G lambda (dampedOrbit G lambda u t))
      (Set.Ioi 0) :=
  (resolventOperator G lambda).integrable_comp
    (integrableOn_dampedOrbit_of_orbit G hlambda u M horbit)

/-- The Laplace vector solves the genuine resolvent equation whenever its own
orbit has exponential integrability witnessed by `M`. -/
theorem resolventOperator_laplaceVector_of_orbit (G : E →L[ℂ] E)
    {lambda : ℝ} (hlambda : 0 < lambda) (u : E) (M : ℝ)
    (horbit : ∀ t : ℝ, 0 ≤ t → ‖operatorSemigroup G t u‖ ≤ M) :
    resolventOperator G lambda (laplaceVector G lambda u) = u := by
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0 : ℝ)) (m := (0 : E))
    (fun t _ => dampedOrbit_hasDerivAt G lambda t u)
    ((integrableOn_resolvent_dampedOrbit_of_orbit G hlambda u M horbit).neg)
    (tendsto_dampedOrbit_atTop_of_orbit G hlambda u M horbit)
  rw [integral_neg] at hFTC
  rw [laplaceVector, ← ContinuousLinearMap.integral_comp_comm]
  · apply neg_injective
    simpa [dampedOrbit, operatorSemigroup] using hFTC
  exact integrableOn_dampedOrbit_of_orbit G hlambda u M horbit

end SquareIce.Analysis

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce FullPlaneWalk
open SquareIce.Analysis SquareIce.Analysis.FinitePoisson

variable (D : StationaryModel)

/-- The actual semigroup on a bounded measurable observable inherits the
observable's uniform bound from the all-order outgoing skeleton. -/
theorem norm_operatorSemigroup_toL2_le (F : BoundedObservable) {t : ℝ}
    (ht : 0 ≤ t) : ‖operatorSemigroup D.G t (F.toL2 D)‖ ≤ F.bound := by
  rw [← poissonOrbit_outgoingT0_eq_operatorSemigroup]
  exact norm_poissonOrbit_le_of_pow_norm_le D.outgoingT0 (F.toL2 D) F.bound ht
    (norm_outgoingT0_pow_toL2_le D F)

/-- The positive-time Laplace integrability premise, proved from the genuine
outgoing walk rather than postulated as a global contraction. -/
theorem integrableOn_dampedOrbit_toL2 (F : BoundedObservable) {lambda : ℝ}
    (hlambda : 0 < lambda) :
    IntegrableOn (dampedOrbit D.G lambda (F.toL2 D)) (Set.Ioi 0) :=
  integrableOn_dampedOrbit_of_orbit D.G hlambda (F.toL2 D) F.bound
    (fun _ ht => D.norm_operatorSemigroup_toL2_le F ht)

/-- The Laplace vector of the actual full-plane semigroup solves the actual
positive-mass resolvent equation on every bounded measurable observable. -/
theorem resolventOperator_laplaceVector_toL2 (F : BoundedObservable)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    resolventOperator D.G lambda (laplaceVector D.G lambda (F.toL2 D)) =
      F.toL2 D :=
  resolventOperator_laplaceVector_of_orbit D.G hlambda (F.toL2 D) F.bound
    (fun _ ht => D.norm_operatorSemigroup_toL2_le F ht)

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce FullPlaneWalk
open SquareIce.Analysis SquareIce.Analysis.FinitePoisson

variable (D : StationaryModel)

/-- Coercivity identifies the Laplace vector with the previously constructed
bounded inverse of the actual full-plane generator. -/
theorem resolventEquiv_toL2_eq_laplaceVector (F : BoundedObservable)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    D.resolventEquiv hlambda (F.toL2 D) = laplaceVector D.G lambda (F.toL2 D) := by
  apply (D.lambda_sub_G_bijective hlambda).1
  rw [D.resolventEquiv_spec]
  have h := D.resolventOperator_laplaceVector_toL2 F hlambda
  have heq : resolventOperator D.G lambda =
      ((lambda : ℂ) • ContinuousLinearMap.id ℂ D.H - D.G) := by
    ext v
    simp [SquareIce.Analysis.resolventOperator]
  rw [← heq]
  exact h.symm

/-- **Genuine full-plane operator Laplace representation.** The time integral
uses `operatorSemigroup D.G`, whose response was identified with the outgoing
Poisson walk, and the right side is the coercive inverse of `lambda - D.G`. -/
theorem integral_damped_semigroup_toL2 (F : BoundedObservable) {lambda : ℝ}
    (hlambda : 0 < lambda) :
    (∫ t in Set.Ioi 0, Real.exp (-lambda * t) •
      operatorSemigroup D.G t (F.toL2 D)) =
        D.resolventEquiv hlambda (F.toL2 D) := by
  rw [D.resolventEquiv_toL2_eq_laplaceVector F hlambda]
  rfl

/-- The resulting Laplace-vector estimate uses the honest observable bound;
it does not assert the missing global `L²` semigroup contraction. -/
theorem laplaceVector_toL2_norm_le (F : BoundedObservable) {lambda : ℝ}
    (hlambda : 0 < lambda) :
    ‖laplaceVector D.G lambda (F.toL2 D)‖ ≤ lambda⁻¹ * F.bound := by
  rw [← D.resolventEquiv_toL2_eq_laplaceVector F hlambda]
  exact (D.resolventEquiv_norm_le hlambda (F.toL2 D)).trans
    (mul_le_mul_of_nonneg_left (F.norm_toL2_le D) (inv_nonneg.mpr hlambda.le))

/-- Bijectivity from the coercive form supplies the operator-algebra unit
premise used by the resolvent-Hessian calculation. -/
theorem isUnit_lambda_sub_G {lambda : ℝ} (hlambda : 0 < lambda) :
    IsUnit (algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) - D.G) := by
  apply FiniteGreenKubo.isUnit_algebraMap_sub_of_bijective
  simpa [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def] using
    D.lambda_sub_G_bijective hlambda

/-- The Banach-algebra inverse on vectors is literally the coercive resolvent,
not a second inverse model. -/
theorem ringInverse_lambda_sub_G_apply {lambda : ℝ} (hlambda : 0 < lambda)
    (f : D.H) :
    Ring.inverse (algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) - D.G) f =
      D.resolventEquiv hlambda f := by
  let M : D.H →L[ℂ] D.H := algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) - D.G
  apply (D.lambda_sub_G_bijective hlambda).1
  change M (Ring.inverse M f) = M (D.resolventEquiv hlambda f)
  calc
    M (Ring.inverse M f) = f := by
      have h := congrArg (fun T : D.H →L[ℂ] D.H => T f)
        (Ring.mul_inverse_cancel M (D.isUnit_lambda_sub_G hlambda))
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        one_apply_eq_self] using h
    _ = M (D.resolventEquiv hlambda f) := (D.resolventEquiv_spec hlambda f).symm

/-- **True-drift Green--Kubo trace with no residual invertibility premise.**
The drift is `D.phi`, and every resolvent on the right is the coercive inverse
of the actual full-plane `D.G`. The left side remains the operator-resolvent
tilt characteristic; this theorem does not claim the still-missing Laplace
representation for nonzero tilt. -/
theorem greenKubo_stationary_fullPlane_coercive (lambda : ℝ)
    (hlambda : 0 < lambda) :
    (lambda : ℂ) ^ 2 * ∑ i : Axis, (-deriv (deriv fun t =>
      FiniteGreenKubo.multiCharacteristic
        (FiniteGreenKubo.operatorExpectation D.expectation D.one)
        (lambda : ℂ) D.G D.B D.C (Function.update 0 i t)) 0) =
      2 + 2 * ∑ i : Axis, D.correlation (D.phi i)
        (D.resolventEquiv hlambda (D.phi i)) := by
  have h := D.greenKubo_stationary_fullPlane lambda hlambda
    (D.isUnit_lambda_sub_G hlambda)
  simpa only [D.ringInverse_lambda_sub_G_apply hlambda] using h

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce FullPlaneWalk
open SquareIce.Analysis SquareIce.Analysis.FinitePoisson

variable (D : StationaryModel)

/-- Expectation of the operator Laplace identity, with the continuous linear
map moved through the proved Bochner integral. -/
theorem integral_expectation_damped_semigroup_toL2 (F : BoundedObservable)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    (∫ t in Set.Ioi 0, Real.exp (-lambda * t) •
      D.expectation (operatorSemigroup D.G t (F.toL2 D))) =
        D.expectation (D.resolventEquiv hlambda (F.toL2 D)) := by
  rw [← D.integral_damped_semigroup_toL2 F hlambda]
  rw [← ContinuousLinearMap.integral_comp_comm]
  · apply integral_congr_ae
    filter_upwards with t
    exact (D.expectation.map_smul_of_tower _ _).symm
  exact D.integrableOn_dampedOrbit_toL2 F hlambda

/-- The raw annealed response of the constructed walk, extended arbitrarily by
zero at negative times. The Laplace results below integrate only over
`Set.Ioi 0`, where no extension convention is used. -/
noncomputable def annealedTimeResponse (F : BoundedObservable) (t : ℝ) : ℂ :=
  if ht : 0 ≤ t then
    ∫ ω, (∫ η, F.toFun η ∂timeEnvironmentLaw ω 0 t ht) ∂D.π
  else 0

/-- On its actual time domain the scalar response is the expectation of the
genuine full-plane semigroup. -/
theorem annealedTimeResponse_eq_expectation (F : BoundedObservable) {t : ℝ}
    (ht : 0 ≤ t) :
    D.annealedTimeResponse F t = D.expectation (operatorSemigroup D.G t (F.toL2 D)) := by
  simp only [annealedTimeResponse, dif_pos ht]
  exact annealed_timeEnvironmentLaw_eq_expectation_operatorSemigroup D F ht

/-- Explicit Laplace integrability of the raw annealed response, transported
from the vector-valued damped orbit. -/
theorem integrableOn_damped_annealedTimeResponse (F : BoundedObservable)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    IntegrableOn (fun t => Real.exp (-lambda * t) • D.annealedTimeResponse F t)
      (Set.Ioi 0) := by
  have h := D.expectation.integrable_comp (D.integrableOn_dampedOrbit_toL2 F hlambda)
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change D.expectation (dampedOrbit D.G lambda (F.toL2 D) t) =
    Real.exp (-lambda * t) • D.annealedTimeResponse F t
  rw [dampedOrbit, D.expectation.map_smul_of_tower,
    D.annealedTimeResponse_eq_expectation F ht.le]

/-- **Annealed path-law Laplace formula.** This is the scalar Laplace transform
of the exact constructed outgoing time law, not of a surrogate semigroup. -/
theorem integral_damped_annealedTimeResponse (F : BoundedObservable)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    (∫ t in Set.Ioi 0, Real.exp (-lambda * t) • D.annealedTimeResponse F t) =
      D.expectation (D.resolventEquiv hlambda (F.toL2 D)) := by
  calc
    _ = ∫ t in Set.Ioi 0, Real.exp (-lambda * t) •
        D.expectation (operatorSemigroup D.G t (F.toL2 D)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [D.annealedTimeResponse_eq_expectation F ht.le]
    _ = _ := D.integral_expectation_damped_semigroup_toL2 F hlambda

end SquareIce.InfiniteVolume.StationaryModel
