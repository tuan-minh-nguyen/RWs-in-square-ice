import SquareIce.Probability.CompletedArrivalOptionalStopping
import SquareIce.Probability.GlobalUnfinishedJumpDeconditioning
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Exact conditional second moment of a completed-jump innovation

For a completed clock/skeleton prefix, the new innovation is the sum of the
actual history-dependent corrected choice jump and a centred holding-time
multiple of the drift at that prefix. Its conditional second moment is the
outgoing-choice second moment plus one quarter of the squared drift norm.
The quarter is the variance of a rate-two exponential random variable. The
mixed term vanishes by conditional centring; no independence of the skeleton
from its past is assumed.

This is a one-jump predictable-bracket increment, not a fixed-real-time second
moment, a scaling limit, or a QIP statement.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk

/-- The real-valued rate-two centred holding variable is square integrable,
with second moment `1/4`. -/
lemma integrable_normSq_rateTwoCenteredValue :
    Integrable (fun r => Complex.normSq (rateTwoCenteredValue r)) (expMeasure (2 : ℝ)) := by
  have h₀ : Integrable (fun _r : ℝ => (1 / 4 : ℝ)) (expMeasure (2 : ℝ)) := integrable_const _
  have h₁ : Integrable (fun r : ℝ => r) (expMeasure (2 : ℝ)) :=
    SquareIce.Probability.integrable_id_expMeasure_two
  have h₂ : Integrable (fun r : ℝ => r ^ 2) (expMeasure (2 : ℝ)) :=
    SquareIce.Probability.integrable_pow_expMeasure_of_pos (by norm_num) 2
  have h := (h₀.sub h₁).add h₂
  apply h.congr
  filter_upwards with r
  simp only [Pi.add_apply, Pi.sub_apply, rateTwoCenteredValue, Complex.normSq_ofReal]
  ring

/-- Exact exponential variance used by the completed-jump bracket. -/
lemma integral_normSq_rateTwoCenteredValue :
    (∫ r, Complex.normSq (rateTwoCenteredValue r) ∂expMeasure (2 : ℝ)) = 1 / 4 := by
  have h₀ : Integrable (fun _r : ℝ => (1 / 4 : ℝ)) (expMeasure (2 : ℝ)) := integrable_const _
  have h₁ : Integrable (fun r : ℝ => r) (expMeasure (2 : ℝ)) :=
    SquareIce.Probability.integrable_id_expMeasure_two
  have h₂ : Integrable (fun r : ℝ => r ^ 2) (expMeasure (2 : ℝ)) :=
    SquareIce.Probability.integrable_pow_expMeasure_of_pos (by norm_num) 2
  calc
    (∫ r, Complex.normSq (rateTwoCenteredValue r) ∂expMeasure (2 : ℝ)) =
        ∫ r, ((1 / 4 : ℝ) - r + r ^ 2) ∂expMeasure (2 : ℝ) := by
      apply integral_congr_ae
      filter_upwards with r
      simp only [rateTwoCenteredValue, Complex.normSq_ofReal]
      ring
    _ = (∫ r, ((1 / 4 : ℝ) - r) ∂expMeasure (2 : ℝ)) +
          ∫ r : ℝ, r ^ 2 ∂expMeasure (2 : ℝ) :=
      integral_add (h₀.sub h₁) h₂
    _ = (∫ _r : ℝ, (1 / 4 : ℝ) ∂expMeasure (2 : ℝ)) -
          (∫ r : ℝ, r ∂expMeasure (2 : ℝ)) +
          ∫ r : ℝ, r ^ 2 ∂expMeasure (2 : ℝ) := by
      rw [integral_sub h₀ h₁]
    _ = 1 / 4 := by
      rw [integral_const, probReal_univ, one_smul,
        SquareIce.Probability.integral_id_expMeasure_two,
        SquareIce.Probability.integral_pow_expMeasure_of_pos (by norm_num) 2]
      norm_num [Nat.factorial]

lemma memLp_rateTwoCenteredValue :
    MemLp rateTwoCenteredValue 2 (expMeasure (2 : ℝ)) := by
  apply (memLp_two_iff_integrable_sq_norm (f := rateTwoCenteredValue)
    (μ := expMeasure (2 : ℝ))
    (Complex.measurable_ofReal.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).2
  simpa only [Complex.normSq_eq_norm_sq] using integrable_normSq_rateTwoCenteredValue

lemma memLp_rateTwoCenteredHolding (k : ℕ) :
    MemLp (fun T : ℕ → ℝ => rateTwoCenteredHolding T k) 2 dynkinRateTwoGapLaw := by
  have h := memLp_rateTwoCenteredValue.comp_measurePreserving
    ((hasLaw_dynkinRateTwoGapLaw_apply k).measurePreserving (measurable_pi_apply k))
  change MemLp (rateTwoCenteredValue ∘ fun T : ℕ → ℝ => T k) 2 dynkinRateTwoGapLaw
  exact h

/-- Prefix-measurable exact second-moment density. The first term still uses
`nextChoiceKernel`, hence retains the original dependence on the choice past. -/
def completedJumpNextSecondMoment (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {a : ℕ}
    (p : ((j : ↥(Finset.Iic a)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) : ℝ :=
  (∫ c, Complex.normSq (nextCorrectedIncrement i F ω start p.2 c)
      ∂nextChoiceKernel ω start a p.2) +
    (1 / 4 : ℝ) * Complex.normSq
      (continuousCorrectedDrift i F ω start (prefixChoices p.2) (a + 1))

lemma completedJumpNextSecondMoment_nonneg
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {a : ℕ} (p : ((j : ↥(Finset.Iic a)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) :
    0 ≤ completedJumpNextSecondMoment i F ω start p := by
  unfold completedJumpNextSecondMoment
  exact add_nonneg (integral_nonneg (fun c => Complex.normSq_nonneg _))
    (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))

/-- The exact product-kernel second moment. The three terms after expanding
`Complex.normSq` are integrated separately; in particular, the cross term is
proved to vanish rather than being discarded by a formal variance identity. -/
theorem integral_completedJumpNextInnovation_normSq
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {a : ℕ} (p : ((j : ↥(Finset.Iic a)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) :
    (∫ y, Complex.normSq (completedJumpNextInnovation i F ω start (p, y))
      ∂completedJumpNextKernel ω start a p) =
      completedJumpNextSecondMoment i F ω start p := by
  let J : Choice → ℂ := nextCorrectedIncrement i F ω start p.2
  let d : ℂ := continuousCorrectedDrift i F ω start (prefixChoices p.2) (a + 1)
  let μ : Measure ℝ := expMeasure (2 : ℝ)
  let ν : Measure Choice := nextChoiceKernel ω start a p.2
  have hJ_complex : Integrable (fun z : ℝ × Choice => J z.2) (μ.prod ν) :=
    (Integrable.of_finite : Integrable J ν).comp_snd μ
  have hJ : Integrable (fun z : ℝ × Choice => Complex.normSq (J z.2)) (μ.prod ν) :=
    (Integrable.of_finite : Integrable (fun c => Complex.normSq (J c)) ν).comp_snd μ
  have hH : Integrable (fun z : ℝ × Choice => Complex.normSq (rateTwoCenteredValue z.1))
      (μ.prod ν) := integrable_normSq_rateTwoCenteredValue.comp_fst ν
  have hHd : Integrable (fun z : ℝ × Choice =>
      Complex.normSq (rateTwoCenteredValue z.1 * d)) (μ.prod ν) := by
    have heq : (fun z : ℝ × Choice => Complex.normSq (rateTwoCenteredValue z.1 * d)) =
        fun z => Complex.normSq (rateTwoCenteredValue z.1) * Complex.normSq d := by
      funext z
      exact Complex.normSq_mul _ _
    rw [heq]
    exact hH.mul_const _
  have hQ : Integrable (fun z : ℝ × Choice =>
      rateTwoCenteredValue z.1 * (J z.2 * conj d)) (μ.prod ν) := by
    have hl : Integrable rateTwoCenteredValue μ := integrable_rateTwoCenteredValue
    have hr : Integrable (fun c => J c * conj d) ν :=
      (Integrable.of_finite : Integrable J ν).mul_const _
    exact hl.mul_prod hr
  have hQ_integral : (∫ z : ℝ × Choice,
      rateTwoCenteredValue z.1 * (J z.2 * conj d) ∂μ.prod ν) = 0 := by
    calc
      _ = (∫ r, rateTwoCenteredValue r ∂μ) * ∫ c, (J c * conj d) ∂ν :=
        integral_prod_mul rateTwoCenteredValue (fun c => J c * conj d)
      _ = 0 := by rw [show (∫ r, rateTwoCenteredValue r ∂μ) = 0 from
        integral_rateTwoCenteredValue, zero_mul]
  have hcross_pointwise (z : ℝ × Choice) :
      2 * (J z.2 * conj (rateTwoCenteredValue z.1 * d)).re =
        2 * (rateTwoCenteredValue z.1 * (J z.2 * conj d)).re := by
    apply congrArg (fun w : ℂ => 2 * w.re)
    simp only [map_mul, rateTwoCenteredValue, Complex.conj_ofReal]
    ring
  have hcross_int : Integrable (fun z : ℝ × Choice =>
      2 * (J z.2 * conj (rateTwoCenteredValue z.1 * d)).re) (μ.prod ν) := by
    apply (hQ.re.const_mul 2).congr
    exact ae_of_all _ (fun z => (hcross_pointwise z).symm)
  have hcross : (∫ z : ℝ × Choice,
      2 * (J z.2 * conj (rateTwoCenteredValue z.1 * d)).re ∂μ.prod ν) = 0 := by
    calc
      (∫ z : ℝ × Choice, 2 * (J z.2 * conj (rateTwoCenteredValue z.1 * d)).re
          ∂μ.prod ν) = 2 * ∫ z : ℝ × Choice,
          (rateTwoCenteredValue z.1 * (J z.2 * conj d)).re ∂μ.prod ν := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ hcross_pointwise)
      _ = 2 * (∫ z : ℝ × Choice,
          rateTwoCenteredValue z.1 * (J z.2 * conj d) ∂μ.prod ν).re := by
        have hre := integral_re (𝕜 := ℂ) hQ
        simpa only [RCLike.re_to_complex] using congrArg (fun x : ℝ => 2 * x) hre
      _ = 0 := by rw [hQ_integral]; simp
  simp only [completedJumpNextInnovation, completedJumpNextKernel,
    Kernel.prod_apply, Kernel.const_apply, Kernel.prodMkLeft_apply]
  change (∫ z : ℝ × Choice, Complex.normSq (J z.2 + rateTwoCenteredValue z.1 * d)
      ∂μ.prod ν) = (∫ c, Complex.normSq (J c) ∂ν) + (1 / 4 : ℝ) * Complex.normSq d
  simp_rw [Complex.normSq_add]
  have hsplit : (∫ z : ℝ × Choice,
      Complex.normSq (J z.2) + Complex.normSq (rateTwoCenteredValue z.1 * d) +
        2 * (J z.2 * conj (rateTwoCenteredValue z.1 * d)).re ∂μ.prod ν) =
      (∫ z : ℝ × Choice, Complex.normSq (J z.2) +
        Complex.normSq (rateTwoCenteredValue z.1 * d) ∂μ.prod ν) +
      ∫ z : ℝ × Choice,
        2 * (J z.2 * conj (rateTwoCenteredValue z.1 * d)).re ∂μ.prod ν :=
    integral_add (hJ.add hHd) hcross_int
  rw [hsplit]
  have hsum : (∫ z : ℝ × Choice, Complex.normSq (J z.2) +
      Complex.normSq (rateTwoCenteredValue z.1 * d) ∂μ.prod ν) =
      (∫ z : ℝ × Choice, Complex.normSq (J z.2) ∂μ.prod ν) +
        ∫ z : ℝ × Choice, Complex.normSq (rateTwoCenteredValue z.1 * d) ∂μ.prod ν :=
    integral_add hJ hHd
  rw [hsum]
  have hHd_integral : (∫ z : ℝ × Choice,
      Complex.normSq (rateTwoCenteredValue z.1 * d) ∂μ.prod ν) =
      (1 / 4 : ℝ) * Complex.normSq d := by
    have heq : (fun z : ℝ × Choice => Complex.normSq (rateTwoCenteredValue z.1 * d)) =
        fun z => Complex.normSq (rateTwoCenteredValue z.1) * Complex.normSq d := by
      funext z
      exact Complex.normSq_mul _ _
    rw [heq]
    calc
      _ = (∫ r, Complex.normSq (rateTwoCenteredValue r) ∂μ) *
          ∫ _c : Choice, Complex.normSq d ∂ν :=
        integral_prod_mul (fun r => Complex.normSq (rateTwoCenteredValue r))
          (fun _c => Complex.normSq d)
      _ = (1 / 4 : ℝ) * Complex.normSq d := by
        rw [show (∫ r, Complex.normSq (rateTwoCenteredValue r) ∂μ) = 1 / 4 from
          integral_normSq_rateTwoCenteredValue, integral_const, probReal_univ, one_smul]
  rw [hHd_integral, hcross, add_zero]
  have hJ_integral : (∫ z : ℝ × Choice, Complex.normSq (J z.2) ∂μ.prod ν) =
      ∫ c, Complex.normSq (J c) ∂ν := by
    calc
      _ = μ.real Set.univ • ∫ c, Complex.normSq (J c) ∂ν :=
        integral_fun_snd (fun c => Complex.normSq (J c))
      _ = _ := by rw [probReal_univ, one_smul]
  rw [hJ_integral]

/-- Every raw completed-jump innovation is genuinely in quenched `L²`.
The bounded corrected jump and drift are controlled separately from the
square-integrable holding coordinate. -/
lemma memLp_rawContinuousDynkinInnovation (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (k : ℕ) :
    MemLp (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      rawContinuousDynkinInnovation z.1 i F ω start z.2 k) 2
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  have hHold : StronglyMeasurable (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      rateTwoCenteredHolding z.1 k) :=
    (Complex.measurable_ofReal.comp (measurable_const.sub
      ((measurable_pi_apply k).comp measurable_fst))).stronglyMeasurable
  have hDrift : StronglyMeasurable (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      continuousCorrectedDrift i F ω start z.2 k) :=
    (stronglyMeasurable_continuousCorrectedDrift i F ω start k).comp_measurable measurable_snd
  have hHd_meas : StronglyMeasurable (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      rateTwoCenteredHolding z.1 k * continuousCorrectedDrift i F ω start z.2 k) :=
    hHold.mul hDrift
  have hraw_meas : StronglyMeasurable (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      rawContinuousDynkinInnovation z.1 i F ω start z.2 k) :=
    (stronglyMeasurable_rawContinuousDynkinInnovation_product i F ω start k).mono
      (completedJumpFiltration.le (k + 1))
  have hJ_meas : StronglyMeasurable (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      correctedSkeletonInnovation i F ω start z.2 k) := by
    have heq : ((fun z : (ℕ → ℝ) × (ℕ → Choice) =>
        rawContinuousDynkinInnovation z.1 i F ω start z.2 k) -
        fun z => rateTwoCenteredHolding z.1 k *
          continuousCorrectedDrift i F ω start z.2 k) =
        (fun z => correctedSkeletonInnovation i F ω start z.2 k) := by
      funext z
      simp only [Pi.sub_apply, rawContinuousDynkinInnovation]
      abel
    rw [← heq]
    exact hraw_meas.sub hHd_meas
  have hJ : MemLp (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      correctedSkeletonInnovation i F ω start z.2 k) 2
      (dynkinQuenchedClockSkeletonLaw ω start) :=
    MemLp.of_bound hJ_meas.aestronglyMeasurable
      (1 + 2 * F.bound + (1 + 8 * F.bound) / 2)
      (ae_of_all _ (fun z =>
        DeterministicTime.norm_correctedSkeletonInnovation_le_uniform
          i F ω start z.2 k))
  have hH : MemLp (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      rateTwoCenteredHolding z.1 k) 2 (dynkinQuenchedClockSkeletonLaw ω start) := by
    change MemLp (fun z : (ℕ → ℝ) × (ℕ → Choice) => rateTwoCenteredHolding z.1 k) 2
      (dynkinRateTwoGapLaw.prod (skeletonLaw ω start))
    exact (memLp_rateTwoCenteredHolding k).comp_fst (skeletonLaw ω start)
  have hHd : MemLp (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      rateTwoCenteredHolding z.1 k * continuousCorrectedDrift i F ω start z.2 k) 2
      (dynkinQuenchedClockSkeletonLaw ω start) := by
    apply hH.of_le_mul (c := 1 + 8 * F.bound) hHd_meas.aestronglyMeasurable
    filter_upwards with z
    calc
      ‖rateTwoCenteredHolding z.1 k * continuousCorrectedDrift i F ω start z.2 k‖ =
          ‖rateTwoCenteredHolding z.1 k‖ * ‖continuousCorrectedDrift i F ω start z.2 k‖ :=
        norm_mul _ _
      _ ≤ ‖rateTwoCenteredHolding z.1 k‖ * (1 + 8 * F.bound) :=
        mul_le_mul_of_nonneg_left (norm_continuousCorrectedDrift_le i F ω start z.2 k)
          (norm_nonneg _)
      _ = (1 + 8 * F.bound) * ‖rateTwoCenteredHolding z.1 k‖ := mul_comm _ _
  change MemLp ((fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      correctedSkeletonInnovation i F ω start z.2 k) +
    (fun z => rateTwoCenteredHolding z.1 k *
      continuousCorrectedDrift i F ω start z.2 k)) 2
    (dynkinQuenchedClockSkeletonLaw ω start)
  exact hJ.add hHd

lemma integrable_normSq_rawContinuousDynkinInnovation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (k : ℕ) :
    Integrable (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      Complex.normSq (rawContinuousDynkinInnovation z.1 i F ω start z.2 k))
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  have hmeas : StronglyMeasurable (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      rawContinuousDynkinInnovation z.1 i F ω start z.2 k) :=
    (stronglyMeasurable_rawContinuousDynkinInnovation_product i F ω start k).mono
      (completedJumpFiltration.le (k + 1))
  have h := (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).1
    (memLp_rawContinuousDynkinInnovation i F ω start k)
  simpa only [Complex.normSq_eq_norm_sq] using h

/-- **Exact completed-prefix conditional second moment.**  The right-hand side
is not an assumed bracket: it is the literal integral against the proved
history-dependent next-choice kernel, together with the clock variance. -/
theorem condExp_normSq_rawContinuousDynkinInnovation_succ
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (a : ℕ) :
    (dynkinQuenchedClockSkeletonLaw ω start)[
      fun z => Complex.normSq (rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1)) |
        (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE a (X := fun _ : ℕ => Choice))] =ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start]
      fun z => completedJumpNextSecondMoment i F ω start (completedJumpPrefix a z) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let X := completedJumpPrefix a
  let Y := completedJumpNext a
  let H := fun q => Complex.normSq (completedJumpNextInnovation i F ω start (a := a) q)
  have hXY (z : (ℕ → ℝ) × (ℕ → Choice)) : H (X z, Y z) =
      Complex.normSq (rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1)) := by
    unfold H
    rw [completedJumpNextInnovation_apply]
  have hfun : (fun z => Complex.normSq
      (rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1))) =
      (fun z => H (X z, Y z)) := funext (fun z => (hXY z).symm)
  have hfi : Integrable (fun z => H (X z, Y z)) P := by
    rw [← hfun]
    exact integrable_normSq_rawContinuousDynkinInnovation i F ω start (a + 1)
  have hX : Measurable X := by
    unfold X completedJumpPrefix
    fun_prop
  have hY : Measurable Y := by
    unfold Y completedJumpNext
    fun_prop
  have hH : StronglyMeasurable H :=
    Complex.continuous_normSq.comp_stronglyMeasurable
      (stronglyMeasurable_completedJumpNextInnovation i F ω start)
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := P) (X := X) (Y := Y) (f := H) hX hY.aemeasurable hH hfi
  have hdist : condDistrib Y X P =ᵐ[P.map X] completedJumpNextKernel ω start a :=
    condDistrib_completedJumpNext ω start a
  have hdist' : ∀ᵐ z ∂P, condDistrib Y X P (X z) =
      completedJumpNextKernel ω start a (X z) := ae_of_ae_map hX.aemeasurable hdist
  rw [hfun, completedJumpPast_eq_comap_prefix]
  change P[fun z => H (X z, Y z) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
    fun z => completedJumpNextSecondMoment i F ω start (X z)
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk]
  exact integral_completedJumpNextInnovation_normSq i F ω start (X z)

/-- Norm-squared form of the completed-prefix conditional second moment. -/
theorem condExp_sq_norm_rawContinuousDynkinInnovation_succ
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (a : ℕ) :
    (dynkinQuenchedClockSkeletonLaw ω start)[
      fun z => ‖rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1)‖ ^ 2 |
        (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE a (X := fun _ : ℕ => Choice))] =ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start]
      fun z => completedJumpNextSecondMoment i F ω start (completedJumpPrefix a z) := by
  simpa only [Complex.normSq_eq_norm_sq] using
    condExp_normSq_rawContinuousDynkinInnovation_succ i F ω start a

/-- The finite completed-jump process is square integrable; no accumulated uniform
bound is used. -/
lemma memLp_completedJumpRawProcess (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    MemLp (completedJumpRawProcess i F ω start n) 2
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  unfold completedJumpRawProcess
  apply memLp_finsetSum (Finset.range n) (p := 2)
  intro k _hk
  exact memLp_rawContinuousDynkinInnovation i F ω start k

/-- **One exact predictable second-moment increment of the actual completed-jump
process.**  The accumulated past is retained; its mixed term with the new
innovation vanishes by conditional pull-out and the proved zero conditional
mean of that innovation. -/
theorem condExp_normSq_completedJumpRawProcess_succ
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (a : ℕ) :
    (dynkinQuenchedClockSkeletonLaw ω start)[
      fun z => Complex.normSq (completedJumpRawProcess i F ω start (a + 2) z) |
        (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE a (X := fun _ : ℕ => Choice))] =ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start]
      fun z => Complex.normSq (completedJumpRawProcess i F ω start (a + 1) z) +
        completedJumpNextSecondMoment i F ω start (completedJumpPrefix a z) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let m : MeasurableSpace ((ℕ → ℝ) × (ℕ → Choice)) :=
    (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
      (Filtration.piLE a (X := fun _ : ℕ => Choice))
  let M := completedJumpRawProcess i F ω start (a + 1)
  let I := fun z : (ℕ → ℝ) × (ℕ → Choice) =>
    rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1)
  have hdecomp (z : (ℕ → ℝ) × (ℕ → Choice)) :
      completedJumpRawProcess i F ω start (a + 2) z = M z + I z := by
    simp only [M, I, completedJumpRawProcess, Finset.sum_range_succ]
  have hcross_real (x y : ℂ) : (x * conj y).re = (conj x * y).re := by
    have hconj : conj (x * conj y) = conj x * y := by simp [mul_comm]
    calc
      (x * conj y).re = (conj (x * conj y)).re := by simp
      _ = (conj x * y).re := by rw [hconj]
  have hpoint (z : (ℕ → ℝ) × (ℕ → Choice)) :
      Complex.normSq (completedJumpRawProcess i F ω start (a + 2) z) =
      Complex.normSq (M z) + Complex.normSq (I z) + 2 * (conj (M z) * I z).re := by
    rw [hdecomp, Complex.normSq_add, hcross_real]
  have hM_m : StronglyMeasurable[m] M := by
    exact adapted_completedJumpRawProcess i F ω start (a + 1)
  have hM_full : StronglyMeasurable[(Prod.instMeasurableSpace : MeasurableSpace
      ((ℕ → ℝ) × (ℕ → Choice)))] M :=
    StronglyMeasurable.mono (m := (Prod.instMeasurableSpace : MeasurableSpace
      ((ℕ → ℝ) × (ℕ → Choice)))) (m' := m) hM_m (completedJumpFiltration.le (a + 1))
  have hM : MemLp M 2 P := memLp_completedJumpRawProcess i F ω start (a + 1)
  have hI : MemLp I 2 P := memLp_rawContinuousDynkinInnovation i F ω start (a + 1)
  have hM2 : Integrable (fun z => Complex.normSq (M z)) P := by
    have h := (memLp_two_iff_integrable_sq_norm (μ := P) hM_full.aestronglyMeasurable).1 hM
    simpa only [Complex.normSq_eq_norm_sq] using h
  have hI2 : Integrable (fun z => Complex.normSq (I z)) P :=
    integrable_normSq_rawContinuousDynkinInnovation i F ω start (a + 1)
  have hMstar : MemLp (fun z => conj (M z)) 2 P := by
    change MemLp (star M) 2 P
    exact hM.star
  have hQ : Integrable (fun z => conj (M z) * I z) P := by
    have hmul := hMstar.integrable_mul hI
    change Integrable ((fun z => conj (M z)) * I) P at hmul
    exact hmul
  have hconjM_m : StronglyMeasurable[m] (fun z => conj (M z)) :=
    Complex.continuous_conj.comp_stronglyMeasurable hM_m
  have hIint : Integrable I P := integrable_rawContinuousDynkinInnovation i F ω start (a + 1)
  have hIzero : P[I | m] =ᵐ[P] 0 := by
    exact condExp_rawContinuousDynkinInnovation_succ i F ω start a
  have hpull := condExp_bilin_of_stronglyMeasurable_left
    (ContinuousLinearMap.mul ℝ ℂ) hconjM_m hQ hIint
  have hQzero : P[fun z => conj (M z) * I z | m] =ᵐ[P] 0 := by
    filter_upwards [hpull, hIzero] with z hz hIz
    change P[fun z => conj (M z) * I z | m] z = 0
    calc
      _ = conj (M z) * P[I | m] z := hz
      _ = 0 := by rw [hIz]; simp
  have hre := Complex.reCLM.comp_condExp_comm (μ := P) (m := m) hQ
  have hReZero : P[fun z => (conj (M z) * I z).re | m] =ᵐ[P] 0 := by
    filter_upwards [hre, hQzero] with z hz hQz
    change P[fun z => (conj (M z) * I z).re | m] z = 0
    calc
      _ = (P[fun z => conj (M z) * I z | m] z).re := hz.symm
      _ = 0 := by rw [hQz]; simp
  have hcrossInt : Integrable (fun z => 2 * (conj (M z) * I z).re) P :=
    hQ.re.const_mul 2
  have hcrossZero : P[fun z => 2 * (conj (M z) * I z).re | m] =ᵐ[P] 0 := by
    have hsmul : P[(2 : ℝ) • (fun z => (conj (M z) * I z).re) | m] =ᵐ[P]
        (2 : ℝ) • P[fun z => (conj (M z) * I z).re | m] :=
      condExp_smul (2 : ℝ) (fun z => (conj (M z) * I z).re) m
    filter_upwards [hsmul, hReZero] with z hz hRz
    change P[(2 : ℝ) • (fun z => (conj (M z) * I z).re) | m] z = 0
    rw [hz]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hRz ⊢
    rw [hRz, mul_zero]
  have hMself : P[fun z => Complex.normSq (M z) | m] = (fun z => Complex.normSq (M z)) :=
    condExp_of_stronglyMeasurable (completedJumpFiltration.le (a + 1))
      (Complex.continuous_normSq.comp_stronglyMeasurable hM_m) hM2
  have hISecond : P[fun z => Complex.normSq (I z) | m] =ᵐ[P]
      fun z => completedJumpNextSecondMoment i F ω start (completedJumpPrefix a z) :=
    condExp_normSq_rawContinuousDynkinInnovation_succ i F ω start a
  have haddOuter := condExp_add (μ := P) (hM2.add hI2) hcrossInt m
  have haddInner := condExp_add (μ := P) hM2 hI2 m
  change P[fun z => Complex.normSq (completedJumpRawProcess i F ω start (a + 2) z) | m] =ᵐ[P]
    fun z => Complex.normSq (M z) +
      completedJumpNextSecondMoment i F ω start (completedJumpPrefix a z)
  rw [show (fun z => Complex.normSq (completedJumpRawProcess i F ω start (a + 2) z)) =
    (fun z => Complex.normSq (M z) + Complex.normSq (I z) +
      2 * (conj (M z) * I z).re) from funext hpoint]
  filter_upwards [haddOuter, haddInner, hISecond, hcrossZero] with z hout hin hI2z hcz
  simp only [Pi.add_apply] at hout hin
  change P[((fun z => Complex.normSq (M z)) + (fun z => Complex.normSq (I z))) +
    (fun z => 2 * (conj (M z) * I z).re) | m] z = _
  rw [hout, hin, hI2z, hcz, hMself]
  simp

/-- Norm-squared form of the exact process increment. -/
theorem condExp_sq_norm_completedJumpRawProcess_succ
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (a : ℕ) :
    (dynkinQuenchedClockSkeletonLaw ω start)[
      fun z => ‖completedJumpRawProcess i F ω start (a + 2) z‖ ^ 2 |
        (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE a (X := fun _ : ℕ => Choice))] =ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start]
      fun z => ‖completedJumpRawProcess i F ω start (a + 1) z‖ ^ 2 +
        completedJumpNextSecondMoment i F ω start (completedJumpPrefix a z) := by
  simpa only [Complex.normSq_eq_norm_sq] using
    condExp_normSq_completedJumpRawProcess_succ i F ω start a

end

end SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
