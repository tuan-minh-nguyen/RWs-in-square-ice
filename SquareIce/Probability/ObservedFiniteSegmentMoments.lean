/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedFiniteSegmentLaw
import SquareIce.Probability.CompletedJumpSecondMoment
import Mathlib.Probability.Moments.Variance

set_option maxHeartbeats 400000

/-!
# Conditional moments of residual-gap weighted observed observables

For a proper completed clock/choice past, weigh each bounded observable of the
finite observed walk by its corresponding residual gap. Subtracting one half
of the observable gives an exactly centred statistic. Its second moment is one
quarter of the sum of the spatial second moments. The spatial law remains the
original prefix-conditioned `Kernel.partialTraj`; no independence between
successive square-ice choices is used.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.Moments

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.RealTimeFullSkeleton
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.PoissonRestart

local instance rateTwoExpProbability : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

/-- The real centred residual of the canonical rate-two clock. -/
def rateTwoCenteredResidual (r : ℝ) : ℝ := r - 1 / 2

lemma measurable_rateTwoCenteredResidual : Measurable rateTwoCenteredResidual := by
  exact measurable_id.sub measurable_const

lemma integrable_rateTwoCenteredResidual :
    Integrable rateTwoCenteredResidual (expMeasure (2 : ℝ)) := by
  exact SquareIce.Probability.integrable_id_expMeasure_two.sub (integrable_const _)

lemma integral_rateTwoCenteredResidual :
    (∫ r, rateTwoCenteredResidual r ∂expMeasure (2 : ℝ)) = 0 := by
  have hid : Integrable (fun r : ℝ => r) (expMeasure (2 : ℝ)) :=
    SquareIce.Probability.integrable_id_expMeasure_two
  rw [show (∫ r, rateTwoCenteredResidual r ∂expMeasure (2 : ℝ)) =
      (∫ r : ℝ, r ∂expMeasure (2 : ℝ)) - ∫ _r : ℝ, (1 / 2 : ℝ) ∂expMeasure (2 : ℝ) by
    exact integral_sub hid (integrable_const _),
    SquareIce.Probability.integral_id_expMeasure_two, integral_const, probReal_univ,
    one_smul]
  norm_num

lemma integrable_rateTwoCenteredResidual_sq :
    Integrable (fun r => (rateTwoCenteredResidual r) ^ 2) (expMeasure (2 : ℝ)) := by
  apply integrable_normSq_rateTwoCenteredValue.congr
  filter_upwards with r
  simp only [rateTwoCenteredResidual, rateTwoCenteredValue, Complex.normSq_ofReal]
  ring

lemma memLp_rateTwoCenteredResidual :
    MemLp rateTwoCenteredResidual 2 (expMeasure (2 : ℝ)) := by
  exact (memLp_two_iff_integrable_sq
    measurable_rateTwoCenteredResidual.aestronglyMeasurable).2
      integrable_rateTwoCenteredResidual_sq

lemma integral_rateTwoCenteredResidual_sq :
    (∫ r, (rateTwoCenteredResidual r) ^ 2 ∂expMeasure (2 : ℝ)) = 1 / 4 := by
  calc
    _ = ∫ r, Complex.normSq (rateTwoCenteredValue r) ∂expMeasure (2 : ℝ) := by
      apply integral_congr_ae
      filter_upwards with r
      simp only [rateTwoCenteredResidual, rateTwoCenteredValue, Complex.normSq_ofReal]
      ring
    _ = 1 / 4 := integral_normSq_rateTwoCenteredValue

lemma variance_rateTwoCenteredResidual :
    variance rateTwoCenteredResidual (expMeasure (2 : ℝ)) = 1 / 4 := by
  rw [variance_of_integral_eq_zero
    measurable_rateTwoCenteredResidual.aemeasurable integral_rateTwoCenteredResidual]
  exact integral_rateTwoCenteredResidual_sq

/-- A finite sum of centred clock coordinates with deterministic real weights. -/
def compensatedGapSum {ι : Type*} [Fintype ι] (b : ι → ℝ) (g : ι → ℝ) : ℝ :=
  ∑ i, rateTwoCenteredResidual (g i) * b i

lemma memLp_compensatedGapSum {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    MemLp (compensatedGapSum b) 2
      (Measure.pi fun _ : ι => expMeasure (2 : ℝ)) := by
  apply memLp_finsetSum Finset.univ
  intro i _hi
  have h := (memLp_rateTwoCenteredResidual.mul_const (b i)).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι => expMeasure (2 : ℝ)) i)
  exact h

lemma integral_compensatedGapSum {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    (∫ g, compensatedGapSum b g ∂(Measure.pi fun _ : ι => expMeasure (2 : ℝ))) = 0 := by
  unfold compensatedGapSum
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _hi
    rw [show (∫ g : ι → ℝ, rateTwoCenteredResidual (g i) * b i
        ∂(Measure.pi fun _ : ι => expMeasure (2 : ℝ))) =
        ∫ r, rateTwoCenteredResidual r * b i ∂expMeasure (2 : ℝ) from
      integral_comp_eval (μ := fun _ : ι => expMeasure (2 : ℝ)) (i := i)
        (f := fun r => rateTwoCenteredResidual r * b i)
        ((measurable_rateTwoCenteredResidual.mul_const (b i)).aestronglyMeasurable),
      integral_mul_const,
      integral_rateTwoCenteredResidual, zero_mul]
  · intro i _hi
    have h := (memLp_rateTwoCenteredResidual.mul_const (b i)).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι => expMeasure (2 : ℝ)) i)
    exact h.integrable (by norm_num)

/-- Exact finite-product second moment, including vanishing of every mixed
coordinate term through `variance_sum_pi`. -/
theorem integral_compensatedGapSum_sq {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    (∫ g, (compensatedGapSum b g) ^ 2 ∂(Measure.pi fun _ : ι => expMeasure (2 : ℝ))) =
      (1 / 4 : ℝ) * ∑ i, (b i) ^ 2 := by
  rw [← variance_of_integral_eq_zero (memLp_compensatedGapSum b).1.aemeasurable
    (integral_compensatedGapSum b)]
  calc
    variance (compensatedGapSum b) (Measure.pi fun _ : ι => expMeasure (2 : ℝ)) =
        ∑ i, variance (fun r => rateTwoCenteredResidual r * b i) (expMeasure (2 : ℝ)) := by
      rw [show compensatedGapSum b =
          (∑ i, fun g => rateTwoCenteredResidual (g i) * b i) by
        funext g
        simp only [compensatedGapSum, Finset.sum_apply]]
      have hv : Var[∑ i, fun g : ι → ℝ => rateTwoCenteredResidual (g i) * b i;
          Measure.pi fun _ : ι => expMeasure (2 : ℝ)] =
          ∑ i, Var[fun r => rateTwoCenteredResidual r * b i; expMeasure (2 : ℝ)] :=
        variance_sum_pi (Ω := fun _ : ι => ℝ) (μ := fun _ : ι => expMeasure (2 : ℝ))
          (X := fun _ r => rateTwoCenteredResidual r * b _)
          (fun i => memLp_rateTwoCenteredResidual.mul_const (b i))
      exact hv
    _ = (1 / 4 : ℝ) * ∑ i, (b i) ^ 2 := by
      simp_rw [variance_mul_const, variance_rateTwoCenteredResidual]
      rw [Finset.mul_sum]


/-- Residual-gap weights applied to arbitrary real observables of the observed
walk. The `i`-th observable may use the entire observed prefix. -/
def observedGapWeightedSum {n : ℕ}
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ)
    (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ :=
  ∑ i, z.1 i * F i z.2

/-- The gap-weighted observation after subtracting its exact pathwise
compensator, namely one half of each spatial observable. -/
def observedCompensatedSum {n : ℕ}
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ)
    (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ :=
  ∑ i, rateTwoCenteredResidual (z.1 i) * F i z.2

/-- The spatial compensator of `observedGapWeightedSum`. -/
def observedSpatialCompensator {n : ℕ}
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ)
    (w : ObservedWalkSegment n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, F i w

lemma observedGapWeightedSum_eq_compensated_add {n : ℕ}
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ)
    (z : ResidualGapSegment n × ObservedWalkSegment n) :
    observedGapWeightedSum F z = observedCompensatedSum F z +
      observedSpatialCompensator F z.2 := by
  unfold observedGapWeightedSum observedCompensatedSum observedSpatialCompensator
    rateTwoCenteredResidual
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

lemma measurable_observedGapWeightedSum {n : ℕ}
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) :
    Measurable (observedGapWeightedSum F) := by
  apply Finset.measurable_sum
  intro i _hi
  exact ((measurable_pi_apply i).comp measurable_fst).mul
    ((measurable_of_countable (F i)).comp measurable_snd)

lemma measurable_observedCompensatedSum {n : ℕ}
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) :
    Measurable (observedCompensatedSum F) := by
  apply Finset.measurable_sum
  intro i _hi
  exact (measurable_rateTwoCenteredResidual.comp
    ((measurable_pi_apply i).comp measurable_fst)).mul
      ((measurable_of_countable (F i)).comp measurable_snd)

lemma measurable_observedSpatialCompensator {n : ℕ}
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) :
    Measurable (observedSpatialCompensator F) :=
  measurable_of_countable _

lemma norm_observedSpatialCompensator_le {n : ℕ}
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) (w : ObservedWalkSegment n) :
    ‖observedSpatialCompensator F w‖ ≤ (1 / 2 : ℝ) * ∑ i, B i := by
  calc
    ‖observedSpatialCompensator F w‖ = (1 / 2 : ℝ) * ‖∑ i, F i w‖ := by
      rw [observedSpatialCompensator, norm_mul]
      norm_num
    _ ≤ (1 / 2 : ℝ) * ∑ i, ‖F i w‖ := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ (1 / 2 : ℝ) * ∑ i, B i := by
      gcongr with i
      exact hB i w

/-- Square integrability on an arbitrary spatial probability law. Only bounds
on the spatial coefficients are required; their joint law is unrestricted. -/
lemma memLp_observedCompensatedSum_prod {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    MemLp (observedCompensatedSum F) 2
      ((Measure.pi fun _ : ↥(Finset.Iic n) => expMeasure (2 : ℝ)).prod ν) := by
  apply memLp_finsetSum Finset.univ
  intro i _hi
  have hc : MemLp (fun z : ResidualGapSegment n × ObservedWalkSegment n =>
      rateTwoCenteredResidual (z.1 i)) 2
      ((Measure.pi fun _ : ↥(Finset.Iic n) => expMeasure (2 : ℝ)).prod ν) := by
    exact (memLp_rateTwoCenteredResidual.comp_measurePreserving
      (measurePreserving_eval (fun _ : ↥(Finset.Iic n) => expMeasure (2 : ℝ)) i)).comp_fst ν
  have hF : MemLp (F i) ∞ ν := MemLp.of_bound
    (measurable_of_countable (F i)).aestronglyMeasurable (B i)
    (ae_of_all _ (hB i))
  have hprod : MemLp (fun z : ResidualGapSegment n × ObservedWalkSegment n =>
      rateTwoCenteredResidual (z.1 i) * F i z.2) 2
      ((Measure.pi fun _ : ↥(Finset.Iic n) => expMeasure (2 : ℝ)).prod ν) :=
    (hF.comp_snd (Measure.pi fun _ : ↥(Finset.Iic n) => expMeasure (2 : ℝ))).mul' hc
  exact hprod

lemma integrable_observedSpatialCompensator_prod {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    Integrable (fun z : ResidualGapSegment n × ObservedWalkSegment n =>
      observedSpatialCompensator F z.2)
      ((Measure.pi fun _ : ↥(Finset.Iic n) => expMeasure (2 : ℝ)).prod ν) := by
  have hC : Integrable (observedSpatialCompensator F) ν := Integrable.of_bound
    (measurable_observedSpatialCompensator F).aestronglyMeasurable
    ((1 / 2 : ℝ) * ∑ i, B i)
    (ae_of_all _ (norm_observedSpatialCompensator_le F B hB))
  exact hC.comp_snd _

/-- The exact conditional mean on the clock product with any spatial law. -/
lemma integral_observedCompensatedSum_prod {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    (∫ z, observedCompensatedSum F z
      ∂((Measure.pi fun _ : ↥(Finset.Iic n) => expMeasure (2 : ℝ)).prod ν)) = 0 := by
  rw [integral_prod_symm _ ((memLp_observedCompensatedSum_prod F B hB).integrable (by norm_num))]
  have hi (w : ObservedWalkSegment n) :
      (∫ g, observedCompensatedSum F (g, w)
        ∂(Measure.pi fun _ : ↥(Finset.Iic n) => expMeasure (2 : ℝ))) = 0 := by
    exact integral_compensatedGapSum (fun i => F i w)
  calc
    (∫ w, ∫ g, observedCompensatedSum F (g, w)
      ∂(Measure.pi fun _ : ↥(Finset.Iic n) => expMeasure (2 : ℝ)) ∂ν) =
        ∫ _w : ObservedWalkSegment n, (0 : ℝ) ∂ν := integral_congr_ae (ae_of_all _ hi)
    _ = 0 := integral_zero _ _

/-- The exact conditional second moment on the clock product with any spatial
law. All spatial correlations are retained in the displayed density. -/
theorem integral_observedCompensatedSum_sq_prod {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    (∫ z, (observedCompensatedSum F z) ^ 2
      ∂((Measure.pi fun _ : ↥(Finset.Iic n) => expMeasure (2 : ℝ)).prod ν)) =
      (1 / 4 : ℝ) * ∫ w, ∑ i, (F i w) ^ 2 ∂ν := by
  rw [integral_prod_symm _ (memLp_observedCompensatedSum_prod F B hB).integrable_sq]
  have hi (w : ObservedWalkSegment n) :
      (∫ g, (observedCompensatedSum F (g, w)) ^ 2
        ∂(Measure.pi fun _ : ↥(Finset.Iic n) => expMeasure (2 : ℝ))) =
        (1 / 4 : ℝ) * ∑ i, (F i w) ^ 2 := by
    exact integral_compensatedGapSum_sq (fun i => F i w)
  calc
    (∫ w, ∫ g, (observedCompensatedSum F (g, w)) ^ 2
      ∂(Measure.pi fun _ : ↥(Finset.Iic n) => expMeasure (2 : ℝ)) ∂ν) =
        ∫ w, (1 / 4 : ℝ) * ∑ i, (F i w) ^ 2 ∂ν := integral_congr_ae (ae_of_all _ hi)
    _ = (1 / 4 : ℝ) * ∫ w, ∑ i, (F i w) ^ 2 ∂ν :=
      integral_const_mul (1 / 4 : ℝ) (fun w : ObservedWalkSegment n => ∑ i, (F i w) ^ 2)

/-- First moment of the uncentred observation, with its path-dependent
compensator evaluated against the same spatial law. -/
theorem integral_observedGapWeightedSum_prod {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    (∫ z, observedGapWeightedSum F z
      ∂((Measure.pi fun _ : ↥(Finset.Iic n) => expMeasure (2 : ℝ)).prod ν)) =
      (1 / 2 : ℝ) * ∫ w, ∑ i, F i w ∂ν := by
  let π := Measure.pi fun _ : ↥(Finset.Iic n) => expMeasure (2 : ℝ)
  have hcomp : Integrable (observedCompensatedSum F) (π.prod ν) :=
    (memLp_observedCompensatedSum_prod F B hB).integrable (by norm_num)
  have hC : Integrable (fun z : ResidualGapSegment n × ObservedWalkSegment n =>
      observedSpatialCompensator F z.2) (π.prod ν) :=
    integrable_observedSpatialCompensator_prod F B hB
  rw [show observedGapWeightedSum F = fun z => observedCompensatedSum F z +
      observedSpatialCompensator F z.2 by
    funext z
    exact observedGapWeightedSum_eq_compensated_add F z,
    integral_add hcomp hC, integral_observedCompensatedSum_prod F B hB, zero_add]
  calc
    (∫ z, observedSpatialCompensator F z.2 ∂π.prod ν) =
        π.real Set.univ • ∫ w, observedSpatialCompensator F w ∂ν :=
      integral_fun_snd _
    _ = (1 / 2 : ℝ) * ∫ w, ∑ i, F i w ∂ν := by
      rw [probReal_univ, one_smul]
      change (∫ w, (1 / 2 : ℝ) * ∑ i, F i w ∂ν) = _
      exact integral_const_mul (1 / 2 : ℝ) (fun w : ObservedWalkSegment n => ∑ i, F i w)

/-- The actual history-conditioned finite observed kernel is square-integrable
for every bounded family of spatial observables. -/
theorem memLp_observedCompensatedSum (ω : Environment) (start : Lattice) (a n : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    MemLp (observedCompensatedSum F) 2 (observedFiniteKernel ω start a n p) := by
  let _ : IsProbabilityMeasure ((Kernel.partialTraj (X := fun _ : ℕ => Choice)
      (nextChoiceKernel ω start) a (a + n) p.2).map (observedWalkSegmentOfPrefix start a n)) :=
    Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start a n).aemeasurable
  rw [observedFiniteKernel_apply]
  exact memLp_observedCompensatedSum_prod F B hB

/-- The compensated observed sum has zero conditional mean given the full
proper clock/choice past. -/
theorem integral_observedCompensatedSum (ω : Environment) (start : Lattice) (a n : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    (∫ z, observedCompensatedSum F z ∂observedFiniteKernel ω start a n p) = 0 := by
  let _ : IsProbabilityMeasure ((Kernel.partialTraj (X := fun _ : ℕ => Choice)
      (nextChoiceKernel ω start) a (a + n) p.2).map (observedWalkSegmentOfPrefix start a n)) :=
    Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start a n).aemeasurable
  rw [observedFiniteKernel_apply]
  exact integral_observedCompensatedSum_prod F B hB

/-- Exact second moment of the compensated observed sum on the original
prefix-conditioned `Kernel.partialTraj` spatial carrier. -/
theorem integral_observedCompensatedSum_sq (ω : Environment) (start : Lattice) (a n : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    (∫ z, (observedCompensatedSum F z) ^ 2 ∂observedFiniteKernel ω start a n p) =
      (1 / 4 : ℝ) * ∫ w, ∑ i, (F i w) ^ 2
        ∂((Kernel.partialTraj (X := fun _ : ℕ => Choice) (nextChoiceKernel ω start)
          a (a + n) p.2).map (observedWalkSegmentOfPrefix start a n)) := by
  let _ : IsProbabilityMeasure ((Kernel.partialTraj (X := fun _ : ℕ => Choice)
      (nextChoiceKernel ω start) a (a + n) p.2).map (observedWalkSegmentOfPrefix start a n)) :=
    Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start a n).aemeasurable
  rw [observedFiniteKernel_apply]
  exact integral_observedCompensatedSum_sq_prod F B hB

/-- First-moment/compensator identity on the actual observed finite kernel. -/
theorem integral_observedGapWeightedSum (ω : Environment) (start : Lattice) (a n : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    (∫ z, observedGapWeightedSum F z ∂observedFiniteKernel ω start a n p) =
      (1 / 2 : ℝ) * ∫ w, ∑ i, F i w
        ∂((Kernel.partialTraj (X := fun _ : ℕ => Choice) (nextChoiceKernel ω start)
          a (a + n) p.2).map (observedWalkSegmentOfPrefix start a n)) := by
  let _ : IsProbabilityMeasure ((Kernel.partialTraj (X := fun _ : ℕ => Choice)
      (nextChoiceKernel ω start) a (a + n) p.2).map (observedWalkSegmentOfPrefix start a n)) :=
    Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start a n).aemeasurable
  rw [observedFiniteKernel_apply]
  exact integral_observedGapWeightedSum_prod F B hB

/-- Uniform cap determined by the declared bounds on the spatial coefficients. -/
def observedSecondMomentCap {n : ℕ} (B : ↥(Finset.Iic n) → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i, (B i) ^ 2

lemma integrable_spatialSqSum {n : ℕ} {ν : Measure (ObservedWalkSegment n)}
    [IsProbabilityMeasure ν]
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    Integrable (fun w => ∑ i, (F i w) ^ 2) ν := by
  apply integrable_finsetSum Finset.univ
  intro i _hi
  apply Integrable.of_bound
    (((measurable_of_countable (F i)).pow_const 2).aestronglyMeasurable) ((B i) ^ 2)
  filter_upwards with w
  rw [Real.norm_of_nonneg (sq_nonneg (F i w))]
  have hB0 : 0 ≤ B i := (norm_nonneg (F i w)).trans (hB i w)
  simpa only [Real.norm_eq_abs, sq_abs] using
    (sq_le_sq₀ (norm_nonneg (F i w)) hB0).2 (hB i w)

lemma integral_spatialSqSum_le {n : ℕ} {ν : Measure (ObservedWalkSegment n)}
    [IsProbabilityMeasure ν]
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    (∫ w, ∑ i, (F i w) ^ 2 ∂ν) ≤ ∑ i, (B i) ^ 2 := by
  calc
    _ ≤ ∫ _w : ObservedWalkSegment n, ∑ i, (B i) ^ 2 ∂ν := by
      apply integral_mono (integrable_spatialSqSum F B hB) (integrable_const _)
      intro w
      apply Finset.sum_le_sum
      intro i _hi
      have hB0 : 0 ≤ B i := (norm_nonneg (F i w)).trans (hB i w)
      simpa only [Real.norm_eq_abs, sq_abs] using
        (sq_le_sq₀ (norm_nonneg (F i w)) hB0).2 (hB i w)
    _ = ∑ i, (B i) ^ 2 := by rw [integral_const, probReal_univ, one_smul]

/-- Uniform second-moment bound on every history-conditioned observed kernel. -/
theorem integral_observedCompensatedSum_sq_le (ω : Environment) (start : Lattice) (a n : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    (∫ z, (observedCompensatedSum F z) ^ 2 ∂observedFiniteKernel ω start a n p) ≤
      observedSecondMomentCap B := by
  let _ : IsProbabilityMeasure ((Kernel.partialTraj (X := fun _ : ℕ => Choice)
      (nextChoiceKernel ω start) a (a + n) p.2).map (observedWalkSegmentOfPrefix start a n)) :=
    Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start a n).aemeasurable
  rw [integral_observedCompensatedSum_sq ω start a n p F B hB]
  exact mul_le_mul_of_nonneg_left (integral_spatialSqSum_le F B hB) (by norm_num)

/-- Absolute-first-moment bound obtained from the exact second moment and
`|x| ≤ 1 + x²`; no mass-uniform estimate on the spatial law is used. -/
theorem integral_observedCompensatedSum_norm_le (ω : Environment) (start : Lattice) (a n : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    (∫ z, ‖observedCompensatedSum F z‖ ∂observedFiniteKernel ω start a n p) ≤
      1 + observedSecondMomentCap B := by
  let _ : IsProbabilityMeasure ((Kernel.partialTraj (X := fun _ : ℕ => Choice)
      (nextChoiceKernel ω start) a (a + n) p.2).map (observedWalkSegmentOfPrefix start a n)) :=
    Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start a n).aemeasurable
  have hM := memLp_observedCompensatedSum ω start a n p F B hB
  calc
    (∫ z, ‖observedCompensatedSum F z‖ ∂observedFiniteKernel ω start a n p) ≤
        ∫ z, 1 + (observedCompensatedSum F z) ^ 2 ∂observedFiniteKernel ω start a n p := by
      apply integral_mono (hM.integrable (by norm_num)).norm
        ((integrable_const _).add hM.integrable_sq)
      intro z
      change ‖observedCompensatedSum F z‖ ≤ 1 + (observedCompensatedSum F z) ^ 2
      rw [Real.norm_eq_abs, ← sq_abs (observedCompensatedSum F z)]
      nlinarith [sq_nonneg (|observedCompensatedSum F z| - 1), abs_nonneg (observedCompensatedSum F z)]
    _ = 1 + ∫ z, (observedCompensatedSum F z) ^ 2 ∂observedFiniteKernel ω start a n p := by
      rw [integral_add (integrable_const _) hM.integrable_sq, integral_const,
        probReal_univ, one_smul]
    _ ≤ 1 + observedSecondMomentCap B :=
      add_le_add (le_refl 1) (integral_observedCompensatedSum_sq_le ω start a n p F B hB)

/-- Joint integrability of the compensated square on an arbitrary past law
composed with the actual observed finite kernel. -/
lemma integrable_observedCompensatedSum_sq_compProd (ω : Environment) (start : Lattice) (a n : ℕ)
    (μ : Measure ((↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice)))
    [IsFiniteMeasure μ]
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    Integrable (fun q => (observedCompensatedSum F q.2) ^ 2)
      (μ ⊗ₘ observedFiniteKernel ω start a n) := by
  have hm : Measurable (fun q : ((↥(Finset.range (a + 1)) → ℝ) ×
      ((i : ↥(Finset.Iic a)) → Choice)) ×
      (ResidualGapSegment n × ObservedWalkSegment n) =>
      (observedCompensatedSum F q.2) ^ 2) :=
    ((measurable_observedCompensatedSum F).comp measurable_snd).pow_const 2
  apply (Measure.integrable_compProd_iff hm.aestronglyMeasurable).2
  constructor
  · filter_upwards with p
    exact (memLp_observedCompensatedSum ω start a n p F B hB).integrable_sq
  · apply Integrable.of_bound
      (hm.norm.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable)
      (observedSecondMomentCap B)
    filter_upwards with p
    rw [Real.norm_of_nonneg (integral_nonneg (fun z => norm_nonneg _))]
    have hi : (∫ z, ‖(observedCompensatedSum F z) ^ 2‖
        ∂observedFiniteKernel ω start a n p) =
        ∫ z, (observedCompensatedSum F z) ^ 2 ∂observedFiniteKernel ω start a n p := by
      apply integral_congr_ae
      filter_upwards with z
      exact Real.norm_of_nonneg (sq_nonneg _)
    rw [hi]
    exact integral_observedCompensatedSum_sq_le ω start a n p F B hB

/-- Joint integrability of the compensated statistic itself, with the exact
`1 + observedSecondMomentCap B` first-moment bound. -/
lemma integrable_observedCompensatedSum_compProd (ω : Environment) (start : Lattice) (a n : ℕ)
    (μ : Measure ((↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice)))
    [IsFiniteMeasure μ]
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    Integrable (fun q => observedCompensatedSum F q.2)
      (μ ⊗ₘ observedFiniteKernel ω start a n) := by
  have hm : Measurable (fun q : ((↥(Finset.range (a + 1)) → ℝ) ×
      ((i : ↥(Finset.Iic a)) → Choice)) ×
      (ResidualGapSegment n × ObservedWalkSegment n) => observedCompensatedSum F q.2) :=
    (measurable_observedCompensatedSum F).comp measurable_snd
  apply (Measure.integrable_compProd_iff hm.aestronglyMeasurable).2
  constructor
  · filter_upwards with p
    exact (memLp_observedCompensatedSum ω start a n p F B hB).integrable (by norm_num)
  · apply Integrable.of_bound
      (hm.norm.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable)
      (1 + observedSecondMomentCap B)
    filter_upwards with p
    rw [Real.norm_of_nonneg (integral_nonneg (fun z => norm_nonneg _))]
    exact integral_observedCompensatedSum_norm_le ω start a n p F B hB

/-- The compensated statistic is integrable on every positive-count real-time
straddle, after transporting the joint `compProd` law back to the actual path. -/
lemma integrable_observedCompensatedSum_realTimeFuture (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (a n : ℕ)
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
    Integrable (fun z => observedCompensatedSum F (observedRealTimeFuture (s : ℝ) start a n z)) Q := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start hs (a + 1))
  let X := realTimePast a
  let Y := observedRealTimeFuture (s : ℝ) start a n
  let pair : (RateTwoClockSpace × (ℕ → Choice)) →
      (((↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice)) ×
        (ResidualGapSegment n × ObservedWalkSegment n)) := fun z => (X z, Y z)
  let _ : IsProbabilityMeasure (Q.map X) :=
    Measure.isProbabilityMeasure_map (measurable_realTimePast a).aemeasurable
  have hmap : Q.map pair = Q.map X ⊗ₘ observedFiniteKernel ω start a n := by
    exact map_past_observedRealTimeFuture_succ ω start hs a n
  have hjoint : Integrable (fun q => observedCompensatedSum F q.2) (Q.map pair) := by
    rw [hmap]
    exact integrable_observedCompensatedSum_compProd ω start a n (Q.map X) F B hB
  have hp : AEMeasurable pair Q :=
    ((measurable_realTimePast a).prodMk
      (measurable_observedRealTimeFuture (s : ℝ) start a n)).aemeasurable
  exact (integrable_map_measure hjoint.1 hp).1 hjoint

/-- The compensated square is likewise integrable on the actual real-time law. -/
lemma integrable_observedCompensatedSum_sq_realTimeFuture (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (a n : ℕ)
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
    Integrable (fun z => (observedCompensatedSum F
      (observedRealTimeFuture (s : ℝ) start a n z)) ^ 2) Q := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start hs (a + 1))
  let X := realTimePast a
  let Y := observedRealTimeFuture (s : ℝ) start a n
  let pair : (RateTwoClockSpace × (ℕ → Choice)) →
      (((↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice)) ×
        (ResidualGapSegment n × ObservedWalkSegment n)) := fun z => (X z, Y z)
  let _ : IsProbabilityMeasure (Q.map X) :=
    Measure.isProbabilityMeasure_map (measurable_realTimePast a).aemeasurable
  have hmap : Q.map pair = Q.map X ⊗ₘ observedFiniteKernel ω start a n := by
    exact map_past_observedRealTimeFuture_succ ω start hs a n
  have hjoint : Integrable (fun q => (observedCompensatedSum F q.2) ^ 2) (Q.map pair) := by
    rw [hmap]
    exact integrable_observedCompensatedSum_sq_compProd ω start a n (Q.map X) F B hB
  have hp : AEMeasurable pair Q :=
    ((measurable_realTimePast a).prodMk
      (measurable_observedRealTimeFuture (s : ℝ) start a n)).aemeasurable
  exact (integrable_map_measure hjoint.1 hp).1 hjoint

/-- **Actual conditional first moment.** Given the proper completed clock and
choice past on a positive-count straddle, the compensated finite observed sum
has conditional expectation zero. The spatial observations run from skeleton
time `a+1` through `a+n+1`. -/
theorem condExp_observedCompensatedSum_succ (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (a n : ℕ)
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
    Q[fun z => observedCompensatedSum F (observedRealTimeFuture (s : ℝ) start a n z) |
      MeasurableSpace.comap (realTimePast a) inferInstance] =ᵐ[Q] 0 := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start hs (a + 1))
  let X := realTimePast a
  let Y := observedRealTimeFuture (s : ℝ) start a n
  have hfi : Integrable (fun z => observedCompensatedSum F (Y z)) Q :=
    integrable_observedCompensatedSum_realTimeFuture ω start hs a n F B hB
  have hcond := condExp_ae_eq_integral_condDistrib (μ := Q) (X := X) (Y := Y)
    (f := observedCompensatedSum F) (measurable_realTimePast a)
    (measurable_observedRealTimeFuture (s : ℝ) start a n).aemeasurable
    (measurable_observedCompensatedSum F).stronglyMeasurable hfi
  have hdist : condDistrib Y X Q =ᵐ[Q.map X] observedFiniteKernel ω start a n :=
    condDistrib_observedRealTimeFuture_succ ω start hs a n
  have hdist' : ∀ᵐ z ∂Q, condDistrib Y X Q (X z) = observedFiniteKernel ω start a n (X z) :=
    ae_of_ae_map (measurable_realTimePast a).aemeasurable hdist
  change Q[fun z => observedCompensatedSum F (Y z) |
    MeasurableSpace.comap X inferInstance] =ᵐ[Q] 0
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk]
  exact integral_observedCompensatedSum ω start a n (X z) F B hB

/-- **Actual conditional second moment.** The conditional expectation of the
compensated square is one quarter of the sum of the spatial second moments,
still evaluated by the original prefix-conditioned partial trajectory. -/
theorem condExp_observedCompensatedSum_sq_succ (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (a n : ℕ)
    (F : (i : ↥(Finset.Iic n)) → ObservedWalkSegment n → ℝ) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i w, ‖F i w‖ ≤ B i) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
    Q[fun z => (observedCompensatedSum F (observedRealTimeFuture (s : ℝ) start a n z)) ^ 2 |
      MeasurableSpace.comap (realTimePast a) inferInstance] =ᵐ[Q]
      fun z => (1 / 4 : ℝ) * ∫ w, ∑ i, (F i w) ^ 2
        ∂((Kernel.partialTraj (X := fun _ : ℕ => Choice) (nextChoiceKernel ω start)
          a (a + n) (realTimePast a z).2).map (observedWalkSegmentOfPrefix start a n)) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start hs (a + 1))
  let X := realTimePast a
  let Y := observedRealTimeFuture (s : ℝ) start a n
  have hfi : Integrable (fun z => (observedCompensatedSum F (Y z)) ^ 2) Q :=
    integrable_observedCompensatedSum_sq_realTimeFuture ω start hs a n F B hB
  have hcond := condExp_ae_eq_integral_condDistrib (μ := Q) (X := X) (Y := Y)
    (f := fun z => (observedCompensatedSum F z) ^ 2) (measurable_realTimePast a)
    (measurable_observedRealTimeFuture (s : ℝ) start a n).aemeasurable
    ((measurable_observedCompensatedSum F).pow_const 2).stronglyMeasurable hfi
  have hdist : condDistrib Y X Q =ᵐ[Q.map X] observedFiniteKernel ω start a n :=
    condDistrib_observedRealTimeFuture_succ ω start hs a n
  have hdist' : ∀ᵐ z ∂Q, condDistrib Y X Q (X z) = observedFiniteKernel ω start a n (X z) :=
    ae_of_ae_map (measurable_realTimePast a).aemeasurable hdist
  change Q[fun z => (observedCompensatedSum F (Y z)) ^ 2 |
    MeasurableSpace.comap X inferInstance] =ᵐ[Q]
    fun z => (1 / 4 : ℝ) * ∫ w, ∑ i, (F i w) ^ 2
      ∂((Kernel.partialTraj (X := fun _ : ℕ => Choice) (nextChoiceKernel ω start)
        a (a + n) (X z).2).map (observedWalkSegmentOfPrefix start a n))
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk]
  exact integral_observedCompensatedSum_sq ω start a n (X z) F B hB



-- Module-local instance audit hook.
#check @rateTwoExpProbability
#print axioms rateTwoExpProbability

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.Moments
