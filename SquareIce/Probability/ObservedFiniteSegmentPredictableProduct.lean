/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedPhysicalBracketVariation
import SquareIce.Probability.FiniteGridCompensatedProduct

set_option pp.fullNames true
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option warningAsError true

/-!
# Mixed predictable products on the observed residual clock

Two coefficient families on the same finite observed segment generate two
compensated residual processes. Their explicit predictable covariation is
`1/4` times the sum of the coefficient products. The proof uses independence
of the fresh residual gap from the entire completed clock/spatial prefix. No
independence is imposed on the spatial walk or on the two coefficient
families. All mixed-window residues are retained. This is a finite-arrival
construction, not a continuous-time martingale, mesh limit or FCLT.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableProduct

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Moments
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableTwoPeriod
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableFinite
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag.BracketVariation
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableConvergence
open SquareIce.FullPlaneWalk.ArrivalCount
open SquareIce.PoissonRestart

local instance rateTwoExpProbability : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

local instance observedClockSpatialProbability {ι W : Type*} [Fintype ι]
    [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (clockSpatialMeasure (ι := ι) ν) :=
  clockSpatialMeasure_isProbability ν

/-- Mixed conditional moment with two different predictable coefficients. -/
theorem condExp_clockInnovation_predictable_mul_two {ι W P : Type*} [Fintype ι]
    [MeasurableSpace W] [MeasurableSpace P] {ν : Measure W} [IsProbabilityMeasure ν]
    (j : ι) (past : ((ι → ℝ) × W) → P) (hpast : Measurable past)
    (q r : ℝ → ℝ) (hqm : Measurable q) (hrm : Measurable r)
    (hq : MemLp q 2 (expMeasure (2 : ℝ))) (hr : MemLp r 2 (expMeasure (2 : ℝ)))
    (V : ℝ) (hqV : ∫ t, q t * r t ∂expMeasure (2 : ℝ) = V)
    (ψ χ : P → ℝ) (hψ : Measurable ψ) (hχ : Measurable χ)
    (B C : ℝ) (hB : ∀ p, ‖ψ p‖ ≤ B) (hC : ∀ p, ‖χ p‖ ≤ C)
    (hind : IndepFun (fun z : (ι → ℝ) × W => z.1 j) past (clockSpatialMeasure ν)) :
    (clockSpatialMeasure ν)[fun z =>
      (q (z.1 j) * ψ (past z)) * (r (z.1 j) * χ (past z)) |
      MeasurableSpace.comap past inferInstance] =ᵐ[clockSpatialMeasure ν]
      fun z => V * (ψ (past z) * χ (past z)) := by
  let Q : ℝ → ℝ := fun t => q t * r t
  let Ψ : P → ℝ := fun p => ψ p * χ p
  have hQm : Measurable Q := hqm.mul hrm
  have hΨm : Measurable Ψ := hψ.mul hχ
  have hqc : MemLp (fun z : (ι → ℝ) × W => q (z.1 j)) 2 (clockSpatialMeasure ν) :=
    hq.comp_measurePreserving (measurePreserving_clockSpatial_eval ν j)
  have hrc : MemLp (fun z : (ι → ℝ) × W => r (z.1 j)) 2 (clockSpatialMeasure ν) :=
    hr.comp_measurePreserving (measurePreserving_clockSpatial_eval ν j)
  have hwq : MemLp (fun z : (ι → ℝ) × W => q (z.1 j) * ψ (past z)) 2
      (clockSpatialMeasure ν) := memLp_clockWeighted j past hpast q hq ψ hψ B hB
  have hwr : MemLp (fun z : (ι → ℝ) × W => r (z.1 j) * χ (past z)) 2
      (clockSpatialMeasure ν) := memLp_clockWeighted j past hpast r hr χ hχ C hC
  have hQi : Integrable (fun z : (ι → ℝ) × W => Q (z.1 j)) (clockSpatialMeasure ν) :=
    hqc.integrable_mul hrc
  have hWi : Integrable (fun z : (ι → ℝ) × W => Q (z.1 j) * Ψ (past z))
      (clockSpatialMeasure ν) := by
    apply Integrable.congr (hwq.integrable_mul hwr)
    filter_upwards with z
    change (q (z.1 j) * ψ (past z)) * (r (z.1 j) * χ (past z)) =
      Q (z.1 j) * Ψ (past z)
    dsimp only [Q, Ψ]
    ring
  have hc := condExp_clockWeight_mul_predictable j past hpast Q hQm Ψ hΨm hind hQi hWi
  have heq : (fun z : (ι → ℝ) × W =>
      (q (z.1 j) * ψ (past z)) * (r (z.1 j) * χ (past z))) =ᵐ[clockSpatialMeasure ν]
      (fun z => Q (z.1 j) * Ψ (past z)) := by
    filter_upwards with z
    dsimp only [Q, Ψ]
    ring
  filter_upwards [condExp_congr_ae heq, hc] with z hz hcz
  rw [hz, hcz]
  dsimp only [Ψ]
  rw [show (∫ t, Q t ∂expMeasure (2 : ℝ)) = V from hqV]

/-- Explicit mixed predictable covariation density before residual gap `i`. -/
def observedFiniteCovariationIncrement {n : ℕ} (F G : ObservedCoefficientFamily n)
    (i : ↥(Finset.Iic n)) (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ :=
  (1 / 4 : ℝ) * (F i (observedPrefix i.1 z) * G i (observedPrefix i.1 z))

/-- Natural-index mixed covariation density, zero beyond the actual segment. -/
def observedFiniteCovariationIncrementAt {n : ℕ} (F G : ObservedCoefficientFamily n)
    (i : ℕ) (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ :=
  if h : i < n + 1 then observedFiniteCovariationIncrement F G
    ⟨i, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (by simpa using h))⟩ z else 0

/-- The common predictable covariation of the two residual processes. -/
def observedFiniteCovariation {n : ℕ} (F G : ObservedCoefficientFamily n) (t : ℕ)
    (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ :=
  ∑ i ∈ Finset.range t, observedFiniteCovariationIncrementAt F G i z

/-- Product of the two compensated residual processes minus their covariation. -/
def observedFiniteCompensatedProduct {n : ℕ} (F G : ObservedCoefficientFamily n)
    (t : ℕ) (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ :=
  observedFiniteProcess F t z * observedFiniteProcess G t z -
    observedFiniteCovariation F G t z

/-- Inverse-square bracket normalization matching two equal amplitude scales. -/
def normalizedObservedFiniteCovariation {n : ℕ} (a : ℝ)
    (F G : ObservedCoefficientFamily n) (t : ℕ)
    (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ :=
  a ^ 2 * observedFiniteCovariation F G t z

/-- Product of the two normalized processes minus normalized covariation. -/
def normalizedObservedFiniteCompensatedProduct {n : ℕ} (a : ℝ)
    (F G : ObservedCoefficientFamily n) (t : ℕ)
    (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ :=
  normalizedObservedFiniteProcess a F t z * normalizedObservedFiniteProcess a G t z -
    normalizedObservedFiniteCovariation a F G t z

lemma normalizedObservedFiniteCompensatedProduct_eq {n : ℕ} (a : ℝ)
    (F G : ObservedCoefficientFamily n) (t : ℕ)
    (z : ResidualGapSegment n × ObservedWalkSegment n) :
    normalizedObservedFiniteCompensatedProduct a F G t z =
      a ^ 2 * observedFiniteCompensatedProduct F G t z := by
  unfold normalizedObservedFiniteCompensatedProduct normalizedObservedFiniteProcess
    normalizedObservedFiniteCovariation observedFiniteCompensatedProduct
  ring

lemma observedFiniteCovariationIncrementAt_of_lt {n : ℕ}
    (F G : ObservedCoefficientFamily n) {i : ℕ} (hi : i < n + 1) :
    observedFiniteCovariationIncrementAt F G i = observedFiniteCovariationIncrement F G
      ⟨i, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (by simpa using hi))⟩ := by
  funext z
  simp [observedFiniteCovariationIncrementAt, hi]

lemma measurable_observedFiniteCovariationIncrement {n : ℕ}
    (F G : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (hG : ∀ i, Measurable (G i)) (i : ↥(Finset.Iic n)) :
    Measurable (observedFiniteCovariationIncrement F G i) := by
  exact measurable_const.mul (((hF i).comp (measurable_observedPrefix i.1)).mul
    ((hG i).comp (measurable_observedPrefix i.1)))

lemma stronglyMeasurable_observedFiniteCovariationIncrement_of_le {n : ℕ}
    (F G : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (hG : ∀ i, Measurable (G i)) (i : ↥(Finset.Iic n)) {t : ℕ} (hit : i.1 ≤ t) :
    StronglyMeasurable[observedFiniteSigma n t]
      (observedFiniteCovariationIncrement F G i) := by
  exact stronglyMeasurable_const.mul
    ((stronglyMeasurable_observedFiniteCoefficient_of_le F hF i hit).mul
      (stronglyMeasurable_observedFiniteCoefficient_of_le G hG i hit))

lemma integrable_observedFiniteCovariationIncrement {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F G : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (hG : ∀ i, Measurable (G i)) (B C : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i p, ‖F i p‖ ≤ B i) (hC : ∀ i p, ‖G i p‖ ≤ C i)
    (i : ↥(Finset.Iic n)) :
    Integrable (observedFiniteCovariationIncrement F G i) (clockSpatialMeasure ν) := by
  have hFm : Measurable (fun z : ResidualGapSegment n × ObservedWalkSegment n =>
      F i (observedPrefix i.1 z)) := (hF i).comp (measurable_observedPrefix i.1)
  have hGm : Measurable (fun z : ResidualGapSegment n × ObservedWalkSegment n =>
      G i (observedPrefix i.1 z)) := (hG i).comp (measurable_observedPrefix i.1)
  have hF2 : MemLp (fun z : ResidualGapSegment n × ObservedWalkSegment n =>
      F i (observedPrefix i.1 z)) 2 (clockSpatialMeasure ν) :=
    MemLp.of_bound hFm.aestronglyMeasurable (B i) (ae_of_all _ (fun z => hB i _))
  have hG2 : MemLp (fun z : ResidualGapSegment n × ObservedWalkSegment n =>
      G i (observedPrefix i.1 z)) 2 (clockSpatialMeasure ν) :=
    MemLp.of_bound hGm.aestronglyMeasurable (C i) (ae_of_all _ (fun z => hC i _))
  exact (hF2.integrable_mul hG2).const_mul (1 / 4 : ℝ)

lemma integrable_observedFiniteCovariationIncrementAt {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F G : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (hG : ∀ i, Measurable (G i)) (B C : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i p, ‖F i p‖ ≤ B i) (hC : ∀ i p, ‖G i p‖ ≤ C i) (i : ℕ) :
    Integrable (observedFiniteCovariationIncrementAt F G i) (clockSpatialMeasure ν) := by
  by_cases hi : i < n + 1
  · rw [observedFiniteCovariationIncrementAt_of_lt F G hi]
    exact integrable_observedFiniteCovariationIncrement F G hF hG B C hB hC _
  · have hzero : observedFiniteCovariationIncrementAt (n := n) F G i = 0 := by
      funext z
      simp [observedFiniteCovariationIncrementAt, hi]
    rw [hzero]
    exact integrable_const _

/-- The mixed one-step residual moment is exactly the cross bracket density. -/
theorem condExp_observedFiniteInnovation_mul {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F G : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (hG : ∀ i, Measurable (G i)) (B C : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i p, ‖F i p‖ ≤ B i) (hC : ∀ i p, ‖G i p‖ ≤ C i)
    (i : ↥(Finset.Iic n)) :
    (clockSpatialMeasure ν)[fun z => observedFiniteInnovation F i z *
      observedFiniteInnovation G i z | observedFiniteSigma n i.1] =ᵐ[clockSpatialMeasure ν]
      observedFiniteCovariationIncrement F G i := by
  have hqV : (∫ t, rateTwoCenteredResidual t * rateTwoCenteredResidual t
      ∂expMeasure (2 : ℝ)) = 1 / 4 := by
    simpa only [pow_two] using integral_rateTwoCenteredResidual_sq
  exact condExp_clockInnovation_predictable_mul_two i (observedPrefix i.1)
    (measurable_observedPrefix i.1) rateTwoCenteredResidual rateTwoCenteredResidual
    measurable_rateTwoCenteredResidual measurable_rateTwoCenteredResidual
    memLp_rateTwoCenteredResidual memLp_rateTwoCenteredResidual (1 / 4 : ℝ) hqV
    (F i) (G i) (hF i) (hG i) (B i) (C i) (hB i) (hC i)
    (indepFun_clockSpatial_observedPrefix i)

@[simp] lemma observedFiniteCovariation_zero {n : ℕ} (F G : ObservedCoefficientFamily n) :
    observedFiniteCovariation F G 0 = 0 := by
  funext z
  simp [observedFiniteCovariation]

lemma observedFiniteCovariation_succ {n : ℕ} (F G : ObservedCoefficientFamily n)
    (t : ℕ) (z : ResidualGapSegment n × ObservedWalkSegment n) :
    observedFiniteCovariation F G (t + 1) z = observedFiniteCovariation F G t z +
      observedFiniteCovariationIncrementAt F G t z := by
  unfold observedFiniteCovariation
  rw [Finset.sum_range_succ]

lemma observedFiniteCovariation_succ_of_not_le {n : ℕ} (F G : ObservedCoefficientFamily n)
    {t : ℕ} (ht : ¬t ≤ n) : observedFiniteCovariation F G (t + 1) =
      observedFiniteCovariation F G t := by
  have ht0 : ¬t < n + 1 := by omega
  have hzero : observedFiniteCovariationIncrementAt (n := n) F G t = 0 := by
    funext z
    simp [observedFiniteCovariationIncrementAt, ht0]
  funext z
  rw [observedFiniteCovariation_succ, hzero]
  exact add_zero _

/-- One compensated-product step with all mixed and residual terms visible. -/
lemma observedFiniteCompensatedProduct_succ {n : ℕ} (F G : ObservedCoefficientFamily n)
    (t : ℕ) (z : ResidualGapSegment n × ObservedWalkSegment n) :
    observedFiniteCompensatedProduct F G (t + 1) z =
      observedFiniteCompensatedProduct F G t z +
        observedFiniteProcess F t z * observedFiniteInnovationAt G t z +
        observedFiniteInnovationAt F t z * observedFiniteProcess G t z +
        observedFiniteInnovationAt F t z * observedFiniteInnovationAt G t z -
        observedFiniteCovariationIncrementAt F G t z := by
  unfold observedFiniteCompensatedProduct
  rw [observedFiniteProcess_succ, observedFiniteProcess_succ, observedFiniteCovariation_succ]
  ring

/-- Finite-window compensated-product identity; no mixed lag is discarded. -/
lemma observedFiniteCompensatedProduct_sub {n : ℕ} (F G : ObservedCoefficientFamily n)
    (z : ResidualGapSegment n × ObservedWalkSegment n) {s t : ℕ} (hst : s ≤ t) :
    observedFiniteCompensatedProduct F G t z - observedFiniteCompensatedProduct F G s z =
      ∑ k ∈ Finset.Ico s t,
        (observedFiniteProcess F k z * observedFiniteInnovationAt G k z +
          observedFiniteInnovationAt F k z * observedFiniteProcess G k z +
          observedFiniteInnovationAt F k z * observedFiniteInnovationAt G k z -
          observedFiniteCovariationIncrementAt F G k z) := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    rw [Finset.sum_Ico_succ_top hst, ← ih, observedFiniteCompensatedProduct_succ]
    ring

lemma isStronglyPredictable_observedFiniteCovariation {n : ℕ}
    (F G : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (hG : ∀ i, Measurable (G i)) :
    IsStronglyPredictable (observedFiniteFiltration n) (observedFiniteCovariation F G) := by
  apply IsStronglyPredictable.of_measurable_add_one
  · change StronglyMeasurable[observedFiniteSigma n 0] (observedFiniteCovariation F G 0)
    rw [observedFiniteCovariation_zero]
    exact stronglyMeasurable_const
  · intro t
    change StronglyMeasurable[observedFiniteSigma n t] (observedFiniteCovariation F G (t + 1))
    rw [show observedFiniteCovariation F G (t + 1) = ∑ k ∈ Finset.range (t + 1),
      observedFiniteCovariationIncrementAt F G k from by
      funext z
      simp [observedFiniteCovariation]]
    apply Finset.stronglyMeasurable_sum
    intro k hk
    have hkt : k < t + 1 := Finset.mem_range.mp hk
    by_cases hkn : k < n + 1
    · rw [observedFiniteCovariationIncrementAt_of_lt F G hkn]
      exact stronglyMeasurable_observedFiniteCovariationIncrement_of_le F G hF hG _
        (Nat.le_of_lt_succ hkt)
    · have hzero : observedFiniteCovariationIncrementAt (n := n) F G k = 0 := by
        funext z
        simp [observedFiniteCovariationIncrementAt, hkn]
      rw [hzero]
      exact stronglyMeasurable_const

lemma adapted_observedFiniteCovariation {n : ℕ} (F G : ObservedCoefficientFamily n)
    (hF : ∀ i, Measurable (F i)) (hG : ∀ i, Measurable (G i)) :
    StronglyAdapted (observedFiniteFiltration n) (observedFiniteCovariation F G) :=
  (isStronglyPredictable_observedFiniteCovariation F G hF hG).stronglyAdapted

lemma integrable_observedFiniteCovariation {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F G : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (hG : ∀ i, Measurable (G i)) (B C : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i p, ‖F i p‖ ≤ B i) (hC : ∀ i p, ‖G i p‖ ≤ C i) (t : ℕ) :
    Integrable (observedFiniteCovariation F G t) (clockSpatialMeasure ν) := by
  unfold observedFiniteCovariation
  exact integrable_finsetSum _ (fun i _hi =>
    integrable_observedFiniteCovariationIncrementAt F G hF hG B C hB hC i)

/-- Conditional product of the next increments, including the zero tail. -/
theorem condExp_observedFiniteProcess_increment_mul {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F G : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (hG : ∀ i, Measurable (G i)) (B C : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i p, ‖F i p‖ ≤ B i) (hC : ∀ i p, ‖G i p‖ ≤ C i) (t : ℕ) :
    (clockSpatialMeasure ν)[fun z =>
      (observedFiniteProcess F (t + 1) z - observedFiniteProcess F t z) *
        (observedFiniteProcess G (t + 1) z - observedFiniteProcess G t z) |
        observedFiniteSigma n t] =ᵐ[clockSpatialMeasure ν]
      observedFiniteCovariationIncrementAt F G t := by
  by_cases ht : t ≤ n
  · let i : ↥(Finset.Iic n) := ⟨t, Finset.mem_Iic.mpr ht⟩
    have hin : t < n + 1 := by omega
    have hFt : observedFiniteInnovationAt F t = observedFiniteInnovation F i :=
      observedFiniteInnovationAt_of_lt F hin
    have hGt : observedFiniteInnovationAt G t = observedFiniteInnovation G i :=
      observedFiniteInnovationAt_of_lt G hin
    have hCt : observedFiniteCovariationIncrementAt F G t =
        observedFiniteCovariationIncrement F G i :=
      observedFiniteCovariationIncrementAt_of_lt F G hin
    have heq : (fun z =>
        (observedFiniteProcess F (t + 1) z - observedFiniteProcess F t z) *
          (observedFiniteProcess G (t + 1) z - observedFiniteProcess G t z)) =ᵐ[
          clockSpatialMeasure ν] fun z => observedFiniteInnovation F i z *
            observedFiniteInnovation G i z := by
      filter_upwards with z
      rw [observedFiniteProcess_succ, observedFiniteProcess_succ, hFt, hGt]
      ring
    have hprod := condExp_observedFiniteInnovation_mul (ν := ν) F G hF hG B C hB hC i
    exact (condExp_congr_ae heq).trans
      (hprod.trans (ae_of_all _ (fun z => (congrFun hCt z).symm)))
  · have ht0 : ¬t < n + 1 := by omega
    have hFproc := observedFiniteProcess_succ_of_not_le F ht
    have hGproc := observedFiniteProcess_succ_of_not_le G ht
    have hzero : observedFiniteCovariationIncrementAt (n := n) F G t = 0 := by
      funext z
      simp [observedFiniteCovariationIncrementAt, ht0]
    have heq : (fun z =>
        (observedFiniteProcess F (t + 1) z - observedFiniteProcess F t z) *
          (observedFiniteProcess G (t + 1) z - observedFiniteProcess G t z)) =ᵐ[
          clockSpatialMeasure ν] 0 := by
      filter_upwards with z
      rw [congrFun hFproc z, congrFun hGproc z]
      simp
    rw [hzero]
    exact (condExp_congr_ae heq).trans (by simp)

/-- The explicit mixed bracket is the grid predictable covariation. -/
theorem gridPredictableCovariation_observedFiniteProcess {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F G : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (hG : ∀ i, Measurable (G i)) (B C : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i p, ‖F i p‖ ≤ B i) (hC : ∀ i p, ‖G i p‖ ≤ C i) (t : ℕ) :
    gridPredictableCovariation (clockSpatialMeasure ν) (observedFiniteFiltration n)
      (observedFiniteProcess F) (observedFiniteProcess G) t =ᵐ[clockSpatialMeasure ν]
      observedFiniteCovariation F G t := by
  rw [show gridPredictableCovariation (clockSpatialMeasure ν) (observedFiniteFiltration n)
      (observedFiniteProcess F) (observedFiniteProcess G) t =
    ∑ k ∈ Finset.range t, (clockSpatialMeasure ν)[fun z =>
      (observedFiniteProcess F (k + 1) z - observedFiniteProcess F k z) *
        (observedFiniteProcess G (k + 1) z - observedFiniteProcess G k z) |
        observedFiniteSigma n k] from by
    funext z
    simp [gridPredictableCovariation, observedFiniteFiltration]]
  rw [show observedFiniteCovariation F G t = ∑ k ∈ Finset.range t,
    observedFiniteCovariationIncrementAt F G k from by
    funext z
    simp [observedFiniteCovariation]]
  exact eventuallyEq_sum (fun k _hk =>
    condExp_observedFiniteProcess_increment_mul F G hF hG B C hB hC k)

/-- The mixed product is compensated on one actual clock/spatial filtration. -/
theorem martingale_observedFiniteCompensatedProduct {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F G : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (hG : ∀ i, Measurable (G i)) (B C : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i p, ‖F i p‖ ≤ B i) (hC : ∀ i p, ‖G i p‖ ≤ C i) :
    Martingale (observedFiniteCompensatedProduct F G) (observedFiniteFiltration n)
      (clockSpatialMeasure ν) := by
  have h := martingale_mul_sub_gridPredictableCovariation
    (P := clockSpatialMeasure ν) (N := observedFiniteFiltration n)
    (martingale_observedFiniteProcess F hF B hB)
    (martingale_observedFiniteProcess G hG C hC)
    (memLp_observedFiniteProcess F hF B hB) (memLp_observedFiniteProcess G hG C hC)
  apply h.congr
  · intro t
    exact ((adapted_observedFiniteProcess F hF t).mul
      (adapted_observedFiniteProcess G hG t)).sub
        (adapted_observedFiniteCovariation F G hF hG t)
  · intro t
    filter_upwards [gridPredictableCovariation_observedFiniteProcess
      F G hF hG B C hB hC t] with z hz
    exact congrArg (fun r => observedFiniteProcess F t z * observedFiniteProcess G t z - r) hz

/-- Amplitude normalization preserves the exact mixed compensation. -/
theorem martingale_normalizedObservedFiniteCompensatedProduct {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (a : ℝ) (F G : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (hG : ∀ i, Measurable (G i)) (B C : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i p, ‖F i p‖ ≤ B i) (hC : ∀ i p, ‖G i p‖ ≤ C i) :
    Martingale (normalizedObservedFiniteCompensatedProduct a F G)
      (observedFiniteFiltration n) (clockSpatialMeasure ν) := by
  have h := (martingale_observedFiniteCompensatedProduct (ν := ν)
    F G hF hG B C hB hC).smul (a ^ 2)
  apply h.congr
  · intro t
    exact ((stronglyMeasurable_const.mul (adapted_observedFiniteProcess F hF t)).mul
      (stronglyMeasurable_const.mul (adapted_observedFiniteProcess G hG t))).sub
        (stronglyMeasurable_const.mul (adapted_observedFiniteCovariation F G hF hG t))
  · intro t
    filter_upwards with z
    exact (normalizedObservedFiniteCompensatedProduct_eq a F G t z).symm.trans (by rfl)

/-- The compensated product on the original prefix-conditioned finite kernel. -/
theorem martingale_observedFiniteCompensatedProduct_observedFiniteKernel
    (ω : Environment) (start : Lattice) (a n : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (F G : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (hG : ∀ i, Measurable (G i)) (B C : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i q, ‖F i q‖ ≤ B i) (hC : ∀ i q, ‖G i q‖ ≤ C i) :
    Martingale (observedFiniteCompensatedProduct F G) (observedFiniteFiltration n)
      (observedFiniteKernel ω start a n p) := by
  let ν := (Kernel.partialTraj (X := fun _ : ℕ => Choice)
    (nextChoiceKernel ω start) a (a + n) p.2).map (observedWalkSegmentOfPrefix start a n)
  let _ : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map
      (measurable_observedWalkSegmentOfPrefix start a n).aemeasurable
  rw [observedFiniteKernel_apply]
  exact martingale_observedFiniteCompensatedProduct (ν := ν) F G hF hG B C hB hC

/-- Normalized compensated product on the same original finite kernel. -/
theorem martingale_normalizedObservedFiniteCompensatedProduct_observedFiniteKernel
    (ω : Environment) (start : Lattice) (a n : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (scale : ℝ) (F G : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (hG : ∀ i, Measurable (G i)) (B C : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i q, ‖F i q‖ ≤ B i) (hC : ∀ i q, ‖G i q‖ ≤ C i) :
    Martingale (normalizedObservedFiniteCompensatedProduct scale F G)
      (observedFiniteFiltration n) (observedFiniteKernel ω start a n p) := by
  let ν := (Kernel.partialTraj (X := fun _ : ℕ => Choice)
    (nextChoiceKernel ω start) a (a + n) p.2).map (observedWalkSegmentOfPrefix start a n)
  let _ : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map
      (measurable_observedWalkSegmentOfPrefix start a n).aemeasurable
  rw [observedFiniteKernel_apply]
  exact martingale_normalizedObservedFiniteCompensatedProduct (ν := ν)
    scale F G hF hG B C hB hC

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableProduct
