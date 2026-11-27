/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedFiniteSegmentCappedLag
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.Basic

set_option pp.fullNames true
set_option maxHeartbeats 800000

/-!
# Predictable two-period innovations on an observed clock/space law

This file adds a sequential tower to the finite observed residual-gap moments.
The spatial law is arbitrary. Only the exponential clock coordinates are
independent. A later coefficient is measurable for the completed earlier
clock/spatial past, so it can be pulled out of conditional expectation.

No spatial independence, fresh skeleton, optional stopping, tightness, or
continuous-time covariation is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableTwoPeriod

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Moments
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.CappedLag
open SquareIce.PoissonRestart

local instance rateTwoExpProbability : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

/-- Independent rate-two clocks followed by an arbitrary spatial law. -/
def clockSpatialMeasure {ι W : Type*} [Fintype ι] [MeasurableSpace W]
    (ν : Measure W) : Measure ((ι → ℝ) × W) :=
  (Measure.pi fun _ : ι => expMeasure (2 : ℝ)).prod ν

local instance clockSpatialMeasure_isProbability {ι W : Type*} [Fintype ι]
    [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (clockSpatialMeasure (ι := ι) ν) := by
  unfold clockSpatialMeasure
  infer_instance

lemma measurePreserving_clockSpatial_eval {ι W : Type*} [Fintype ι]
    [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν] (j : ι) :
    MeasurePreserving (fun z : (ι → ℝ) × W => z.1 j)
      (clockSpatialMeasure ν) (expMeasure (2 : ℝ)) := by
  exact (measurePreserving_eval (fun _ : ι => expMeasure (2 : ℝ)) j).comp
    (measurePreserving_fst (ν := ν))

/-- A later clock coordinate is independent of an earlier clock/space pair. -/
theorem indepFun_clockSpatial_eval_pair {ι W : Type*} [Fintype ι]
    [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν]
    (i j : ι) (hji : j ≠ i) :
    IndepFun (fun z : (ι → ℝ) × W => z.1 j)
      (fun z => (z.1 i, z.2)) (clockSpatialMeasure ν) := by
  let π : Measure (ι → ℝ) := Measure.pi fun _ : ι => expMeasure (2 : ℝ)
  let E : Measure ℝ := expMeasure (2 : ℝ)
  have hc : iIndepFun (fun k (g : ι → ℝ) => g k) π :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hp : IndepFun (fun g : ι → ℝ => g j) (fun g => g i) π := hc.indepFun hji
  have hpair : π.map (fun g => (g j, g i)) = E.prod E := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map
      (f := fun g : ι → ℝ => g j) (g := fun g : ι → ℝ => g i)
      (μ := π) (measurable_pi_apply j).aemeasurable
        (measurable_pi_apply i).aemeasurable).1 hp]
    rw [(measurePreserving_eval (fun _ : ι => expMeasure (2 : ℝ)) j).map_eq,
      (measurePreserving_eval (fun _ : ι => expMeasure (2 : ℝ)) i).map_eq]
  have hr : (clockSpatialMeasure ν).map (fun z => ((z.1 j, z.1 i), z.2)) =
      (E.prod E).prod ν := by
    change (π.prod ν).map (Prod.map (fun g => (g j, g i)) id) = _
    rw [← Measure.map_prod_map π ν (by fun_prop) measurable_id, hpair]
    simp only [Measure.map_id]
  have hq : (clockSpatialMeasure ν).map (fun z => (z.1 j, (z.1 i, z.2))) =
      E.prod (E.prod ν) := by
    calc
      (clockSpatialMeasure ν).map (fun z => (z.1 j, (z.1 i, z.2))) =
          ((clockSpatialMeasure ν).map (fun z => ((z.1 j, z.1 i), z.2))).map
            MeasurableEquiv.prodAssoc := by
        rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable (by fun_prop)]
        rfl
      _ = E.prod (E.prod ν) := by rw [hr, Measure.prodAssoc_prod]
  have hL : (clockSpatialMeasure ν).map (fun z : (ι → ℝ) × W => z.1 j) = E :=
    (measurePreserving_clockSpatial_eval ν j).map_eq
  have hX : (clockSpatialMeasure ν).map (fun z : (ι → ℝ) × W => (z.1 i, z.2)) =
      E.prod ν := by
    change (π.prod ν).map (Prod.map (fun g => g i) id) = _
    rw [← Measure.map_prod_map π ν (by fun_prop) measurable_id,
      (measurePreserving_eval (fun _ : ι => expMeasure (2 : ℝ)) i).map_eq,
      Measure.map_id]
  exact (indepFun_iff_map_prod_eq_prod_map_map
    (f := fun z : (ι → ℝ) × W => z.1 j) (g := fun z => (z.1 i, z.2))
    (μ := clockSpatialMeasure ν)
    (((measurable_pi_apply j).comp measurable_fst).aemeasurable)
    ((((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd).aemeasurable)).2
      (hq.trans (congrArg₂ Measure.prod hL.symm hX.symm))

/-- Restriction to an arbitrary completed spatial/clock past preserves the
independence of the later clock. -/
theorem indepFun_clockSpatial_eval_past {ι W P : Type*} [Fintype ι]
    [MeasurableSpace W] [MeasurableSpace P] (ν : Measure W) [IsProbabilityMeasure ν]
    (i j : ι) (hji : j ≠ i) (Φ : (ℝ × W) → P) (hΦ : Measurable Φ) :
    IndepFun (fun z : (ι → ℝ) × W => z.1 j)
      (fun z => Φ (z.1 i, z.2)) (clockSpatialMeasure ν) := by
  simpa only [Function.comp_def, id_eq] using
    (indepFun_clockSpatial_eval_pair ν i j hji).comp measurable_id hΦ

/-- A clock coordinate and an arbitrary spatial observation are independent. -/
theorem indepFun_clockSpatial_eval_spatial {ι W S : Type*} [Fintype ι]
    [MeasurableSpace W] [MeasurableSpace S] (ν : Measure W) [IsProbabilityMeasure ν]
    (i : ι) (s : W → S) (hs : Measurable s) :
    IndepFun (fun z : (ι → ℝ) × W => z.1 i) (fun z => s z.2)
      (clockSpatialMeasure ν) := by
  exact indepFun_prod
    (μ := Measure.pi fun _ : ι => expMeasure (2 : ℝ)) (ν := ν)
    (X := fun g : ι → ℝ => g i) (Y := s) (measurable_pi_apply i) hs

/-- Square integrability of a later clock weight times a bounded predictable
coefficient. The spatial coefficient is bounded, not the exponential clock. -/
lemma memLp_clockWeighted {ι W P : Type*} [Fintype ι]
    [MeasurableSpace W] [MeasurableSpace P] {ν : Measure W} [IsProbabilityMeasure ν]
    (j : ι) (past : ((ι → ℝ) × W) → P) (hpast : Measurable past)
    (q : ℝ → ℝ) (hq : MemLp q 2 (expMeasure (2 : ℝ)))
    (ψ : P → ℝ) (hψ : Measurable ψ) (B : ℝ) (hB : ∀ p, ‖ψ p‖ ≤ B) :
    MemLp (fun z : (ι → ℝ) × W => q (z.1 j) * ψ (past z)) 2
      (clockSpatialMeasure ν) := by
  have hc : MemLp (fun z : (ι → ℝ) × W => q (z.1 j)) 2 (clockSpatialMeasure ν) :=
    hq.comp_measurePreserving (measurePreserving_clockSpatial_eval ν j)
  have hw : MemLp (fun z : (ι → ℝ) × W => ψ (past z)) ∞ (clockSpatialMeasure ν) :=
    MemLp.of_bound ((hψ.comp hpast).aestronglyMeasurable) B
      (ae_of_all _ (fun z => hB (past z)))
  exact hw.mul' hc

/-- Conditional expectation against an arbitrary completed past. -/
theorem condExp_clockWeight_mul_predictable {ι W P : Type*} [Fintype ι]
    [MeasurableSpace W] [MeasurableSpace P] {ν : Measure W} [IsProbabilityMeasure ν]
    (j : ι) (past : ((ι → ℝ) × W) → P) (hpast : Measurable past)
    (q : ℝ → ℝ) (hq : Measurable q) (ψ : P → ℝ) (hψ : Measurable ψ)
    (hind : IndepFun (fun z : (ι → ℝ) × W => z.1 j) past (clockSpatialMeasure ν))
    (hqint : Integrable (fun z : (ι → ℝ) × W => q (z.1 j)) (clockSpatialMeasure ν))
    (hint : Integrable (fun z : (ι → ℝ) × W => q (z.1 j) * ψ (past z))
      (clockSpatialMeasure ν)) :
    (clockSpatialMeasure ν)[fun z => q (z.1 j) * ψ (past z) |
      MeasurableSpace.comap past inferInstance] =ᵐ[clockSpatialMeasure ν]
      fun z => (∫ r, q r ∂expMeasure (2 : ℝ)) * ψ (past z) := by
  let L : ((ι → ℝ) × W) → ℝ := fun z => z.1 j
  let μ := clockSpatialMeasure (ι := ι) ν
  have hL : Measurable L := (measurable_pi_apply j).comp measurable_fst
  have hqi : StronglyMeasurable[MeasurableSpace.comap L inferInstance]
      (fun z => q (L z)) := hq.stronglyMeasurable.comp_measurable (comap_measurable L)
  have hsi : StronglyMeasurable[MeasurableSpace.comap past inferInstance]
      (fun z => ψ (past z)) := hψ.stronglyMeasurable.comp_measurable (comap_measurable past)
  have hind' : Indep (MeasurableSpace.comap L inferInstance)
      (MeasurableSpace.comap past inferInstance) μ :=
    (IndepFun_iff_Indep L past μ).1 hind
  have hc : μ[fun z => q (L z) | MeasurableSpace.comap past inferInstance] =ᵐ[μ]
      fun z => ∫ z, q (L z) ∂μ :=
    condExp_indep_eq hL.comap_le hpast.comap_le hqi hind'
  have hp := condExp_mul_of_stronglyMeasurable_right (μ := μ)
    (m := MeasurableSpace.comap past inferInstance) hsi hint hqint
  have hlaw : MeasurePreserving L μ (expMeasure (2 : ℝ)) :=
    measurePreserving_clockSpatial_eval ν j
  have hi : (∫ z, q (L z) ∂μ) = ∫ r, q r ∂expMeasure (2 : ℝ) := by
    rw [← hlaw.map_eq]
    exact (integral_map hlaw.measurable.aemeasurable hq.aestronglyMeasurable).symm
  change μ[fun z => q (L z) * ψ (past z) |
    MeasurableSpace.comap past inferInstance] =ᵐ[μ]
    fun z => μ[fun z => q (L z) |
      MeasurableSpace.comap past inferInstance] z * ψ (past z) at hp
  change μ[fun z => q (L z) * ψ (past z) |
    MeasurableSpace.comap past inferInstance] =ᵐ[μ] _
  filter_upwards [hp, hc] with z hz hcz
  rw [hz, hcz, hi]

/-- Conditional mean with all integrability proved from `L²`. -/
theorem condExp_clockInnovation_predictable {ι W P : Type*} [Fintype ι]
    [MeasurableSpace W] [MeasurableSpace P] {ν : Measure W} [IsProbabilityMeasure ν]
    (j : ι) (past : ((ι → ℝ) × W) → P) (hpast : Measurable past)
    (q : ℝ → ℝ) (hqm : Measurable q) (hq : MemLp q 2 (expMeasure (2 : ℝ)))
    (hq0 : ∫ r, q r ∂expMeasure (2 : ℝ) = 0)
    (ψ : P → ℝ) (hψ : Measurable ψ) (B : ℝ) (hB : ∀ p, ‖ψ p‖ ≤ B)
    (hind : IndepFun (fun z : (ι → ℝ) × W => z.1 j) past (clockSpatialMeasure ν)) :
    (clockSpatialMeasure ν)[fun z => q (z.1 j) * ψ (past z) |
      MeasurableSpace.comap past inferInstance] =ᵐ[clockSpatialMeasure ν] 0 := by
  have hqc : MemLp (fun z : (ι → ℝ) × W => q (z.1 j)) 2 (clockSpatialMeasure ν) :=
    hq.comp_measurePreserving (measurePreserving_clockSpatial_eval ν j)
  have hc := condExp_clockWeight_mul_predictable j past hpast q hqm ψ hψ hind
    (hqc.integrable (by norm_num))
    ((memLp_clockWeighted j past hpast q hq ψ hψ B hB).integrable (by norm_num))
  filter_upwards [hc] with z hz
  rw [hz, hq0, zero_mul]
  rfl

/-- Conditional second moment of the same predictable clock innovation. -/
theorem condExp_clockInnovation_predictable_sq {ι W P : Type*} [Fintype ι]
    [MeasurableSpace W] [MeasurableSpace P] {ν : Measure W} [IsProbabilityMeasure ν]
    (j : ι) (past : ((ι → ℝ) × W) → P) (hpast : Measurable past)
    (q : ℝ → ℝ) (hqm : Measurable q) (hq : MemLp q 2 (expMeasure (2 : ℝ)))
    (V : ℝ) (hqV : ∫ r, (q r) ^ 2 ∂expMeasure (2 : ℝ) = V)
    (ψ : P → ℝ) (hψ : Measurable ψ) (B : ℝ) (hB : ∀ p, ‖ψ p‖ ≤ B)
    (hind : IndepFun (fun z : (ι → ℝ) × W => z.1 j) past (clockSpatialMeasure ν)) :
    (clockSpatialMeasure ν)[fun z => (q (z.1 j) * ψ (past z)) ^ 2 |
      MeasurableSpace.comap past inferInstance] =ᵐ[clockSpatialMeasure ν]
      fun z => V * (ψ (past z)) ^ 2 := by
  let Q : ℝ → ℝ := fun r => (q r) ^ 2
  let Ψ : P → ℝ := fun p => (ψ p) ^ 2
  have hQm : Measurable Q := hqm.pow_const 2
  have hΨm : Measurable Ψ := hψ.pow_const 2
  have hqc : MemLp (fun z : (ι → ℝ) × W => q (z.1 j)) 2 (clockSpatialMeasure ν) :=
    hq.comp_measurePreserving (measurePreserving_clockSpatial_eval ν j)
  have hw : MemLp (fun z : (ι → ℝ) × W => q (z.1 j) * ψ (past z)) 2
      (clockSpatialMeasure ν) := memLp_clockWeighted j past hpast q hq ψ hψ B hB
  have hQi : Integrable (fun z : (ι → ℝ) × W => Q (z.1 j)) (clockSpatialMeasure ν) := by
    exact hqc.integrable_sq
  have hWi : Integrable (fun z : (ι → ℝ) × W => Q (z.1 j) * Ψ (past z))
      (clockSpatialMeasure ν) := by
    apply Integrable.congr hw.integrable_sq
    filter_upwards with z
    dsimp [Q, Ψ]
    ring
  have hc := condExp_clockWeight_mul_predictable j past hpast Q hQm Ψ hΨm hind hQi hWi
  have heq : (fun z : (ι → ℝ) × W => (q (z.1 j) * ψ (past z)) ^ 2) =ᵐ[clockSpatialMeasure ν]
      (fun z => Q (z.1 j) * Ψ (past z)) := by
    filter_upwards with z
    dsimp [Q, Ψ]
    ring
  filter_upwards [condExp_congr_ae heq, hc] with z hz hcz
  rw [hz, hcz]
  dsimp [Ψ]
  rw [show (∫ r, Q r ∂expMeasure (2 : ℝ)) = V from hqV]

/-- Conditional mixed moment in one later clock period, retaining the
capped/unfinished cross term. -/
theorem condExp_clockInnovation_predictable_mul {ι W P : Type*} [Fintype ι]
    [MeasurableSpace W] [MeasurableSpace P] {ν : Measure W} [IsProbabilityMeasure ν]
    (j : ι) (past : ((ι → ℝ) × W) → P) (hpast : Measurable past)
    (q r : ℝ → ℝ) (hqm : Measurable q) (hrm : Measurable r)
    (hq : MemLp q 2 (expMeasure (2 : ℝ))) (hr : MemLp r 2 (expMeasure (2 : ℝ)))
    (V : ℝ) (hqV : ∫ t, q t * r t ∂expMeasure (2 : ℝ) = V)
    (ψ : P → ℝ) (hψ : Measurable ψ) (B : ℝ) (hB : ∀ p, ‖ψ p‖ ≤ B)
    (hind : IndepFun (fun z : (ι → ℝ) × W => z.1 j) past (clockSpatialMeasure ν)) :
    (clockSpatialMeasure ν)[fun z =>
      (q (z.1 j) * ψ (past z)) * (r (z.1 j) * ψ (past z)) |
      MeasurableSpace.comap past inferInstance] =ᵐ[clockSpatialMeasure ν]
      fun z => V * (ψ (past z)) ^ 2 := by
  let Q : ℝ → ℝ := fun t => q t * r t
  let Ψ : P → ℝ := fun p => (ψ p) ^ 2
  have hQm : Measurable Q := hqm.mul hrm
  have hΨm : Measurable Ψ := hψ.pow_const 2
  have hqc : MemLp (fun z : (ι → ℝ) × W => q (z.1 j)) 2 (clockSpatialMeasure ν) :=
    hq.comp_measurePreserving (measurePreserving_clockSpatial_eval ν j)
  have hrc : MemLp (fun z : (ι → ℝ) × W => r (z.1 j)) 2 (clockSpatialMeasure ν) :=
    hr.comp_measurePreserving (measurePreserving_clockSpatial_eval ν j)
  have hwq : MemLp (fun z : (ι → ℝ) × W => q (z.1 j) * ψ (past z)) 2
      (clockSpatialMeasure ν) := memLp_clockWeighted j past hpast q hq ψ hψ B hB
  have hwr : MemLp (fun z : (ι → ℝ) × W => r (z.1 j) * ψ (past z)) 2
      (clockSpatialMeasure ν) := memLp_clockWeighted j past hpast r hr ψ hψ B hB
  have hQi : Integrable (fun z : (ι → ℝ) × W => Q (z.1 j)) (clockSpatialMeasure ν) := by
    exact hqc.integrable_mul hrc
  have hWi : Integrable (fun z : (ι → ℝ) × W => Q (z.1 j) * Ψ (past z))
      (clockSpatialMeasure ν) := by
    apply Integrable.congr (hwq.integrable_mul hwr)
    filter_upwards with z
    dsimp [Q, Ψ]
    ring
  have hc := condExp_clockWeight_mul_predictable j past hpast Q hQm Ψ hΨm hind hQi hWi
  have heq : (fun z : (ι → ℝ) × W =>
      (q (z.1 j) * ψ (past z)) * (r (z.1 j) * ψ (past z))) =ᵐ[clockSpatialMeasure ν]
      (fun z => Q (z.1 j) * Ψ (past z)) := by
    filter_upwards with z
    dsimp [Q, Ψ]
    ring
  filter_upwards [condExp_congr_ae heq, hc] with z hz hcz
  rw [hz, hcz]
  dsimp [Ψ]
  rw [show (∫ t, Q t ∂expMeasure (2 : ℝ)) = V from hqV]

/-! ## The literal two-residual-period observed carrier -/

/-- The first of the two future residual-gap coordinates. -/
def earlierClock : ↥(Finset.Iic 1) := ⟨0, by simp⟩

/-- The second future residual-gap coordinate. -/
def laterClock : ↥(Finset.Iic 1) := ⟨1, by simp⟩

lemma laterClock_ne_earlierClock : laterClock ≠ earlierClock := by
  intro h
  have hv := congrArg Subtype.val h
  norm_num [laterClock, earlierClock] at hv

/-- The current lattice state, before either future residual gap. -/
def currentLattice (w : ObservedWalkSegment 1) : Lattice := w earlierClock

/-- The initial prediction contains only the current spatial state. -/
def initialPast (z : ResidualGapSegment 1 × ObservedWalkSegment 1) : Lattice :=
  currentLattice z.2

/-- The completed first-period prediction: current state and first residual. -/
def firstPast (z : ResidualGapSegment 1 × ObservedWalkSegment 1) : ℝ × Lattice :=
  (z.1 earlierClock, currentLattice z.2)

/-- The completed second-period prediction: both residuals and current state. -/
def secondPast (z : ResidualGapSegment 1 × ObservedWalkSegment 1) :
    (ℝ × ℝ) × Lattice :=
  ((z.1 earlierClock, z.1 laterClock), currentLattice z.2)

/-- Full-gap first-period compensated innovation. -/
def firstFullInnovation (F₀ : Lattice → ℝ)
    (z : ResidualGapSegment 1 × ObservedWalkSegment 1) : ℝ :=
  rateTwoCenteredResidual (z.1 earlierClock) * F₀ (initialPast z)

/-- Full-gap second-period innovation; `F₁` sees exactly `firstPast`. -/
def secondFullInnovation (F₁ : (ℝ × Lattice) → ℝ)
    (z : ResidualGapSegment 1 × ObservedWalkSegment 1) : ℝ :=
  rateTwoCenteredResidual (z.1 laterClock) * F₁ (firstPast z)

/-- Second-period capped current-holding innovation. -/
def secondCappedInnovation (h : ℝ) (F₁ : (ℝ × Lattice) → ℝ)
    (z : ResidualGapSegment 1 × ObservedWalkSegment 1) : ℝ :=
  cappedHoldingInnovation h (z.1 laterClock) * F₁ (firstPast z)

/-- Second-period unfinished-overshoot innovation. -/
def secondUnfinishedInnovation (h : ℝ) (F₁ : (ℝ × Lattice) → ℝ)
    (z : ResidualGapSegment 1 × ObservedWalkSegment 1) : ℝ :=
  unfinishedLagInnovation h (z.1 laterClock) * F₁ (firstPast z)

lemma measurable_currentLattice : Measurable currentLattice := measurable_pi_apply earlierClock
lemma measurable_initialPast : Measurable initialPast :=
  measurable_currentLattice.comp measurable_snd
lemma measurable_firstPast : Measurable firstPast :=
  ((measurable_pi_apply earlierClock).comp measurable_fst).prodMk measurable_initialPast
lemma measurable_secondPast : Measurable secondPast :=
  (((measurable_pi_apply earlierClock).comp measurable_fst).prodMk
    ((measurable_pi_apply laterClock).comp measurable_fst)).prodMk measurable_initialPast

lemma measurable_firstFullInnovation (F₀ : Lattice → ℝ) :
    Measurable (firstFullInnovation F₀) := by
  exact (measurable_rateTwoCenteredResidual.comp
    ((measurable_pi_apply earlierClock).comp measurable_fst)).mul
    ((measurable_of_countable F₀).comp measurable_initialPast)

lemma measurable_secondFullInnovation (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁) :
    Measurable (secondFullInnovation F₁) := by
  exact (measurable_rateTwoCenteredResidual.comp
    ((measurable_pi_apply laterClock).comp measurable_fst)).mul
    (hF₁.comp measurable_firstPast)

lemma measurable_secondCappedInnovation (h : ℝ) (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁) :
    Measurable (secondCappedInnovation h F₁) := by
  exact ((measurable_cappedHoldingInnovation h).comp
    ((measurable_pi_apply laterClock).comp measurable_fst)).mul
    (hF₁.comp measurable_firstPast)

lemma measurable_secondUnfinishedInnovation (h : ℝ) (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁) :
    Measurable (secondUnfinishedInnovation h F₁) := by
  exact ((measurable_unfinishedLagInnovation h).comp
    ((measurable_pi_apply laterClock).comp measurable_fst)).mul
    (hF₁.comp measurable_firstPast)

lemma secondFullInnovation_eq_capped_add_unfinished (h : ℝ)
    (F₁ : (ℝ × Lattice) → ℝ) (z : ResidualGapSegment 1 × ObservedWalkSegment 1) :
    secondFullInnovation F₁ z = secondCappedInnovation h F₁ z +
      secondUnfinishedInnovation h F₁ z := by
  unfold secondFullInnovation secondCappedInnovation secondUnfinishedInnovation
  rw [← add_mul, ← rateTwoCenteredResidual_eq_capped_add_unfinished]

lemma indepFun_earlierClock_initialPast {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] :
    IndepFun (fun z : ResidualGapSegment 1 × ObservedWalkSegment 1 =>
      z.1 earlierClock) initialPast (clockSpatialMeasure ν) := by
  exact indepFun_clockSpatial_eval_spatial ν earlierClock currentLattice
    measurable_currentLattice

lemma indepFun_laterClock_firstPast {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] :
    IndepFun (fun z : ResidualGapSegment 1 × ObservedWalkSegment 1 =>
      z.1 laterClock) firstPast (clockSpatialMeasure ν) := by
  let Φ : (ℝ × ObservedWalkSegment 1) → (ℝ × Lattice) :=
    fun x => (x.1, currentLattice x.2)
  have hΦ : Measurable Φ := measurable_fst.prodMk
    (measurable_currentLattice.comp measurable_snd)
  exact indepFun_clockSpatial_eval_past ν earlierClock laterClock
    laterClock_ne_earlierClock Φ hΦ

lemma memLp_firstFullInnovation {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (F₀ : Lattice → ℝ) (B₀ : ℝ)
    (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀) :
    MemLp (firstFullInnovation F₀) 2 (clockSpatialMeasure ν) := by
  exact memLp_clockWeighted earlierClock initialPast measurable_initialPast
    rateTwoCenteredResidual memLp_rateTwoCenteredResidual F₀
    (measurable_of_countable F₀) B₀ hB₀

lemma memLp_secondFullInnovation {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁) (B₁ : ℝ)
    (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    MemLp (secondFullInnovation F₁) 2 (clockSpatialMeasure ν) := by
  exact memLp_clockWeighted laterClock firstPast measurable_firstPast
    rateTwoCenteredResidual memLp_rateTwoCenteredResidual F₁
    hF₁ B₁ hB₁

lemma memLp_secondCappedInnovation {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (h : ℝ) (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁) (B₁ : ℝ)
    (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    MemLp (secondCappedInnovation h F₁) 2 (clockSpatialMeasure ν) := by
  exact memLp_clockWeighted laterClock firstPast measurable_firstPast
    (cappedHoldingInnovation h) (memLp_cappedHoldingInnovation h) F₁
    hF₁ B₁ hB₁

lemma memLp_secondUnfinishedInnovation {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (h : ℝ) (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁) (B₁ : ℝ)
    (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    MemLp (secondUnfinishedInnovation h F₁) 2 (clockSpatialMeasure ν) := by
  exact memLp_clockWeighted laterClock firstPast measurable_firstPast
    (unfinishedLagInnovation h) (memLp_unfinishedLagInnovation h) F₁
    hF₁ B₁ hB₁

/-- Initial conditional mean of the first full-gap innovation. -/
theorem condExp_firstFullInnovation_initial {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (F₀ : Lattice → ℝ) (B₀ : ℝ)
    (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀) :
    (clockSpatialMeasure ν)[firstFullInnovation F₀ |
      MeasurableSpace.comap initialPast inferInstance] =ᵐ[clockSpatialMeasure ν] 0 := by
  exact condExp_clockInnovation_predictable earlierClock initialPast measurable_initialPast
    rateTwoCenteredResidual measurable_rateTwoCenteredResidual
    memLp_rateTwoCenteredResidual integral_rateTwoCenteredResidual F₀
    (measurable_of_countable F₀) B₀ hB₀ indepFun_earlierClock_initialPast

/-- Initial conditional bracket of the first full-gap innovation. -/
theorem condExp_firstFullInnovation_initial_sq {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (F₀ : Lattice → ℝ) (B₀ : ℝ)
    (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀) :
    (clockSpatialMeasure ν)[fun z => (firstFullInnovation F₀ z) ^ 2 |
      MeasurableSpace.comap initialPast inferInstance] =ᵐ[clockSpatialMeasure ν]
      fun z => (1 / 4 : ℝ) * (F₀ (initialPast z)) ^ 2 := by
  exact condExp_clockInnovation_predictable_sq earlierClock initialPast
    measurable_initialPast rateTwoCenteredResidual measurable_rateTwoCenteredResidual
    memLp_rateTwoCenteredResidual (1 / 4 : ℝ) integral_rateTwoCenteredResidual_sq F₀
    (measurable_of_countable F₀) B₀ hB₀ indepFun_earlierClock_initialPast

/-- Conditional mean of the predictable second-period innovation. -/
theorem condExp_secondFullInnovation_first {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁) (B₁ : ℝ)
    (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    (clockSpatialMeasure ν)[secondFullInnovation F₁ |
      MeasurableSpace.comap firstPast inferInstance] =ᵐ[clockSpatialMeasure ν] 0 := by
  exact condExp_clockInnovation_predictable laterClock firstPast measurable_firstPast
    rateTwoCenteredResidual measurable_rateTwoCenteredResidual
    memLp_rateTwoCenteredResidual integral_rateTwoCenteredResidual F₁
    hF₁ B₁ hB₁ indepFun_laterClock_firstPast

/-- Conditional mean of the second capped innovation on the first prefix. -/
theorem condExp_secondCappedInnovation_first {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 ≤ h) (F₁ : (ℝ × Lattice) → ℝ)
    (hF₁ : Measurable F₁) (B₁ : ℝ) (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    (clockSpatialMeasure ν)[secondCappedInnovation h F₁ |
      MeasurableSpace.comap firstPast inferInstance] =ᵐ[clockSpatialMeasure ν] 0 := by
  exact condExp_clockInnovation_predictable laterClock firstPast measurable_firstPast
    (cappedHoldingInnovation h) (measurable_cappedHoldingInnovation h)
    (memLp_cappedHoldingInnovation h) (integral_cappedHoldingInnovation hh) F₁
    hF₁ B₁ hB₁ indepFun_laterClock_firstPast

/-- Conditional mean of the second unfinished innovation on the first prefix. -/
theorem condExp_secondUnfinishedInnovation_first {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 ≤ h) (F₁ : (ℝ × Lattice) → ℝ)
    (hF₁ : Measurable F₁) (B₁ : ℝ) (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    (clockSpatialMeasure ν)[secondUnfinishedInnovation h F₁ |
      MeasurableSpace.comap firstPast inferInstance] =ᵐ[clockSpatialMeasure ν] 0 := by
  exact condExp_clockInnovation_predictable laterClock firstPast measurable_firstPast
    (unfinishedLagInnovation h) (measurable_unfinishedLagInnovation h)
    (memLp_unfinishedLagInnovation h) (integral_unfinishedLagInnovation hh) F₁
    hF₁ B₁ hB₁ indepFun_laterClock_firstPast

/-- Exact path-dependent bracket of the second full-gap innovation. -/
theorem condExp_secondFullInnovation_first_sq {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁) (B₁ : ℝ)
    (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    (clockSpatialMeasure ν)[fun z => (secondFullInnovation F₁ z) ^ 2 |
      MeasurableSpace.comap firstPast inferInstance] =ᵐ[clockSpatialMeasure ν]
      fun z => (1 / 4 : ℝ) * (F₁ (firstPast z)) ^ 2 := by
  exact condExp_clockInnovation_predictable_sq laterClock firstPast measurable_firstPast
    rateTwoCenteredResidual measurable_rateTwoCenteredResidual
    memLp_rateTwoCenteredResidual (1 / 4 : ℝ) integral_rateTwoCenteredResidual_sq F₁
    hF₁ B₁ hB₁ indepFun_laterClock_firstPast

/-- Exact capped second-period bracket on the completed first prefix. -/
theorem condExp_secondCappedInnovation_first_sq {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 ≤ h) (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁)
    (B₁ : ℝ) (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    (clockSpatialMeasure ν)[fun z => (secondCappedInnovation h F₁ z) ^ 2 |
      MeasurableSpace.comap firstPast inferInstance] =ᵐ[clockSpatialMeasure ν]
      fun z => cappedHoldingBracket h * (F₁ (firstPast z)) ^ 2 := by
  exact condExp_clockInnovation_predictable_sq laterClock firstPast measurable_firstPast
    (cappedHoldingInnovation h) (measurable_cappedHoldingInnovation h)
    (memLp_cappedHoldingInnovation h) (cappedHoldingBracket h)
    (integral_cappedHoldingInnovation_sq hh) F₁ hF₁
    B₁ hB₁ indepFun_laterClock_firstPast

/-- Exact unfinished second-period bracket on the completed first prefix. -/
theorem condExp_secondUnfinishedInnovation_first_sq {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 ≤ h) (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁)
    (B₁ : ℝ) (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    (clockSpatialMeasure ν)[fun z => (secondUnfinishedInnovation h F₁ z) ^ 2 |
      MeasurableSpace.comap firstPast inferInstance] =ᵐ[clockSpatialMeasure ν]
      fun z => unfinishedLagBracket h * (F₁ (firstPast z)) ^ 2 := by
  exact condExp_clockInnovation_predictable_sq laterClock firstPast measurable_firstPast
    (unfinishedLagInnovation h) (measurable_unfinishedLagInnovation h)
    (memLp_unfinishedLagInnovation h) (unfinishedLagBracket h)
    (integral_unfinishedLagInnovation_sq hh) F₁ hF₁
    B₁ hB₁ indepFun_laterClock_firstPast

/-- The capped/unfinished cross bracket survives in the second period. -/
theorem condExp_secondCapped_mul_unfinished_first {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 ≤ h) (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁)
    (B₁ : ℝ) (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    (clockSpatialMeasure ν)[fun z => secondCappedInnovation h F₁ z *
      secondUnfinishedInnovation h F₁ z |
      MeasurableSpace.comap firstPast inferInstance] =ᵐ[clockSpatialMeasure ν]
      fun z => cappedUnfinishedCrossBracket h * (F₁ (firstPast z)) ^ 2 := by
  exact condExp_clockInnovation_predictable_mul laterClock firstPast measurable_firstPast
    (cappedHoldingInnovation h) (unfinishedLagInnovation h)
    (measurable_cappedHoldingInnovation h) (measurable_unfinishedLagInnovation h)
    (memLp_cappedHoldingInnovation h) (memLp_unfinishedLagInnovation h)
    (cappedUnfinishedCrossBracket h) (integral_cappedInnovation_mul_unfinishedInnovation hh)
    F₁ hF₁ B₁ hB₁ indepFun_laterClock_firstPast

/-- Any centred later innovation is conditionally orthogonal to the completed
first innovation. The mixed first/later clock product is not assumed zero. -/
theorem condExp_firstFull_mul_laterInnovation_first {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (q : ℝ → ℝ) (hqm : Measurable q)
    (hq : MemLp q 2 (expMeasure (2 : ℝ)))
    (hq0 : ∫ r, q r ∂expMeasure (2 : ℝ) = 0)
    (F₀ : Lattice → ℝ) (B₀ : ℝ) (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀)
    (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁) (B₁ : ℝ) (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    (clockSpatialMeasure ν)[fun z => firstFullInnovation F₀ z *
      (q (z.1 laterClock) * F₁ (firstPast z)) |
      MeasurableSpace.comap firstPast inferInstance] =ᵐ[clockSpatialMeasure ν] 0 := by
  let Ψ : (ℝ × Lattice) → ℝ := fun p =>
    rateTwoCenteredResidual p.1 * F₀ p.2 * F₁ p
  have hΨ : Measurable Ψ := by
    exact ((measurable_rateTwoCenteredResidual.comp measurable_fst).mul
      ((measurable_of_countable F₀).comp measurable_snd)).mul hF₁
  have hfirst := memLp_firstFullInnovation (ν := ν) F₀ B₀ hB₀
  have hlater := memLp_clockWeighted (ν := ν) laterClock firstPast measurable_firstPast q hq F₁
    hF₁ B₁ hB₁
  have hqc : MemLp (fun z : ResidualGapSegment 1 × ObservedWalkSegment 1 =>
      q (z.1 laterClock)) 2 (clockSpatialMeasure ν) :=
    hq.comp_measurePreserving (measurePreserving_clockSpatial_eval ν laterClock)
  have hi : Integrable (fun z : ResidualGapSegment 1 × ObservedWalkSegment 1 =>
      q (z.1 laterClock) * Ψ (firstPast z)) (clockSpatialMeasure ν) := by
    apply Integrable.congr (hfirst.integrable_mul hlater)
    filter_upwards with z
    dsimp [Ψ, firstFullInnovation, firstPast, initialPast]
    ring
  have hc := condExp_clockWeight_mul_predictable laterClock firstPast measurable_firstPast
    q hqm Ψ hΨ indepFun_laterClock_firstPast
    (hqc.integrable (by norm_num)) hi
  have heq : (fun z : ResidualGapSegment 1 × ObservedWalkSegment 1 =>
      firstFullInnovation F₀ z * (q (z.1 laterClock) * F₁ (firstPast z))) =ᵐ[
      clockSpatialMeasure ν] (fun z => q (z.1 laterClock) * Ψ (firstPast z)) := by
    filter_upwards with z
    dsimp [Ψ, firstFullInnovation, firstPast, initialPast]
    ring
  filter_upwards [condExp_congr_ae heq, hc] with z hz hcz
  rw [hz, hcz, hq0, zero_mul]
  rfl

theorem condExp_firstFull_mul_secondFull_first {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (F₀ : Lattice → ℝ) (B₀ : ℝ)
    (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀) (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁) (B₁ : ℝ)
    (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    (clockSpatialMeasure ν)[fun z => firstFullInnovation F₀ z * secondFullInnovation F₁ z |
      MeasurableSpace.comap firstPast inferInstance] =ᵐ[clockSpatialMeasure ν] 0 := by
  exact condExp_firstFull_mul_laterInnovation_first rateTwoCenteredResidual
    measurable_rateTwoCenteredResidual memLp_rateTwoCenteredResidual
    integral_rateTwoCenteredResidual F₀ B₀ hB₀ F₁ hF₁ B₁ hB₁

/-- First/completed capped cross terms vanish on the first prefix. -/
theorem condExp_firstFull_mul_secondCapped_first {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 ≤ h)
    (F₀ : Lattice → ℝ) (B₀ : ℝ) (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀)
    (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁) (B₁ : ℝ)
    (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    (clockSpatialMeasure ν)[fun z => firstFullInnovation F₀ z * secondCappedInnovation h F₁ z |
      MeasurableSpace.comap firstPast inferInstance] =ᵐ[clockSpatialMeasure ν] 0 := by
  exact condExp_firstFull_mul_laterInnovation_first (cappedHoldingInnovation h)
    (measurable_cappedHoldingInnovation h) (memLp_cappedHoldingInnovation h)
    (integral_cappedHoldingInnovation hh) F₀ B₀ hB₀ F₁ hF₁ B₁ hB₁

/-- First/completed unfinished cross terms likewise vanish on the first prefix. -/
theorem condExp_firstFull_mul_secondUnfinished_first {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 ≤ h)
    (F₀ : Lattice → ℝ) (B₀ : ℝ) (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀)
    (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁) (B₁ : ℝ)
    (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    (clockSpatialMeasure ν)[fun z => firstFullInnovation F₀ z * secondUnfinishedInnovation h F₁ z |
      MeasurableSpace.comap firstPast inferInstance] =ᵐ[clockSpatialMeasure ν] 0 := by
  exact condExp_firstFull_mul_laterInnovation_first (unfinishedLagInnovation h)
    (measurable_unfinishedLagInnovation h) (memLp_unfinishedLagInnovation h)
    (integral_unfinishedLagInnovation hh) F₀ B₀ hB₀ F₁ hF₁ B₁ hB₁

/-! ## Natural two-period filtration, bracket, and compensated square -/

/-- Initial prediction sigma algebra: the current spatial state only. -/
@[instance_reducible] def observedInitialSigma : MeasurableSpace (ResidualGapSegment 1 × ObservedWalkSegment 1) :=
  MeasurableSpace.comap initialPast inferInstance

/-- First-completed prediction sigma algebra. -/
@[instance_reducible] def observedFirstSigma : MeasurableSpace (ResidualGapSegment 1 × ObservedWalkSegment 1) :=
  MeasurableSpace.comap firstPast inferInstance

/-- Second-completed prediction sigma algebra. -/
@[instance_reducible] def observedSecondSigma : MeasurableSpace (ResidualGapSegment 1 × ObservedWalkSegment 1) :=
  MeasurableSpace.comap secondPast inferInstance

lemma observedInitialSigma_le : observedInitialSigma ≤ (inferInstance :
    MeasurableSpace (ResidualGapSegment 1 × ObservedWalkSegment 1)) :=
  measurable_initialPast.comap_le

lemma observedFirstSigma_le : observedFirstSigma ≤ (inferInstance :
    MeasurableSpace (ResidualGapSegment 1 × ObservedWalkSegment 1)) :=
  measurable_firstPast.comap_le

lemma observedSecondSigma_le : observedSecondSigma ≤ (inferInstance :
    MeasurableSpace (ResidualGapSegment 1 × ObservedWalkSegment 1)) :=
  measurable_secondPast.comap_le

lemma observedInitialSigma_le_first : observedInitialSigma ≤ observedFirstSigma := by
  apply MeasurableSpace.comap_le_comap_of_eq_comp (f := firstPast) Prod.snd measurable_snd
  funext z
  rfl

lemma observedFirstSigma_le_second : observedFirstSigma ≤ observedSecondSigma := by
  let π : ((ℝ × ℝ) × Lattice) → (ℝ × Lattice) := fun p => (p.1.1, p.2)
  have hπ : Measurable π := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  apply MeasurableSpace.comap_le_comap_of_eq_comp (f := secondPast) π hπ
  funext z
  rfl

/-- The actual three-stage natural prefix tower, constant after the second
residual period. -/
@[instance_reducible] def observedTwoPeriodSigma (t : ℕ) :
    MeasurableSpace (ResidualGapSegment 1 × ObservedWalkSegment 1) :=
  if t = 0 then observedInitialSigma else if t = 1 then observedFirstSigma else observedSecondSigma

lemma monotone_observedTwoPeriodSigma : Monotone observedTwoPeriodSigma := by
  intro a b hab
  unfold observedTwoPeriodSigma
  by_cases ha0 : a = 0
  · subst a
    by_cases hb0 : b = 0
    · subst b
      exact le_rfl
    by_cases hb1 : b = 1
    · subst b
      simpa using observedInitialSigma_le_first
    simp only [if_neg hb0, if_neg hb1]
    exact observedInitialSigma_le_first.trans observedFirstSigma_le_second
  by_cases ha1 : a = 1
  · subst a
    have hb0 : b ≠ 0 := by omega
    by_cases hb1 : b = 1
    · subst b
      exact le_rfl
    simp only [if_neg hb0, if_neg hb1, if_neg (by omega : (1 : ℕ) ≠ 0)]
    exact observedFirstSigma_le_second
  have hb0 : b ≠ 0 := by omega
  have hb1 : b ≠ 1 := by omega
  simp only [if_neg ha0, if_neg ha1, if_neg hb0, if_neg hb1]
  exact le_rfl

/-- The two-period observed-prefix filtration. -/
def observedTwoPeriodFiltration : Filtration ℕ
    (inferInstance : MeasurableSpace (ResidualGapSegment 1 × ObservedWalkSegment 1)) where
  seq := observedTwoPeriodSigma
  mono' := monotone_observedTwoPeriodSigma
  le' t := by
    unfold observedTwoPeriodSigma
    split_ifs
    · exact observedInitialSigma_le
    · exact observedFirstSigma_le
    · exact observedSecondSigma_le

/-- First-period predictable bracket increment. -/
def firstFullBracket (F₀ : Lattice → ℝ)
    (z : ResidualGapSegment 1 × ObservedWalkSegment 1) : ℝ :=
  (1 / 4 : ℝ) * (F₀ (initialPast z)) ^ 2

/-- Second-period predictable bracket increment, measurable at `firstPast`. -/
def secondFullBracket (F₁ : (ℝ × Lattice) → ℝ)
    (z : ResidualGapSegment 1 × ObservedWalkSegment 1) : ℝ :=
  (1 / 4 : ℝ) * (F₁ (firstPast z)) ^ 2

/-- Split second-period bracket, retaining both mixed terms. -/
def secondCappedUnfinishedBracket (h : ℝ) (F₁ : (ℝ × Lattice) → ℝ)
    (z : ResidualGapSegment 1 × ObservedWalkSegment 1) : ℝ :=
  (cappedHoldingBracket h + unfinishedLagBracket h +
    2 * cappedUnfinishedCrossBracket h) * (F₁ (firstPast z)) ^ 2

/-- The genuinely two-period compensated partial sum. -/
def observedTwoPeriodProcess (F₀ : Lattice → ℝ) (F₁ : (ℝ × Lattice) → ℝ) (t : ℕ)
    (z : ResidualGapSegment 1 × ObservedWalkSegment 1) : ℝ :=
  if t = 0 then 0 else if t = 1 then firstFullInnovation F₀ z else
    firstFullInnovation F₀ z + secondFullInnovation F₁ z

/-- Predictable bracket of the two-period compensated partial sum. -/
def observedTwoPeriodBracket (F₀ : Lattice → ℝ) (F₁ : (ℝ × Lattice) → ℝ) (t : ℕ)
    (z : ResidualGapSegment 1 × ObservedWalkSegment 1) : ℝ :=
  if t = 0 then 0 else if t = 1 then firstFullBracket F₀ z else
    firstFullBracket F₀ z + secondFullBracket F₁ z

/-- Compensated square associated with the same path-dependent bracket. -/
def observedTwoPeriodCompensatedSquare (F₀ : Lattice → ℝ)
    (F₁ : (ℝ × Lattice) → ℝ) (t : ℕ)
    (z : ResidualGapSegment 1 × ObservedWalkSegment 1) : ℝ :=
  (observedTwoPeriodProcess F₀ F₁ t z) ^ 2 - observedTwoPeriodBracket F₀ F₁ t z

/-- A scalar normalization of the process; its bracket has the square factor. -/
def normalizedTwoPeriodProcess (a : ℝ) (F₀ : Lattice → ℝ)
    (F₁ : (ℝ × Lattice) → ℝ) (t : ℕ)
    (z : ResidualGapSegment 1 × ObservedWalkSegment 1) : ℝ :=
  a * observedTwoPeriodProcess F₀ F₁ t z

/-- Scalar-normalized predictable bracket with the correct square scaling. -/
def normalizedTwoPeriodBracket (a : ℝ) (F₀ : Lattice → ℝ)
    (F₁ : (ℝ × Lattice) → ℝ) (t : ℕ)
    (z : ResidualGapSegment 1 × ObservedWalkSegment 1) : ℝ :=
  a ^ 2 * observedTwoPeriodBracket F₀ F₁ t z

lemma secondCappedUnfinishedBracket_eq_full (h : ℝ) (F₁ : (ℝ × Lattice) → ℝ)
    (z : ResidualGapSegment 1 × ObservedWalkSegment 1) :
    secondCappedUnfinishedBracket h F₁ z = secondFullBracket F₁ z := by
  unfold secondCappedUnfinishedBracket secondFullBracket
  rw [capped_unfinished_bracket_add_cross]

lemma stronglyMeasurable_firstFull_first (F₀ : Lattice → ℝ) :
    StronglyMeasurable[observedFirstSigma] (firstFullInnovation F₀) := by
  apply StronglyMeasurable.mul
  · exact (measurable_rateTwoCenteredResidual.comp measurable_fst).stronglyMeasurable.comp_measurable
      (comap_measurable firstPast)
  · have h : StronglyMeasurable[observedInitialSigma] (fun z => F₀ (initialPast z)) :=
      (measurable_of_countable F₀).stronglyMeasurable.comp_measurable
        (comap_measurable initialPast)
    exact h.mono observedInitialSigma_le_first

lemma stronglyMeasurable_firstFull_second (F₀ : Lattice → ℝ) :
    StronglyMeasurable[observedSecondSigma] (firstFullInnovation F₀) :=
  (stronglyMeasurable_firstFull_first F₀).mono observedFirstSigma_le_second

lemma stronglyMeasurable_secondFull_first (F₁ : (ℝ × Lattice) → ℝ)
    (hF₁ : Measurable F₁) :
    StronglyMeasurable[observedFirstSigma]
      (fun z : ResidualGapSegment 1 × ObservedWalkSegment 1 => F₁ (firstPast z)) :=
  hF₁.stronglyMeasurable.comp_measurable (comap_measurable firstPast)

lemma stronglyMeasurable_secondFull_second (F₁ : (ℝ × Lattice) → ℝ)
    (hF₁ : Measurable F₁) :
    StronglyMeasurable[observedSecondSigma] (secondFullInnovation F₁) := by
  apply StronglyMeasurable.mul
  · exact (measurable_rateTwoCenteredResidual.comp
      (measurable_snd.comp measurable_fst)).stronglyMeasurable.comp_measurable
      (comap_measurable secondPast)
  · exact (stronglyMeasurable_secondFull_first F₁ hF₁).mono observedFirstSigma_le_second

lemma stronglyMeasurable_firstBracket_initial (F₀ : Lattice → ℝ) :
    StronglyMeasurable[observedInitialSigma] (firstFullBracket F₀) := by
  exact stronglyMeasurable_const.mul
    (((measurable_of_countable F₀).stronglyMeasurable.comp_measurable
      (comap_measurable initialPast)).pow 2)

lemma stronglyMeasurable_secondBracket_first (F₁ : (ℝ × Lattice) → ℝ)
    (hF₁ : Measurable F₁) :
    StronglyMeasurable[observedFirstSigma] (secondFullBracket F₁) := by
  exact stronglyMeasurable_const.mul
    ((stronglyMeasurable_secondFull_first F₁ hF₁).pow 2)

lemma adapted_observedTwoPeriodProcess (F₀ : Lattice → ℝ)
    (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁) :
    StronglyAdapted observedTwoPeriodFiltration (observedTwoPeriodProcess F₀ F₁) := by
  intro t
  change StronglyMeasurable[observedTwoPeriodSigma t] (observedTwoPeriodProcess F₀ F₁ t)
  by_cases h0 : t = 0
  · subst t
    exact stronglyMeasurable_const
  by_cases h1 : t = 1
  · subst t
    exact stronglyMeasurable_firstFull_first F₀
  unfold observedTwoPeriodProcess
  simp only [h0, h1, if_false]
  rw [show observedTwoPeriodSigma t = observedSecondSigma from by
    simp [observedTwoPeriodSigma, h0, h1]]
  exact (stronglyMeasurable_firstFull_second F₀).add
    (stronglyMeasurable_secondFull_second F₁ hF₁)

lemma adapted_observedTwoPeriodBracket (F₀ : Lattice → ℝ)
    (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁) :
    StronglyAdapted observedTwoPeriodFiltration (observedTwoPeriodBracket F₀ F₁) := by
  intro t
  change StronglyMeasurable[observedTwoPeriodSigma t] (observedTwoPeriodBracket F₀ F₁ t)
  by_cases h0 : t = 0
  · subst t
    exact stronglyMeasurable_const
  by_cases h1 : t = 1
  · subst t
    exact (stronglyMeasurable_firstBracket_initial F₀).mono observedInitialSigma_le_first
  unfold observedTwoPeriodBracket
  simp only [h0, h1, if_false]
  rw [show observedTwoPeriodSigma t = observedSecondSigma from by
    simp [observedTwoPeriodSigma, h0, h1]]
  exact ((stronglyMeasurable_firstBracket_initial F₀).mono
    (observedInitialSigma_le_first.trans observedFirstSigma_le_second)).add
      ((stronglyMeasurable_secondBracket_first F₁ hF₁).mono observedFirstSigma_le_second)

lemma integrable_sq_of_bound {Ω P : Type*} [MeasurableSpace Ω] [MeasurableSpace P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (past : Ω → P) (hpast : Measurable past)
    (ψ : P → ℝ) (hψ : Measurable ψ) (B : ℝ) (hB : ∀ p, ‖ψ p‖ ≤ B) :
    Integrable (fun z => (ψ (past z)) ^ 2) μ := by
  apply Integrable.of_bound ((hψ.comp hpast).pow_const 2).aestronglyMeasurable (B ^ 2)
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hB0 : 0 ≤ B := (norm_nonneg (ψ (past z))).trans (hB (past z))
  change (ψ (past z)) ^ 2 ≤ B ^ 2
  simpa only [Real.norm_eq_abs, sq_abs] using
    (sq_le_sq₀ (norm_nonneg (ψ (past z))) hB0).2 (hB (past z))

lemma integrable_firstFullBracket {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (F₀ : Lattice → ℝ) (B₀ : ℝ)
    (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀) : Integrable (firstFullBracket F₀) (clockSpatialMeasure ν) := by
  apply Integrable.const_mul
  exact integrable_sq_of_bound initialPast measurable_initialPast F₀
    (measurable_of_countable F₀) B₀ hB₀

lemma integrable_secondFullBracket {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁)
    (B₁ : ℝ) (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    Integrable (secondFullBracket F₁) (clockSpatialMeasure ν) := by
  apply Integrable.const_mul
  exact integrable_sq_of_bound firstPast measurable_firstPast F₁ hF₁ B₁ hB₁

lemma memLp_observedTwoPeriodProcess {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (F₀ : Lattice → ℝ) (F₁ : (ℝ × Lattice) → ℝ)
    (hF₁ : Measurable F₁) (B₀ B₁ : ℝ) (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀)
    (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) (t : ℕ) :
    MemLp (observedTwoPeriodProcess F₀ F₁ t) 2 (clockSpatialMeasure ν) := by
  unfold observedTwoPeriodProcess
  split_ifs with h0 h1
  · exact MemLp.zero
  · exact memLp_firstFullInnovation F₀ B₀ hB₀
  · exact (memLp_firstFullInnovation F₀ B₀ hB₀).add
      (memLp_secondFullInnovation F₁ hF₁ B₁ hB₁)

lemma integrable_observedTwoPeriodBracket {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (F₀ : Lattice → ℝ) (F₁ : (ℝ × Lattice) → ℝ)
    (hF₁ : Measurable F₁) (B₀ B₁ : ℝ) (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀)
    (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) (t : ℕ) :
    Integrable (observedTwoPeriodBracket F₀ F₁ t) (clockSpatialMeasure ν) := by
  unfold observedTwoPeriodBracket
  split_ifs with h0 h1
  · exact integrable_const _
  · exact integrable_firstFullBracket F₀ B₀ hB₀
  · exact (integrable_firstFullBracket F₀ B₀ hB₀).add
      (integrable_secondFullBracket F₁ hF₁ B₁ hB₁)

lemma integrable_observedTwoPeriodCompensatedSquare {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (F₀ : Lattice → ℝ) (F₁ : (ℝ × Lattice) → ℝ)
    (hF₁ : Measurable F₁) (B₀ B₁ : ℝ) (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀)
    (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) (t : ℕ) :
    Integrable (observedTwoPeriodCompensatedSquare F₀ F₁ t) (clockSpatialMeasure ν) := by
  exact (memLp_observedTwoPeriodProcess F₀ F₁ hF₁ B₀ B₁ hB₀ hB₁ t).integrable_sq.sub
    (integrable_observedTwoPeriodBracket F₀ F₁ hF₁ B₀ B₁ hB₀ hB₁ t)

/-- Normalized square minus normalized bracket. -/
def normalizedTwoPeriodCompensatedSquare (a : ℝ) (F₀ : Lattice → ℝ)
    (F₁ : (ℝ × Lattice) → ℝ) (t : ℕ)
    (z : ResidualGapSegment 1 × ObservedWalkSegment 1) : ℝ :=
  (normalizedTwoPeriodProcess a F₀ F₁ t z) ^ 2 - normalizedTwoPeriodBracket a F₀ F₁ t z

lemma normalizedTwoPeriodCompensatedSquare_eq (a : ℝ) (F₀ : Lattice → ℝ)
    (F₁ : (ℝ × Lattice) → ℝ) (t : ℕ)
    (z : ResidualGapSegment 1 × ObservedWalkSegment 1) :
    normalizedTwoPeriodCompensatedSquare a F₀ F₁ t z =
      a ^ 2 * observedTwoPeriodCompensatedSquare F₀ F₁ t z := by
  unfold normalizedTwoPeriodCompensatedSquare normalizedTwoPeriodProcess
    normalizedTwoPeriodBracket observedTwoPeriodCompensatedSquare
  ring

/-- First tower identity for the compensated process. -/
theorem condExp_observedTwoPeriodProcess_one_initial {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (F₀ : Lattice → ℝ) (B₀ : ℝ)
    (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀) (F₁ : (ℝ × Lattice) → ℝ) :
    (clockSpatialMeasure ν)[observedTwoPeriodProcess F₀ F₁ 1 |
      observedInitialSigma] =ᵐ[clockSpatialMeasure ν] 0 := by
  change (clockSpatialMeasure ν)[firstFullInnovation F₀ | observedInitialSigma] =ᵐ[
    clockSpatialMeasure ν] 0
  exact condExp_firstFullInnovation_initial (ν := ν) F₀ B₀ hB₀

/-- Second tower identity for the compensated process. -/
theorem condExp_observedTwoPeriodProcess_two_first {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (F₀ : Lattice → ℝ) (B₀ : ℝ)
    (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀) (F₁ : (ℝ × Lattice) → ℝ)
    (hF₁ : Measurable F₁) (B₁ : ℝ) (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    (clockSpatialMeasure ν)[observedTwoPeriodProcess F₀ F₁ 2 |
      observedFirstSigma] =ᵐ[clockSpatialMeasure ν] observedTwoPeriodProcess F₀ F₁ 1 := by
  have h0 := memLp_firstFullInnovation (ν := ν) F₀ B₀ hB₀
  have h1 := memLp_secondFullInnovation (ν := ν) F₁ hF₁ B₁ hB₁
  have hi0 := h0.integrable (by norm_num)
  have hi1 := h1.integrable (by norm_num)
  have hadd := condExp_add hi0 hi1 observedFirstSigma
  have hself := condExp_of_stronglyMeasurable observedFirstSigma_le
    (stronglyMeasurable_firstFull_first F₀) hi0
  have hzero := condExp_secondFullInnovation_first (ν := ν) F₁ hF₁ B₁ hB₁
  change (clockSpatialMeasure ν)[secondFullInnovation F₁ | observedFirstSigma] =ᵐ[
    clockSpatialMeasure ν] 0 at hzero
  change (clockSpatialMeasure ν)[fun z => firstFullInnovation F₀ z + secondFullInnovation F₁ z |
    observedFirstSigma] =ᵐ[clockSpatialMeasure ν] observedTwoPeriodProcess F₀ F₁ 1
  change (clockSpatialMeasure ν)[fun z => firstFullInnovation F₀ z + secondFullInnovation F₁ z |
    observedFirstSigma] =ᵐ[clockSpatialMeasure ν]
    fun z => (clockSpatialMeasure ν)[firstFullInnovation F₀ | observedFirstSigma] z +
      (clockSpatialMeasure ν)[secondFullInnovation F₁ | observedFirstSigma] z at hadd
  filter_upwards [hadd, hzero] with z hz hz0
  rw [hz, congrFun hself z, hz0]
  norm_num [observedTwoPeriodProcess]

/-- **Actual two-period martingale**, on the original arbitrary spatial law. -/
theorem martingale_observedTwoPeriodProcess {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (F₀ : Lattice → ℝ) (F₁ : (ℝ × Lattice) → ℝ)
    (hF₁ : Measurable F₁) (B₀ B₁ : ℝ) (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀)
    (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    Martingale (observedTwoPeriodProcess F₀ F₁) observedTwoPeriodFiltration
      (clockSpatialMeasure ν) := by
  apply martingale_nat (adapted_observedTwoPeriodProcess F₀ F₁ hF₁)
    (fun t => (memLp_observedTwoPeriodProcess F₀ F₁ hF₁ B₀ B₁ hB₀ hB₁ t).integrable
      (by norm_num))
  intro t
  by_cases h0 : t = 0
  · subst t
    exact (condExp_observedTwoPeriodProcess_one_initial F₀ B₀ hB₀ F₁).symm
  by_cases h1 : t = 1
  · subst t
    exact (condExp_observedTwoPeriodProcess_two_first F₀ B₀ hB₀ F₁ hF₁ B₁ hB₁).symm
  have heq : observedTwoPeriodProcess F₀ F₁ (t + 1) =ᵐ[clockSpatialMeasure ν]
      observedTwoPeriodProcess F₀ F₁ t := by
    filter_upwards with z
    simp [observedTwoPeriodProcess, h0, h1]
  change observedTwoPeriodProcess F₀ F₁ t =ᵐ[clockSpatialMeasure ν]
    (clockSpatialMeasure ν)[observedTwoPeriodProcess F₀ F₁ (t + 1) | observedTwoPeriodSigma t]
  have hself : (clockSpatialMeasure ν)[observedTwoPeriodProcess F₀ F₁ t |
      observedTwoPeriodSigma t] = observedTwoPeriodProcess F₀ F₁ t :=
    condExp_of_stronglyMeasurable (observedTwoPeriodFiltration.le t)
      (adapted_observedTwoPeriodProcess F₀ F₁ hF₁ t)
      ((memLp_observedTwoPeriodProcess F₀ F₁ hF₁ B₀ B₁ hB₀ hB₁ t).integrable (by norm_num))
  have hself' : (clockSpatialMeasure ν)[observedTwoPeriodProcess F₀ F₁ t |
      observedTwoPeriodSigma t] =ᵐ[clockSpatialMeasure ν] observedTwoPeriodProcess F₀ F₁ t :=
    ae_of_all _ (fun z => congrFun hself z)
  exact hself'.symm.trans (condExp_congr_ae heq).symm

/-- Initial conditional mean of the compensated square. -/
theorem condExp_observedTwoPeriodCompensatedSquare_one_initial
    {ν : Measure (ObservedWalkSegment 1)} [IsProbabilityMeasure ν]
    (F₀ : Lattice → ℝ) (B₀ : ℝ) (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀)
    (F₁ : (ℝ × Lattice) → ℝ) :
    (clockSpatialMeasure ν)[observedTwoPeriodCompensatedSquare F₀ F₁ 1 |
      observedInitialSigma] =ᵐ[clockSpatialMeasure ν] 0 := by
  have hsqi := (memLp_firstFullInnovation (ν := ν) F₀ B₀ hB₀).integrable_sq
  have hbi := integrable_firstFullBracket (ν := ν) F₀ B₀ hB₀
  have hsub := condExp_sub hsqi hbi observedInitialSigma
  have hself := condExp_of_stronglyMeasurable observedInitialSigma_le
    (stronglyMeasurable_firstBracket_initial F₀) hbi
  have hsquare := condExp_firstFullInnovation_initial_sq (ν := ν) F₀ B₀ hB₀
  change (clockSpatialMeasure ν)[fun z => (firstFullInnovation F₀ z) ^ 2 |
    observedInitialSigma] =ᵐ[clockSpatialMeasure ν] firstFullBracket F₀ at hsquare
  change (clockSpatialMeasure ν)[fun z => (firstFullInnovation F₀ z) ^ 2 - firstFullBracket F₀ z |
    observedInitialSigma] =ᵐ[clockSpatialMeasure ν] 0
  change (clockSpatialMeasure ν)[fun z => (firstFullInnovation F₀ z) ^ 2 - firstFullBracket F₀ z |
    observedInitialSigma] =ᵐ[clockSpatialMeasure ν]
    fun z => (clockSpatialMeasure ν)[fun z => (firstFullInnovation F₀ z) ^ 2 |
      observedInitialSigma] z - (clockSpatialMeasure ν)[firstFullBracket F₀ |
        observedInitialSigma] z at hsub
  filter_upwards [hsub, hsquare] with z hz hs
  rw [hz, congrFun hself z, hs]
  exact sub_self _

/-- Second-step compensated-square defect. Its expansion contains the actual
first/later product, whose conditional mean is zero by the preceding theorem. -/
theorem condExp_observedTwoPeriodCompensatedSquare_two_sub_one_first
    {ν : Measure (ObservedWalkSegment 1)} [IsProbabilityMeasure ν]
    (F₀ : Lattice → ℝ) (B₀ : ℝ) (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀)
    (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁) (B₁ : ℝ)
    (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    (clockSpatialMeasure ν)[fun z => observedTwoPeriodCompensatedSquare F₀ F₁ 2 z -
      observedTwoPeriodCompensatedSquare F₀ F₁ 1 z |
      observedFirstSigma] =ᵐ[clockSpatialMeasure ν] 0 := by
  have h0 := memLp_firstFullInnovation (ν := ν) F₀ B₀ hB₀
  have h1 := memLp_secondFullInnovation (ν := ν) F₁ hF₁ B₁ hB₁
  have hcrossi := h0.integrable_mul h1
  have hsqi := h1.integrable_sq
  have hbi := integrable_secondFullBracket (ν := ν) F₁ hF₁ B₁ hB₁
  have hsquare := condExp_secondFullInnovation_first_sq (ν := ν) F₁ hF₁ B₁ hB₁
  have hcross := condExp_firstFull_mul_secondFull_first (ν := ν) F₀ B₀ hB₀ F₁ hF₁ B₁ hB₁
  change (clockSpatialMeasure ν)[fun z => firstFullInnovation F₀ z * secondFullInnovation F₁ z |
    observedFirstSigma] =ᵐ[clockSpatialMeasure ν] 0 at hcross
  have hself := condExp_of_stronglyMeasurable observedFirstSigma_le
    (stronglyMeasurable_secondBracket_first F₁ hF₁) hbi
  have htwo : (clockSpatialMeasure ν)[fun z =>
      2 * (firstFullInnovation F₀ z * secondFullInnovation F₁ z) |
      observedFirstSigma] =ᵐ[clockSpatialMeasure ν] 0 := by
    have hc := condExp_smul (μ := clockSpatialMeasure ν) (2 : ℝ)
      (fun z : ResidualGapSegment 1 × ObservedWalkSegment 1 =>
        firstFullInnovation F₀ z * secondFullInnovation F₁ z) observedFirstSigma
    change (clockSpatialMeasure ν)[fun z =>
      2 * (firstFullInnovation F₀ z * secondFullInnovation F₁ z) |
      observedFirstSigma] =ᵐ[clockSpatialMeasure ν]
      fun z => 2 * (clockSpatialMeasure ν)[fun z => firstFullInnovation F₀ z *
        secondFullInnovation F₁ z | observedFirstSigma] z at hc
    filter_upwards [hc, hcross] with z hz hcz
    rw [hz, hcz]
    simp
  have hadd := condExp_add hsqi (hcrossi.const_mul 2) observedFirstSigma
  have hsub := condExp_sub (hsqi.add (hcrossi.const_mul 2)) hbi observedFirstSigma
  have heq : (fun z : ResidualGapSegment 1 × ObservedWalkSegment 1 =>
      observedTwoPeriodCompensatedSquare F₀ F₁ 2 z -
        observedTwoPeriodCompensatedSquare F₀ F₁ 1 z) =ᵐ[clockSpatialMeasure ν]
      fun z => (secondFullInnovation F₁ z) ^ 2 +
        2 * (firstFullInnovation F₀ z * secondFullInnovation F₁ z) - secondFullBracket F₁ z := by
    filter_upwards with z
    dsimp [observedTwoPeriodCompensatedSquare]
    norm_num [observedTwoPeriodProcess, observedTwoPeriodBracket]
    ring
  apply (condExp_congr_ae heq).trans
  change (clockSpatialMeasure ν)[fun z => (secondFullInnovation F₁ z) ^ 2 +
    2 * (firstFullInnovation F₀ z * secondFullInnovation F₁ z) - secondFullBracket F₁ z |
    observedFirstSigma] =ᵐ[clockSpatialMeasure ν]
    fun z => (clockSpatialMeasure ν)[fun z => (secondFullInnovation F₁ z) ^ 2 +
      2 * (firstFullInnovation F₀ z * secondFullInnovation F₁ z) | observedFirstSigma] z -
      (clockSpatialMeasure ν)[secondFullBracket F₁ | observedFirstSigma] z at hsub
  change (clockSpatialMeasure ν)[fun z => (secondFullInnovation F₁ z) ^ 2 +
    2 * (firstFullInnovation F₀ z * secondFullInnovation F₁ z) | observedFirstSigma] =ᵐ[
      clockSpatialMeasure ν] fun z => (clockSpatialMeasure ν)[
        fun z => (secondFullInnovation F₁ z) ^ 2 | observedFirstSigma] z +
        (clockSpatialMeasure ν)[fun z => 2 * (firstFullInnovation F₀ z *
          secondFullInnovation F₁ z) | observedFirstSigma] z at hadd
  change (clockSpatialMeasure ν)[fun z => (secondFullInnovation F₁ z) ^ 2 |
    observedFirstSigma] =ᵐ[clockSpatialMeasure ν] secondFullBracket F₁ at hsquare
  filter_upwards [hsub, hadd, htwo, hsquare] with z hz ha ht hs
  rw [hz, ha, ht, congrFun hself z, hs]
  ring

/-- **Compensated square for the actual path-dependent two-period bracket.** -/
theorem martingale_observedTwoPeriodCompensatedSquare
    {ν : Measure (ObservedWalkSegment 1)} [IsProbabilityMeasure ν]
    (F₀ : Lattice → ℝ) (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁)
    (B₀ B₁ : ℝ) (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀) (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    Martingale (observedTwoPeriodCompensatedSquare F₀ F₁) observedTwoPeriodFiltration
      (clockSpatialMeasure ν) := by
  apply martingale_of_condExp_sub_eq_zero_nat
  · intro t
    exact ((adapted_observedTwoPeriodProcess F₀ F₁ hF₁ t).pow 2).sub
      (adapted_observedTwoPeriodBracket F₀ F₁ hF₁ t)
  · exact integrable_observedTwoPeriodCompensatedSquare F₀ F₁ hF₁ B₀ B₁ hB₀ hB₁
  intro t
  by_cases h0 : t = 0
  · subst t
    have h := condExp_observedTwoPeriodCompensatedSquare_one_initial (ν := ν) F₀ B₀ hB₀ F₁
    change (clockSpatialMeasure ν)[fun z => observedTwoPeriodCompensatedSquare F₀ F₁ 1 z -
      observedTwoPeriodCompensatedSquare F₀ F₁ 0 z | observedInitialSigma] =ᵐ[
        clockSpatialMeasure ν] 0
    have heq : (fun z : ResidualGapSegment 1 × ObservedWalkSegment 1 =>
        observedTwoPeriodCompensatedSquare F₀ F₁ 1 z -
          observedTwoPeriodCompensatedSquare F₀ F₁ 0 z) =ᵐ[clockSpatialMeasure ν]
        observedTwoPeriodCompensatedSquare F₀ F₁ 1 := by
      filter_upwards with z
      norm_num [observedTwoPeriodCompensatedSquare, observedTwoPeriodProcess,
        observedTwoPeriodBracket]
    exact (condExp_congr_ae heq).trans h
  by_cases h1 : t = 1
  · subst t
    change (clockSpatialMeasure ν)[fun z => observedTwoPeriodCompensatedSquare F₀ F₁ 2 z -
      observedTwoPeriodCompensatedSquare F₀ F₁ 1 z | observedFirstSigma] =ᵐ[
        clockSpatialMeasure ν] 0
    exact condExp_observedTwoPeriodCompensatedSquare_two_sub_one_first
      (ν := ν) F₀ B₀ hB₀ F₁ hF₁ B₁ hB₁
  have heq : (fun z : ResidualGapSegment 1 × ObservedWalkSegment 1 =>
      observedTwoPeriodCompensatedSquare F₀ F₁ (t + 1) z -
        observedTwoPeriodCompensatedSquare F₀ F₁ t z) =ᵐ[clockSpatialMeasure ν] 0 := by
    filter_upwards with z
    simp [observedTwoPeriodCompensatedSquare, observedTwoPeriodProcess,
      observedTwoPeriodBracket, h0, h1]
  exact (condExp_congr_ae heq).trans (by simp)

/-- Correct scalar normalization of the two-period martingale. -/
theorem martingale_normalizedTwoPeriodProcess {ν : Measure (ObservedWalkSegment 1)}
    [IsProbabilityMeasure ν] (a : ℝ) (F₀ : Lattice → ℝ)
    (F₁ : (ℝ × Lattice) → ℝ) (hF₁ : Measurable F₁) (B₀ B₁ : ℝ)
    (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀) (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    Martingale (normalizedTwoPeriodProcess a F₀ F₁) observedTwoPeriodFiltration
      (clockSpatialMeasure ν) := by
  change Martingale (a • observedTwoPeriodProcess F₀ F₁) observedTwoPeriodFiltration
    (clockSpatialMeasure ν)
  exact (martingale_observedTwoPeriodProcess F₀ F₁ hF₁ B₀ B₁ hB₀ hB₁).smul a

/-- Correct scalar normalization of the compensated square and bracket. -/
theorem martingale_normalizedTwoPeriodCompensatedSquare
    {ν : Measure (ObservedWalkSegment 1)} [IsProbabilityMeasure ν]
    (a : ℝ) (F₀ : Lattice → ℝ) (F₁ : (ℝ × Lattice) → ℝ)
    (hF₁ : Measurable F₁) (B₀ B₁ : ℝ) (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀)
    (hB₁ : ∀ p, ‖F₁ p‖ ≤ B₁) :
    Martingale (normalizedTwoPeriodCompensatedSquare a F₀ F₁)
      observedTwoPeriodFiltration (clockSpatialMeasure ν) := by
  have h := (martingale_observedTwoPeriodCompensatedSquare (ν := ν) F₀ F₁ hF₁
    B₀ B₁ hB₀ hB₁).smul (a ^ 2)
  apply h.congr
  · intro t
    exact (stronglyMeasurable_const.mul
      (adapted_observedTwoPeriodProcess F₀ F₁ hF₁ t) |>.pow 2).sub
      (stronglyMeasurable_const.mul (adapted_observedTwoPeriodBracket F₀ F₁ hF₁ t))
  · intro t
    filter_upwards with z
    exact (normalizedTwoPeriodCompensatedSquare_eq a F₀ F₁ t z).symm.trans (by rfl)

/-! ## Direct actual-kernel corollaries -/

/-- The normalized process martingale evaluated on the original
prefix-conditioned finite observed clock/choice kernel. -/
theorem martingale_normalizedTwoPeriodProcess_observedFiniteKernel
    (ω : Environment) (start : Lattice) (a : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (scale : ℝ) (F₀ : Lattice → ℝ) (F₁ : (ℝ × Lattice) → ℝ)
    (hF₁ : Measurable F₁) (B₀ B₁ : ℝ) (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀)
    (hB₁ : ∀ q, ‖F₁ q‖ ≤ B₁) :
    Martingale (normalizedTwoPeriodProcess scale F₀ F₁) observedTwoPeriodFiltration
      (observedFiniteKernel ω start a 1 p) := by
  let ν := (Kernel.partialTraj (X := fun _ : ℕ => Choice)
    (nextChoiceKernel ω start) a (a + 1) p.2).map (observedWalkSegmentOfPrefix start a 1)
  let _ : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start a 1).aemeasurable
  rw [observedFiniteKernel_apply]
  exact martingale_normalizedTwoPeriodProcess (ν := ν) scale F₀ F₁ hF₁ B₀ B₁ hB₀ hB₁

/-- The normalized compensated square on the same actual history-conditioned
kernel. This is not an assertion about the unprojected continuous-time path. -/
theorem martingale_normalizedTwoPeriodCompensatedSquare_observedFiniteKernel
    (ω : Environment) (start : Lattice) (a : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (scale : ℝ) (F₀ : Lattice → ℝ) (F₁ : (ℝ × Lattice) → ℝ)
    (hF₁ : Measurable F₁) (B₀ B₁ : ℝ) (hB₀ : ∀ x, ‖F₀ x‖ ≤ B₀)
    (hB₁ : ∀ q, ‖F₁ q‖ ≤ B₁) :
    Martingale (normalizedTwoPeriodCompensatedSquare scale F₀ F₁)
      observedTwoPeriodFiltration (observedFiniteKernel ω start a 1 p) := by
  let ν := (Kernel.partialTraj (X := fun _ : ℕ => Choice)
    (nextChoiceKernel ω start) a (a + 1) p.2).map (observedWalkSegmentOfPrefix start a 1)
  let _ : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start a 1).aemeasurable
  rw [observedFiniteKernel_apply]
  exact martingale_normalizedTwoPeriodCompensatedSquare (ν := ν)
    scale F₀ F₁ hF₁ B₀ B₁ hB₀ hB₁

#check @rateTwoExpProbability
#print axioms rateTwoExpProbability
#check @clockSpatialMeasure_isProbability
#print axioms clockSpatialMeasure_isProbability

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableTwoPeriod
