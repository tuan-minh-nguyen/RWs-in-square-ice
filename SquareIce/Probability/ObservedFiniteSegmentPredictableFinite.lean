/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedFiniteSegmentPredictableTwoPeriod
import SquareIce.Probability.FiniteGridCompensatedSquare

set_option pp.fullNames true
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-!
# Predictable finite observed-arrival families

This file extends the two-residual-period construction to an arbitrary finite
observed segment. Before residual gap `i`, the coefficient sees every earlier
residual gap and every realized lattice state through offset `i`. Thus it can
use the spatial choice completed at arrival `i`, but not the subsequent choice.
The spatial law remains arbitrary and history-dependent.

No spatial independence, optional stopping, continuous-time common process,
normalized limit, tightness, or FCLT is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableFinite

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Moments
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableTwoPeriod
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableCandidate
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableConvergence
open SquareIce.PoissonRestart

local instance rateTwoExpProbability : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

local instance observedClockSpatialProbability {ι W : Type*} [Fintype ι]
    [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (clockSpatialMeasure (ι := ι) ν) :=
  clockSpatialMeasure_isProbability ν

/-- Fresh clock coordinates are independent of a finite family of other clock
coordinates and an arbitrary auxiliary spatial observation. -/
theorem indepFun_clockSpatial_eval_clockFamily {ι W P : Type*} [Fintype ι]
    [MeasurableSpace W] [MeasurableSpace P] (ν : Measure W) [IsProbabilityMeasure ν]
    (j : ι) (S : Finset ι) (hjS : j ∉ S) (Φ : ((i : S) → ℝ) × W → P)
    (hΦ : Measurable Φ) :
    IndepFun (fun z : (ι → ℝ) × W => z.1 j)
      (fun z => Φ ((fun i : S => z.1 i), z.2)) (clockSpatialMeasure ν) := by
  let π : Measure (ι → ℝ) := Measure.pi fun _ : ι => expMeasure (2 : ℝ)
  let E : Measure ℝ := expMeasure (2 : ℝ)
  let PS : Measure ((i : S) → ℝ) := Measure.pi fun _ : S => expMeasure (2 : ℝ)
  let J : (ι → ℝ) → ℝ := fun g => g j
  let R : (ι → ℝ) → ((i : S) → ℝ) := fun g i => g i
  have hc : iIndepFun (fun k (g : ι → ℝ) => g k) π :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hd : Disjoint ({j} : Finset ι) S := by
    simpa [Finset.disjoint_left] using hjS
  have hp0 : IndepFun (fun g (i : ({j} : Finset ι)) => g i)
      (fun g (i : S) => g i) π :=
    hc.indepFun_finset {j} S hd (fun i => measurable_pi_apply i)
  have hp : IndepFun J R π := by
    simpa only [J, R, Function.comp_def, id_eq] using hp0.comp
      (measurable_pi_apply (⟨j, Finset.mem_singleton_self j⟩ : ({j} : Finset ι)))
      measurable_id
  have hLπ : π.map J = E := (measurePreserving_eval
    (fun _ : ι => expMeasure (2 : ℝ)) j).map_eq
  have hRπ : π.map R = PS := by
    have hcS : iIndepFun (fun (i : S) (g : ι → ℝ) => g i) π :=
      hc.precomp (g := fun i : S => i.1) (fun _ _ h => Subtype.ext h)
    exact (hcS.hasLaw_pi (fun (i : S) => ⟨(measurable_pi_apply i.1).aemeasurable,
      (measurePreserving_eval (fun _ : ι => expMeasure (2 : ℝ)) i.1).map_eq⟩)).map_eq
  have hpair : π.map (fun g => (J g, R g)) = E.prod PS := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map
      (f := J) (g := R) (μ := π)
      ((measurable_pi_apply j).aemeasurable)
      (measurable_pi_lambda _ (fun i : S => measurable_pi_apply i.1)).aemeasurable).1 hp,
      hLπ, hRπ]
  have hr : (clockSpatialMeasure ν).map (fun z => ((J z.1, R z.1), z.2)) =
      (E.prod PS).prod ν := by
    change (π.prod ν).map (Prod.map (fun g => (J g, R g)) id) = _
    rw [← Measure.map_prod_map π ν (by fun_prop) measurable_id, hpair]
    simp only [Measure.map_id]
  have hq : (clockSpatialMeasure ν).map (fun z => (J z.1, (R z.1, z.2))) =
      E.prod (PS.prod ν) := by
    calc
      (clockSpatialMeasure ν).map (fun z => (J z.1, (R z.1, z.2))) =
          ((clockSpatialMeasure ν).map (fun z => ((J z.1, R z.1), z.2))).map
            MeasurableEquiv.prodAssoc := by
        rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable (by fun_prop)]
        rfl
      _ = E.prod (PS.prod ν) := by rw [hr, Measure.prodAssoc_prod]
  have hL : (clockSpatialMeasure ν).map (fun z : (ι → ℝ) × W => z.1 j) = E :=
    (measurePreserving_clockSpatial_eval ν j).map_eq
  have hX : (clockSpatialMeasure ν).map (fun z : (ι → ℝ) × W => (R z.1, z.2)) =
      PS.prod ν := by
    change (π.prod ν).map (Prod.map R id) = _
    rw [← Measure.map_prod_map π ν (by fun_prop) measurable_id, hRπ, Measure.map_id]
  have hbase : IndepFun (fun z : (ι → ℝ) × W => J z.1)
      (fun z : (ι → ℝ) × W => (R z.1, z.2)) (clockSpatialMeasure ν) := by
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (f := fun z : (ι → ℝ) × W => J z.1)
      (g := fun z : (ι → ℝ) × W => (R z.1, z.2))
      (μ := clockSpatialMeasure ν)
      ((measurable_pi_apply j).comp measurable_fst).aemeasurable
      (((measurable_pi_lambda _ (fun i : S => measurable_pi_apply i.1)).comp
        measurable_fst).prodMk measurable_snd).aemeasurable).2
      (hq.trans (congrArg₂ Measure.prod hL.symm hX.symm))
  simpa only [J, R, Function.comp_def, id_eq] using hbase.comp measurable_id hΦ

/-- Residual coordinates strictly before time `t` in an observed segment with
last offset `n`. -/
abbrev ObservedClockPrefix (n t : ℕ) := {j : ↥(Finset.Iic n) // j.1 < t}

/-- Realized lattice states through time `t` in the same observed segment. -/
abbrev ObservedStatePrefix (n t : ℕ) := {j : ↥(Finset.Iic n) // j.1 ≤ t}

/-- The completed clock/spatial prefix at time `t`. In particular, time zero
contains the current state and no future residual gap. -/
abbrev ObservedPrefix (n t : ℕ) :=
  ((ObservedClockPrefix n t) → ℝ) × ((ObservedStatePrefix n t) → Lattice)

/-- Projection of the actual finite observed segment to its completed prefix. -/
def observedPrefix {n : ℕ} (t : ℕ)
    (z : ResidualGapSegment n × ObservedWalkSegment n) : ObservedPrefix n t :=
  (fun j => z.1 j.1, fun j => z.2 j.1)

lemma measurable_observedPrefix {n : ℕ} (t : ℕ) :
    Measurable (observedPrefix (n := n) t) := by
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ (fun j =>
      (measurable_pi_apply j.1).comp measurable_fst)
  · exact measurable_pi_lambda _ (fun j =>
      (measurable_pi_apply j.1).comp measurable_snd)

/-- Restrict a later completed prefix to an earlier one. -/
def observedPrefixRestrict {n : ℕ} {s t : ℕ} (hst : s ≤ t) :
    ObservedPrefix n t → ObservedPrefix n s :=
  fun p => (fun j => p.1 ⟨j.1, lt_of_lt_of_le j.2 hst⟩,
    fun j => p.2 ⟨j.1, le_trans j.2 hst⟩)

lemma measurable_observedPrefixRestrict {n : ℕ} {s t : ℕ} (hst : s ≤ t) :
    Measurable (observedPrefixRestrict (n := n) hst) := by
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ (fun j => measurable_pi_apply
      (⟨j.1, lt_of_lt_of_le j.2 hst⟩ : ObservedClockPrefix n t) |>.comp measurable_fst)
  · exact measurable_pi_lambda _ (fun j => measurable_pi_apply
      (⟨j.1, le_trans j.2 hst⟩ : ObservedStatePrefix n t) |>.comp measurable_snd)

lemma observedPrefixRestrict_comp {n : ℕ} {s t : ℕ} (hst : s ≤ t) :
    observedPrefixRestrict (n := n) hst ∘ observedPrefix t = observedPrefix s := by
  rfl

/-- A family of bounded predictable coefficients. Its `i`-th member sees the
actual states through `i`, including the choice completed at arrival `i`. -/
abbrev ObservedCoefficientFamily (n : ℕ) :=
  (i : ↥(Finset.Iic n)) → ObservedPrefix n i.1 → ℝ

/-- One compensated residual innovation with its genuinely spatial/historical
predictable coefficient. -/
def observedFiniteInnovation {n : ℕ} (F : ObservedCoefficientFamily n)
    (i : ↥(Finset.Iic n)) (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ :=
  rateTwoCenteredResidual (z.1 i) * F i (observedPrefix i.1 z)

/-- The explicit predictable bracket increment. -/
def observedFiniteBracketIncrement {n : ℕ} (F : ObservedCoefficientFamily n)
    (i : ↥(Finset.Iic n)) (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ :=
  (1 / 4 : ℝ) * (F i (observedPrefix i.1 z)) ^ 2

lemma measurable_observedFiniteInnovation {n : ℕ} (F : ObservedCoefficientFamily n)
    (hF : ∀ i, Measurable (F i)) (i : ↥(Finset.Iic n)) :
    Measurable (observedFiniteInnovation F i) := by
  exact (measurable_rateTwoCenteredResidual.comp
    ((measurable_pi_apply i).comp measurable_fst)).mul
    ((hF i).comp (measurable_observedPrefix i.1))

lemma measurable_observedFiniteBracketIncrement {n : ℕ}
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (i : ↥(Finset.Iic n)) : Measurable (observedFiniteBracketIncrement F i) := by
  exact measurable_const.mul (((hF i).comp (measurable_observedPrefix i.1)).pow_const 2)

/-- A fresh residual gap is independent of the entire actual completed
clock/spatial prefix, not merely of one earlier clock coordinate. -/
lemma indepFun_clockSpatial_observedPrefix {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (i : ↥(Finset.Iic n)) :
    IndepFun (fun z : ResidualGapSegment n × ObservedWalkSegment n => z.1 i)
      (observedPrefix i.1) (clockSpatialMeasure ν) := by
  let S : Finset (↥(Finset.Iic n)) := Finset.univ.filter (fun j => j.1 < i.1)
  let Φ : ((j : S) → ℝ) × ObservedWalkSegment n → ObservedPrefix n i.1 := fun x =>
    (fun j => x.1 ⟨j.1, by simpa [S] using j.2⟩, fun j => x.2 j.1)
  have hΦ : Measurable Φ := by
    apply Measurable.prodMk
    · exact measurable_pi_lambda _ (fun j =>
        (measurable_pi_apply (⟨j.1, by simpa [S] using j.2⟩ : S)).comp measurable_fst)
    · exact measurable_pi_lambda _ (fun j =>
        (measurable_pi_apply j.1).comp measurable_snd)
  have hiS : i ∉ S := by simp [S]
  change IndepFun (fun z : ResidualGapSegment n × ObservedWalkSegment n => z.1 i)
    (fun z => (fun j : ObservedClockPrefix n i.1 => z.1 j.1,
      fun j : ObservedStatePrefix n i.1 => z.2 j.1)) (clockSpatialMeasure ν)
  simpa only [Φ, Function.comp_def] using
    (indepFun_clockSpatial_eval_clockFamily ν i S hiS Φ hΦ)

/-- A natural-index wrapper, zero outside the actual `0,…,n` segment, used to
make the arbitrary finite successor identities explicit. -/
def observedFiniteInnovationAt {n : ℕ} (F : ObservedCoefficientFamily n) (i : ℕ)
    (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ :=
  if h : i < n + 1 then observedFiniteInnovation F
    ⟨i, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (by simpa using h))⟩ z else 0

/-- Natural-index wrapper of the explicit bracket increment. -/
def observedFiniteBracketIncrementAt {n : ℕ} (F : ObservedCoefficientFamily n) (i : ℕ)
    (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ :=
  if h : i < n + 1 then observedFiniteBracketIncrement F
    ⟨i, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (by simpa using h))⟩ z else 0

/-- The arbitrary finite compensated observed-arrival process. Natural-index
innovations vanish after the actual segment, so the sum saturates at `n+1`. -/
def observedFiniteProcess {n : ℕ} (F : ObservedCoefficientFamily n) (t : ℕ)
    (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ :=
  ∑ i ∈ Finset.range t, observedFiniteInnovationAt F i z

/-- Its explicit path-dependent predictable bracket, vanishing after the same
actual finite segment. -/
def observedFiniteBracket {n : ℕ} (F : ObservedCoefficientFamily n) (t : ℕ)
    (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ :=
  ∑ i ∈ Finset.range t, observedFiniteBracketIncrementAt F i z

/-- Square minus the explicit finite bracket. -/
def observedFiniteCompensatedSquare {n : ℕ} (F : ObservedCoefficientFamily n) (t : ℕ)
    (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ :=
  (observedFiniteProcess F t z) ^ 2 - observedFiniteBracket F t z

/-- Real-amplitude normalization of the finite process. -/
def normalizedObservedFiniteProcess {n : ℕ} (a : ℝ) (F : ObservedCoefficientFamily n)
    (t : ℕ) (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ :=
  a * observedFiniteProcess F t z

/-- The matching inverse-square bracket normalization. -/
def normalizedObservedFiniteBracket {n : ℕ} (a : ℝ) (F : ObservedCoefficientFamily n)
    (t : ℕ) (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ :=
  a ^ 2 * observedFiniteBracket F t z

/-- Normalized square minus normalized bracket. -/
def normalizedObservedFiniteCompensatedSquare {n : ℕ} (a : ℝ)
    (F : ObservedCoefficientFamily n) (t : ℕ)
    (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ :=
  (normalizedObservedFiniteProcess a F t z) ^ 2 - normalizedObservedFiniteBracket a F t z

lemma normalizedObservedFiniteCompensatedSquare_eq {n : ℕ} (a : ℝ)
    (F : ObservedCoefficientFamily n) (t : ℕ)
    (z : ResidualGapSegment n × ObservedWalkSegment n) :
    normalizedObservedFiniteCompensatedSquare a F t z =
      a ^ 2 * observedFiniteCompensatedSquare F t z := by
  unfold normalizedObservedFiniteCompensatedSquare normalizedObservedFiniteProcess
    normalizedObservedFiniteBracket observedFiniteCompensatedSquare
  ring

lemma observedFiniteInnovationAt_of_lt {n : ℕ} (F : ObservedCoefficientFamily n)
    {i : ℕ} (hi : i < n + 1) :
    observedFiniteInnovationAt F i = observedFiniteInnovation F
      ⟨i, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (by simpa using hi))⟩ := by
  funext z
  simp [observedFiniteInnovationAt, hi]

lemma observedFiniteBracketIncrementAt_of_lt {n : ℕ} (F : ObservedCoefficientFamily n)
    {i : ℕ} (hi : i < n + 1) :
    observedFiniteBracketIncrementAt F i = observedFiniteBracketIncrement F
      ⟨i, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (by simpa using hi))⟩ := by
  funext z
  simp [observedFiniteBracketIncrementAt, hi]

/-- The completed-prefix sigma algebra at an arbitrary arrival index. -/
@[instance_reducible] def observedFiniteSigma (n t : ℕ) :
    MeasurableSpace (ResidualGapSegment n × ObservedWalkSegment n) :=
  MeasurableSpace.comap (observedPrefix t) inferInstance

lemma observedFiniteSigma_le (n t : ℕ) : observedFiniteSigma n t ≤ (inferInstance :
    MeasurableSpace (ResidualGapSegment n × ObservedWalkSegment n)) :=
  (measurable_observedPrefix t).comap_le

lemma observedFiniteSigma_mono {n : ℕ} {s t : ℕ} (hst : s ≤ t) :
    observedFiniteSigma n s ≤ observedFiniteSigma n t := by
  apply MeasurableSpace.comap_le_comap_of_eq_comp (f := observedPrefix t)
    (observedPrefixRestrict hst) (measurable_observedPrefixRestrict hst)
  exact observedPrefixRestrict_comp hst

/-- The natural finite observed-arrival filtration. -/
def observedFiniteFiltration (n : ℕ) : Filtration ℕ
    (inferInstance : MeasurableSpace (ResidualGapSegment n × ObservedWalkSegment n)) where
  seq := observedFiniteSigma n
  mono' _ _ h := observedFiniteSigma_mono h
  le' := observedFiniteSigma_le n

lemma stronglyMeasurable_observedFiniteCoefficient_of_le {n : ℕ}
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (i : ↥(Finset.Iic n)) {t : ℕ} (hit : i.1 ≤ t) :
    StronglyMeasurable[observedFiniteSigma n t]
      (fun z => F i (observedPrefix i.1 z)) := by
  have hm : Measurable (fun p : ObservedPrefix n t =>
      F i (observedPrefixRestrict hit p)) :=
    (hF i).comp (measurable_observedPrefixRestrict hit)
  exact hm.stronglyMeasurable.comp_measurable (comap_measurable (observedPrefix t))

lemma stronglyMeasurable_observedFiniteInnovation_of_lt {n : ℕ}
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (i : ↥(Finset.Iic n)) {t : ℕ} (hit : i.1 < t) :
    StronglyMeasurable[observedFiniteSigma n t] (observedFiniteInnovation F i) := by
  apply StronglyMeasurable.mul
  · let j : ObservedClockPrefix n t := ⟨i, hit⟩
    have hm : Measurable (fun p : ObservedPrefix n t =>
        rateTwoCenteredResidual (p.1 j)) :=
      measurable_rateTwoCenteredResidual.comp ((measurable_pi_apply j).comp measurable_fst)
    exact hm.stronglyMeasurable.comp_measurable (comap_measurable (observedPrefix t))
  · exact stronglyMeasurable_observedFiniteCoefficient_of_le F hF i (Nat.le_of_lt hit)

lemma stronglyMeasurable_observedFiniteBracketIncrement_of_lt {n : ℕ}
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (i : ↥(Finset.Iic n)) {t : ℕ} (hit : i.1 < t) :
    StronglyMeasurable[observedFiniteSigma n t] (observedFiniteBracketIncrement F i) := by
  exact stronglyMeasurable_const.mul
    ((stronglyMeasurable_observedFiniteCoefficient_of_le F hF i (Nat.le_of_lt hit)).pow 2)

lemma memLp_observedFiniteInnovation {n : ℕ} {ν : Measure (ObservedWalkSegment n)}
    [IsProbabilityMeasure ν] (F : ObservedCoefficientFamily n)
    (hF : ∀ i, Measurable (F i)) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i p, ‖F i p‖ ≤ B i) (i : ↥(Finset.Iic n)) :
    MemLp (observedFiniteInnovation F i) 2 (clockSpatialMeasure ν) := by
  exact memLp_clockWeighted i (observedPrefix i.1) (measurable_observedPrefix i.1)
    rateTwoCenteredResidual memLp_rateTwoCenteredResidual (F i) (hF i) (B i) (hB i)

lemma memLp_observedFiniteInnovationAt {n : ℕ} {ν : Measure (ObservedWalkSegment n)}
    [IsProbabilityMeasure ν] (F : ObservedCoefficientFamily n)
    (hF : ∀ i, Measurable (F i)) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i p, ‖F i p‖ ≤ B i) (i : ℕ) :
    MemLp (observedFiniteInnovationAt F i) 2 (clockSpatialMeasure ν) := by
  by_cases hi : i < n + 1
  · rw [observedFiniteInnovationAt_of_lt F hi]
    exact memLp_observedFiniteInnovation F hF B hB _
  · have hzero : observedFiniteInnovationAt (n := n) F i = 0 := by
      funext z
      simp [observedFiniteInnovationAt, hi]
    rw [hzero]
    exact MemLp.zero

lemma integrable_observedFiniteBracketIncrement {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (B : ↥(Finset.Iic n) → ℝ) (hB : ∀ i p, ‖F i p‖ ≤ B i)
    (i : ↥(Finset.Iic n)) :
    Integrable (observedFiniteBracketIncrement F i) (clockSpatialMeasure ν) := by
  exact Integrable.const_mul (integrable_sq_of_bound (observedPrefix i.1)
    (measurable_observedPrefix i.1) (F i) (hF i) (B i) (hB i)) _

lemma integrable_observedFiniteBracketIncrementAt {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (B : ↥(Finset.Iic n) → ℝ) (hB : ∀ i p, ‖F i p‖ ≤ B i) (i : ℕ) :
    Integrable (observedFiniteBracketIncrementAt F i) (clockSpatialMeasure ν) := by
  by_cases hi : i < n + 1
  · rw [observedFiniteBracketIncrementAt_of_lt F hi]
    exact integrable_observedFiniteBracketIncrement F hF B hB _
  · have hzero : observedFiniteBracketIncrementAt (n := n) F i = 0 := by
      funext z
      simp [observedFiniteBracketIncrementAt, hi]
    rw [hzero]
    exact integrable_const _

/-- Exact conditional mean of every finite observed innovation on its full
actual clock/spatial prefix. -/
theorem condExp_observedFiniteInnovation {n : ℕ} {ν : Measure (ObservedWalkSegment n)}
    [IsProbabilityMeasure ν] (F : ObservedCoefficientFamily n)
    (hF : ∀ i, Measurable (F i)) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i p, ‖F i p‖ ≤ B i) (i : ↥(Finset.Iic n)) :
    (clockSpatialMeasure ν)[observedFiniteInnovation F i | observedFiniteSigma n i.1] =ᵐ[
      clockSpatialMeasure ν] 0 := by
  exact condExp_clockInnovation_predictable i (observedPrefix i.1)
    (measurable_observedPrefix i.1) rateTwoCenteredResidual
    measurable_rateTwoCenteredResidual memLp_rateTwoCenteredResidual
    integral_rateTwoCenteredResidual (F i) (hF i) (B i) (hB i)
    (indepFun_clockSpatial_observedPrefix i)

/-- Exact conditional bracket increment on the full prefix, with the physical
rate-two variance `1/4`. -/
theorem condExp_observedFiniteInnovation_sq {n : ℕ} {ν : Measure (ObservedWalkSegment n)}
    [IsProbabilityMeasure ν] (F : ObservedCoefficientFamily n)
    (hF : ∀ i, Measurable (F i)) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i p, ‖F i p‖ ≤ B i) (i : ↥(Finset.Iic n)) :
    (clockSpatialMeasure ν)[fun z => (observedFiniteInnovation F i z) ^ 2 |
      observedFiniteSigma n i.1] =ᵐ[clockSpatialMeasure ν]
      observedFiniteBracketIncrement F i := by
  exact condExp_clockInnovation_predictable_sq i (observedPrefix i.1)
    (measurable_observedPrefix i.1) rateTwoCenteredResidual
    measurable_rateTwoCenteredResidual memLp_rateTwoCenteredResidual (1 / 4 : ℝ)
    integral_rateTwoCenteredResidual_sq (F i) (hF i) (B i) (hB i)
    (indepFun_clockSpatial_observedPrefix i)

lemma adapted_observedFiniteProcess {n : ℕ} (F : ObservedCoefficientFamily n)
    (hF : ∀ i, Measurable (F i)) :
    StronglyAdapted (observedFiniteFiltration n) (observedFiniteProcess F) := by
  intro t
  change StronglyMeasurable[observedFiniteSigma n t] (observedFiniteProcess F t)
  rw [show observedFiniteProcess F t = ∑ i ∈ Finset.range t,
      observedFiniteInnovationAt F i from by
    funext z
    simp [observedFiniteProcess]]
  apply Finset.stronglyMeasurable_sum
  intro i hi
  have hit : i < t := Finset.mem_range.mp hi
  by_cases hin : i < n + 1
  · rw [observedFiniteInnovationAt_of_lt F hin]
    exact stronglyMeasurable_observedFiniteInnovation_of_lt F hF _ hit
  · have hzero : observedFiniteInnovationAt (n := n) F i = 0 := by
      funext z
      simp [observedFiniteInnovationAt, hin]
    rw [hzero]
    exact stronglyMeasurable_const

lemma adapted_observedFiniteBracket {n : ℕ} (F : ObservedCoefficientFamily n)
    (hF : ∀ i, Measurable (F i)) :
    StronglyAdapted (observedFiniteFiltration n) (observedFiniteBracket F) := by
  intro t
  change StronglyMeasurable[observedFiniteSigma n t] (observedFiniteBracket F t)
  rw [show observedFiniteBracket F t = ∑ i ∈ Finset.range t,
      observedFiniteBracketIncrementAt F i from by
    funext z
    simp [observedFiniteBracket]]
  apply Finset.stronglyMeasurable_sum
  intro i hi
  have hit : i < t := Finset.mem_range.mp hi
  by_cases hin : i < n + 1
  · rw [observedFiniteBracketIncrementAt_of_lt F hin]
    exact stronglyMeasurable_observedFiniteBracketIncrement_of_lt F hF _ hit
  · have hzero : observedFiniteBracketIncrementAt (n := n) F i = 0 := by
      funext z
      simp [observedFiniteBracketIncrementAt, hin]
    rw [hzero]
    exact stronglyMeasurable_const

lemma memLp_observedFiniteProcess {n : ℕ} {ν : Measure (ObservedWalkSegment n)}
    [IsProbabilityMeasure ν] (F : ObservedCoefficientFamily n)
    (hF : ∀ i, Measurable (F i)) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i p, ‖F i p‖ ≤ B i) (t : ℕ) :
    MemLp (observedFiniteProcess F t) 2 (clockSpatialMeasure ν) := by
  unfold observedFiniteProcess
  apply memLp_finsetSum (Finset.range t)
  intro i hi
  exact memLp_observedFiniteInnovationAt F hF B hB i

lemma integrable_observedFiniteBracket {n : ℕ} {ν : Measure (ObservedWalkSegment n)}
    [IsProbabilityMeasure ν] (F : ObservedCoefficientFamily n)
    (hF : ∀ i, Measurable (F i)) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i p, ‖F i p‖ ≤ B i) (t : ℕ) :
    Integrable (observedFiniteBracket F t) (clockSpatialMeasure ν) := by
  unfold observedFiniteBracket
  exact integrable_finsetSum _ (fun i _hi =>
    integrable_observedFiniteBracketIncrementAt F hF B hB i)

lemma integrable_observedFiniteCompensatedSquare {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (B : ↥(Finset.Iic n) → ℝ) (hB : ∀ i p, ‖F i p‖ ≤ B i) (t : ℕ) :
    Integrable (observedFiniteCompensatedSquare F t) (clockSpatialMeasure ν) := by
  exact (memLp_observedFiniteProcess F hF B hB t).integrable_sq.sub
    (integrable_observedFiniteBracket F hF B hB t)

@[simp] lemma observedFiniteProcess_zero {n : ℕ} (F : ObservedCoefficientFamily n) :
    observedFiniteProcess F 0 = 0 := by
  funext z
  simp [observedFiniteProcess]

@[simp] lemma observedFiniteBracket_zero {n : ℕ} (F : ObservedCoefficientFamily n) :
    observedFiniteBracket F 0 = 0 := by
  funext z
  simp [observedFiniteBracket]

lemma observedFiniteProcess_succ {n : ℕ} (F : ObservedCoefficientFamily n)
    (t : ℕ) (z : ResidualGapSegment n × ObservedWalkSegment n) :
    observedFiniteProcess F (t + 1) z = observedFiniteProcess F t z +
      observedFiniteInnovationAt F t z := by
  unfold observedFiniteProcess
  rw [Finset.sum_range_succ]

lemma observedFiniteBracket_succ {n : ℕ} (F : ObservedCoefficientFamily n)
    (t : ℕ) (z : ResidualGapSegment n × ObservedWalkSegment n) :
    observedFiniteBracket F (t + 1) z = observedFiniteBracket F t z +
      observedFiniteBracketIncrementAt F t z := by
  unfold observedFiniteBracket
  rw [Finset.sum_range_succ]

lemma observedFiniteProcess_succ_of_not_le {n : ℕ} (F : ObservedCoefficientFamily n)
    {t : ℕ} (ht : ¬t ≤ n) : observedFiniteProcess F (t + 1) = observedFiniteProcess F t := by
  have ht0 : ¬t < n + 1 := by omega
  have hzero : observedFiniteInnovationAt (n := n) F t = 0 := by
    funext z
    simp [observedFiniteInnovationAt, ht0]
  funext z
  rw [observedFiniteProcess_succ, hzero]
  exact add_zero _

lemma observedFiniteBracket_succ_of_not_le {n : ℕ} (F : ObservedCoefficientFamily n)
    {t : ℕ} (ht : ¬t ≤ n) : observedFiniteBracket F (t + 1) = observedFiniteBracket F t := by
  have ht0 : ¬t < n + 1 := by omega
  have hzero : observedFiniteBracketIncrementAt (n := n) F t = 0 := by
    funext z
    simp [observedFiniteBracketIncrementAt, ht0]
  funext z
  rw [observedFiniteBracket_succ, hzero]
  exact add_zero _

lemma observedFiniteProcess_terminal {n : ℕ} (F : ObservedCoefficientFamily n) :
    observedFiniteProcess F (n + 1) = ∑ i ∈ Finset.range (n + 1),
      observedFiniteInnovationAt F i := by
  funext z
  simp [observedFiniteProcess]

lemma observedFiniteBracket_terminal {n : ℕ} (F : ObservedCoefficientFamily n) :
    observedFiniteBracket F (n + 1) = ∑ i ∈ Finset.range (n + 1),
      observedFiniteBracketIncrementAt F i := by
  funext z
  simp [observedFiniteBracket]

/-- One-step tower identity before the terminal arrival. -/
theorem condExp_observedFiniteProcess_succ_of_le {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (B : ↥(Finset.Iic n) → ℝ) (hB : ∀ i p, ‖F i p‖ ≤ B i)
    {t : ℕ} (ht : t ≤ n) :
    (clockSpatialMeasure ν)[observedFiniteProcess F (t + 1) | observedFiniteSigma n t] =ᵐ[
      clockSpatialMeasure ν] observedFiniteProcess F t := by
  let i : ↥(Finset.Iic n) := ⟨t, Finset.mem_Iic.mpr ht⟩
  have hin : t < n + 1 := by omega
  have hAt : observedFiniteInnovationAt F t = observedFiniteInnovation F i :=
    observedFiniteInnovationAt_of_lt F hin
  have heq : observedFiniteProcess F (t + 1) =ᵐ[clockSpatialMeasure ν]
      fun z => observedFiniteProcess F t z + observedFiniteInnovation F i z := by
    filter_upwards with z
    rw [observedFiniteProcess_succ, hAt]
  have hiM := (memLp_observedFiniteProcess (ν := ν) F hF B hB t).integrable (by norm_num)
  have hiI := (memLp_observedFiniteInnovation (ν := ν) F hF B hB i).integrable (by norm_num)
  have hadd := condExp_add hiM hiI (observedFiniteSigma n t)
  have hzero := condExp_observedFiniteInnovation (ν := ν) F hF B hB i
  change (clockSpatialMeasure ν)[observedFiniteInnovation F i |
    observedFiniteSigma n t] =ᵐ[clockSpatialMeasure ν] 0 at hzero
  have hself := condExp_of_stronglyMeasurable (observedFiniteSigma_le n t)
    (adapted_observedFiniteProcess F hF t) hiM
  change (clockSpatialMeasure ν)[fun z => observedFiniteProcess F t z +
    observedFiniteInnovation F i z | observedFiniteSigma n t] =ᵐ[clockSpatialMeasure ν]
    fun z => (clockSpatialMeasure ν)[observedFiniteProcess F t | observedFiniteSigma n t] z +
      (clockSpatialMeasure ν)[observedFiniteInnovation F i | observedFiniteSigma n t] z at hadd
  have hcongr := condExp_congr_ae (μ := clockSpatialMeasure ν)
    (m := observedFiniteSigma n t) heq
  filter_upwards [hcongr, hadd, hzero] with z hc ha hz
  rw [hc, ha, congrFun hself z, hz]
  simp

/-- **Arbitrary finite actual-prefix compensated martingale.** Only the clock
coordinates are independent; the spatial law and every coefficient history
remain unrestricted apart from measurability and boundedness. -/
theorem martingale_observedFiniteProcess {n : ℕ} {ν : Measure (ObservedWalkSegment n)}
    [IsProbabilityMeasure ν] (F : ObservedCoefficientFamily n)
    (hF : ∀ i, Measurable (F i)) (B : ↥(Finset.Iic n) → ℝ)
    (hB : ∀ i p, ‖F i p‖ ≤ B i) :
    Martingale (observedFiniteProcess F) (observedFiniteFiltration n)
      (clockSpatialMeasure ν) := by
  apply martingale_nat (adapted_observedFiniteProcess F hF)
    (fun t => (memLp_observedFiniteProcess (ν := ν) F hF B hB t).integrable (by norm_num))
  intro t
  by_cases ht : t ≤ n
  · exact (condExp_observedFiniteProcess_succ_of_le F hF B hB ht).symm
  · have heq := observedFiniteProcess_succ_of_not_le F ht
    have hself : (clockSpatialMeasure ν)[observedFiniteProcess F t |
        observedFiniteSigma n t] = observedFiniteProcess F t :=
      condExp_of_stronglyMeasurable ((observedFiniteFiltration n).le t)
        (adapted_observedFiniteProcess F hF t)
        ((memLp_observedFiniteProcess (ν := ν) F hF B hB t).integrable (by norm_num))
    have hself' : (clockSpatialMeasure ν)[observedFiniteProcess F t |
        observedFiniteSigma n t] =ᵐ[clockSpatialMeasure ν] observedFiniteProcess F t :=
      ae_of_all _ (fun z => congrFun hself z)
    have hc := condExp_congr_ae (μ := clockSpatialMeasure ν) (m := observedFiniteSigma n t)
      (ae_of_all _ (fun z => congrFun heq z))
    exact hself'.symm.trans hc.symm

/-- Every one-step conditional increment square is exactly the declared natural
index bracket increment, including the proved zero tail after the segment. -/
theorem condExp_observedFiniteProcess_increment_sq {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (B : ↥(Finset.Iic n) → ℝ) (hB : ∀ i p, ‖F i p‖ ≤ B i) (t : ℕ) :
    (clockSpatialMeasure ν)[fun z =>
      (observedFiniteProcess F (t + 1) z - observedFiniteProcess F t z) ^ 2 |
        observedFiniteSigma n t] =ᵐ[clockSpatialMeasure ν]
      observedFiniteBracketIncrementAt F t := by
  by_cases ht : t ≤ n
  · let i : ↥(Finset.Iic n) := ⟨t, Finset.mem_Iic.mpr ht⟩
    have hin : t < n + 1 := by omega
    have hAt : observedFiniteInnovationAt F t = observedFiniteInnovation F i :=
      observedFiniteInnovationAt_of_lt F hin
    have hBt : observedFiniteBracketIncrementAt F t = observedFiniteBracketIncrement F i :=
      observedFiniteBracketIncrementAt_of_lt F hin
    have heq : (fun z =>
        (observedFiniteProcess F (t + 1) z - observedFiniteProcess F t z) ^ 2) =ᵐ[
          clockSpatialMeasure ν] fun z => (observedFiniteInnovation F i z) ^ 2 := by
      filter_upwards with z
      rw [observedFiniteProcess_succ, hAt]
      ring
    have hsq := condExp_observedFiniteInnovation_sq (ν := ν) F hF B hB i
    exact (condExp_congr_ae heq).trans (hsq.trans (ae_of_all _ (fun z => (congrFun hBt z).symm)))
  · have ht0 : ¬t < n + 1 := by omega
    have hproc := observedFiniteProcess_succ_of_not_le F ht
    have hzero : observedFiniteBracketIncrementAt (n := n) F t = 0 := by
      funext z
      simp [observedFiniteBracketIncrementAt, ht0]
    have heq : (fun z =>
        (observedFiniteProcess F (t + 1) z - observedFiniteProcess F t z) ^ 2) =ᵐ[
          clockSpatialMeasure ν] 0 := by
      filter_upwards with z
      rw [congrFun hproc z]
      simp
    rw [hzero]
    exact (condExp_congr_ae heq).trans (by simp)

/-- The explicit bracket is the root's grid predictable quadratic variation,
with an almost-everywhere statement for its conditional-expectation versions. -/
theorem gridPredictableQuadraticVariation_observedFiniteProcess {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (B : ↥(Finset.Iic n) → ℝ) (hB : ∀ i p, ‖F i p‖ ≤ B i) (t : ℕ) :
    gridPredictableQuadraticVariation (clockSpatialMeasure ν) (observedFiniteFiltration n)
      (observedFiniteProcess F) t =ᵐ[clockSpatialMeasure ν] observedFiniteBracket F t := by
  rw [show gridPredictableQuadraticVariation (clockSpatialMeasure ν)
      (observedFiniteFiltration n) (observedFiniteProcess F) t =
    ∑ k ∈ Finset.range t, (clockSpatialMeasure ν)[fun z =>
      (observedFiniteProcess F (k + 1) z - observedFiniteProcess F k z) ^ 2 |
        observedFiniteSigma n k] from by
    funext z
    simp [gridPredictableQuadraticVariation, observedFiniteFiltration]]
  rw [show observedFiniteBracket F t = ∑ k ∈ Finset.range t,
      observedFiniteBracketIncrementAt F k from by
    funext z
    simp [observedFiniteBracket]]
  exact eventuallyEq_sum (fun k _hk =>
    condExp_observedFiniteProcess_increment_sq F hF B hB k)

/-- **Square minus the explicit arbitrary finite bracket is a martingale.** -/
theorem martingale_observedFiniteCompensatedSquare {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (B : ↥(Finset.Iic n) → ℝ) (hB : ∀ i p, ‖F i p‖ ≤ B i) :
    Martingale (observedFiniteCompensatedSquare F) (observedFiniteFiltration n)
      (clockSpatialMeasure ν) := by
  have h := martingale_sq_sub_gridPredictableQuadraticVariation
    (P := clockSpatialMeasure ν) (N := observedFiniteFiltration n)
    (X := observedFiniteProcess F) (martingale_observedFiniteProcess F hF B hB)
    (memLp_observedFiniteProcess F hF B hB)
  apply h.congr
  · intro t
    exact ((adapted_observedFiniteProcess F hF t).pow 2).sub
      (adapted_observedFiniteBracket F hF t)
  · intro t
    filter_upwards [gridPredictableQuadraticVariation_observedFiniteProcess
      F hF B hB t] with z hz
    exact congrArg (fun r => (observedFiniteProcess F t z) ^ 2 - r) hz

/-- Correct real-amplitude normalization of the finite process. -/
theorem martingale_normalizedObservedFiniteProcess {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (a : ℝ) (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (B : ↥(Finset.Iic n) → ℝ) (hB : ∀ i p, ‖F i p‖ ≤ B i) :
    Martingale (normalizedObservedFiniteProcess a F) (observedFiniteFiltration n)
      (clockSpatialMeasure ν) := by
  change Martingale (a • observedFiniteProcess F) (observedFiniteFiltration n)
    (clockSpatialMeasure ν)
  exact (martingale_observedFiniteProcess F hF B hB).smul a

/-- Correct square normalization of the explicit compensated-square bracket. -/
theorem martingale_normalizedObservedFiniteCompensatedSquare {n : ℕ}
    {ν : Measure (ObservedWalkSegment n)} [IsProbabilityMeasure ν]
    (a : ℝ) (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (B : ↥(Finset.Iic n) → ℝ) (hB : ∀ i p, ‖F i p‖ ≤ B i) :
    Martingale (normalizedObservedFiniteCompensatedSquare a F)
      (observedFiniteFiltration n) (clockSpatialMeasure ν) := by
  have h := (martingale_observedFiniteCompensatedSquare (ν := ν) F hF B hB).smul (a ^ 2)
  apply h.congr
  · intro t
    exact (stronglyMeasurable_const.mul
      (adapted_observedFiniteProcess F hF t) |>.pow 2).sub
      (stronglyMeasurable_const.mul (adapted_observedFiniteBracket F hF t))
  · intro t
    filter_upwards with z
    exact (normalizedObservedFiniteCompensatedSquare_eq a F t z).symm.trans (by rfl)

/-- The arbitrary finite martingale on the original prefix-conditioned
`Kernel.partialTraj` observed law, with no fresh spatial skeleton. -/
theorem martingale_observedFiniteProcess_observedFiniteKernel
    (ω : Environment) (start : Lattice) (a n : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (B : ↥(Finset.Iic n) → ℝ) (hB : ∀ i q, ‖F i q‖ ≤ B i) :
    Martingale (observedFiniteProcess F) (observedFiniteFiltration n)
      (observedFiniteKernel ω start a n p) := by
  let ν := (Kernel.partialTraj (X := fun _ : ℕ => Choice)
    (nextChoiceKernel ω start) a (a + n) p.2).map (observedWalkSegmentOfPrefix start a n)
  let _ : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start a n).aemeasurable
  rw [observedFiniteKernel_apply]
  exact martingale_observedFiniteProcess (ν := ν) F hF B hB

/-- The explicit compensated square on the same actual finite observed kernel. -/
theorem martingale_observedFiniteCompensatedSquare_observedFiniteKernel
    (ω : Environment) (start : Lattice) (a n : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (B : ↥(Finset.Iic n) → ℝ) (hB : ∀ i q, ‖F i q‖ ≤ B i) :
    Martingale (observedFiniteCompensatedSquare F) (observedFiniteFiltration n)
      (observedFiniteKernel ω start a n p) := by
  let ν := (Kernel.partialTraj (X := fun _ : ℕ => Choice)
    (nextChoiceKernel ω start) a (a + n) p.2).map (observedWalkSegmentOfPrefix start a n)
  let _ : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start a n).aemeasurable
  rw [observedFiniteKernel_apply]
  exact martingale_observedFiniteCompensatedSquare (ν := ν) F hF B hB

/-- Correctly normalized process on every actual finite observed kernel. -/
theorem martingale_normalizedObservedFiniteProcess_observedFiniteKernel
    (ω : Environment) (start : Lattice) (a n : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (scale : ℝ) (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (B : ↥(Finset.Iic n) → ℝ) (hB : ∀ i q, ‖F i q‖ ≤ B i) :
    Martingale (normalizedObservedFiniteProcess scale F) (observedFiniteFiltration n)
      (observedFiniteKernel ω start a n p) := by
  let ν := (Kernel.partialTraj (X := fun _ : ℕ => Choice)
    (nextChoiceKernel ω start) a (a + n) p.2).map (observedWalkSegmentOfPrefix start a n)
  let _ : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start a n).aemeasurable
  rw [observedFiniteKernel_apply]
  exact martingale_normalizedObservedFiniteProcess (ν := ν) scale F hF B hB

/-- Correctly normalized compensated square on every actual finite observed
kernel. This remains arrival-indexed and makes no continuous-time claim. -/
theorem martingale_normalizedObservedFiniteCompensatedSquare_observedFiniteKernel
    (ω : Environment) (start : Lattice) (a n : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (scale : ℝ) (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (B : ↥(Finset.Iic n) → ℝ) (hB : ∀ i q, ‖F i q‖ ≤ B i) :
    Martingale (normalizedObservedFiniteCompensatedSquare scale F)
      (observedFiniteFiltration n) (observedFiniteKernel ω start a n p) := by
  let ν := (Kernel.partialTraj (X := fun _ : ℕ => Choice)
    (nextChoiceKernel ω start) a (a + n) p.2).map (observedWalkSegmentOfPrefix start a n)
  let _ : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start a n).aemeasurable
  rw [observedFiniteKernel_apply]
  exact martingale_normalizedObservedFiniteCompensatedSquare (ν := ν) scale F hF B hB

-- Local-instance audit hooks; every non-private declaration is also covered by
-- the external full-root audit.
#check @rateTwoExpProbability
#print axioms rateTwoExpProbability
#check @observedClockSpatialProbability
#print axioms observedClockSpatialProbability

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableFinite
