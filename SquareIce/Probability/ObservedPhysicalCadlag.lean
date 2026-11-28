/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedFiniteSegmentCoherence
import SquareIce.Probability.ClockBridge

set_option maxHeartbeats 1000000
set_option autoImplicit false

/-!
# Physical next-choice coefficients and càdlàg observed-arrival assembly

The real coefficient at an observed lattice state is the real part of the
actual outgoing-kernel image of a bounded physical observable.  Thus it is the
realized next-choice expectation, not an independent spatial perturbation.
One coefficient family is used at every finite cutoff and on the common full
clock/choice carrier.

Residual gaps are summed by the explicit arrival count.  On every nonexploding
positive-gap fibre this gives a càdlàg normalized process and bracket.  This is
a pathwise assembly with the original square-ice spatial history; it is not an
optional-stopping theorem, a bracket limit, tightness result, or FCLT.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Moments
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableFinite
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Coherence
open SquareIce.FullPlaneWalk.RealTimeFullSkeleton
open SquareIce.FullPlaneWalk.ArrivalCount
open SquareIce.PoissonRestart

/-- Real next-choice expectation of a bounded physical observable at `x`.
The complex physical normalization is untouched; taking the real part merely
selects a real test coordinate for the existing real arrival martingale. -/
def observedNextChoiceValue (ω : Environment) (F : BoundedObservable) (x : Lattice) : ℝ :=
  ((uniformizedObservable F).toFun (translate x ω)).re

lemma measurable_observedNextChoiceValue (ω : Environment) (F : BoundedObservable) :
    Measurable (observedNextChoiceValue ω F) := by
  exact Complex.measurable_re.comp
    ((uniformizedObservable F).measurable.comp (measurable_of_countable _))

lemma norm_observedNextChoiceValue_le (ω : Environment) (F : BoundedObservable)
    (x : Lattice) :
    ‖observedNextChoiceValue ω F x‖ ≤ F.bound := by
  exact (Complex.abs_re_le_norm _).trans ((uniformizedObservable F).norm_le _)

/-- The displayed coefficient is literally the real part of the integral of
the genuine next observable under the original history-dependent choice
kernel.  In particular no state-only replacement law enters this identity. -/
theorem observedNextChoiceValue_eq_integral_re (ω : Environment)
    (start : Lattice) (F : BoundedObservable) {a : ℕ}
    (h : (i : ↥(Finset.Iic a)) → Choice) :
    observedNextChoiceValue ω F (prefixState start h) =
      (∫ c, nextObservableSummand F ω start h c ∂nextChoiceKernel ω start a h).re := by
  rw [nextObservableSummand_integral]
  rfl

/-- Last state in a completed observed prefix.  It is available before the
next independent residual clock is sampled. -/
def observedPrefixTerminalState {n : ℕ} (i : ↥(Finset.Iic n))
    (p : ObservedPrefix n i.1) : Lattice :=
  p.2 ⟨i, le_rfl⟩

lemma measurable_observedPrefixTerminalState {n : ℕ} (i : ↥(Finset.Iic n)) :
    Measurable (observedPrefixTerminalState i) := by
  exact (measurable_pi_apply (⟨i, le_rfl⟩ : ObservedStatePrefix n i.1)).comp measurable_snd

/-- One physical coefficient family at each finite cutoff. -/
def observedNextChoiceCoefficientFamily (ω : Environment) (F : BoundedObservable)
    (n : ℕ) : ObservedCoefficientFamily n :=
  fun i p ↦ observedNextChoiceValue ω F (observedPrefixTerminalState i p)

lemma measurable_observedNextChoiceCoefficientFamily (ω : Environment)
    (F : BoundedObservable) (n : ℕ) (i : ↥(Finset.Iic n)) :
    Measurable (observedNextChoiceCoefficientFamily ω F n i) := by
  exact (measurable_observedNextChoiceValue ω F).comp
    (measurable_observedPrefixTerminalState i)

lemma norm_observedNextChoiceCoefficientFamily_le (ω : Environment)
    (F : BoundedObservable) (n : ℕ) (i : ↥(Finset.Iic n))
    (p : ObservedPrefix n i.1) :
    ‖observedNextChoiceCoefficientFamily ω F n i p‖ ≤ F.bound := by
  exact norm_observedNextChoiceValue_le ω F _

/-- Cutoff restriction leaves the canonical physical family unchanged. -/
theorem observedCoefficientFamilyRestrict_nextChoice {m n : ℕ} (hmn : m ≤ n)
    (ω : Environment) (F : BoundedObservable) :
    observedCoefficientFamilyRestrict hmn (observedNextChoiceCoefficientFamily ω F n) =
      observedNextChoiceCoefficientFamily ω F m := by
  funext i p
  rfl

/-- Evaluation of the canonical finite family on the common full carrier. -/
theorem observedNextChoiceCoefficientFamily_observedPrefix {n : ℕ}
    (ω : Environment) (F : BoundedObservable) (i : ↥(Finset.Iic n))
    (z : ObservedFullSegment) :
    observedNextChoiceCoefficientFamily ω F n i
        (observedPrefix i.1 (observedFullRestrict n z)) =
      observedNextChoiceValue ω F (z.2 i.1) := by
  rfl

/-- Full-carrier innovation generated by the genuine next-choice observable. -/
def observedNextChoiceFullInnovation (ω : Environment) (F : BoundedObservable)
    (i : ℕ) (z : ObservedFullSegment) : ℝ :=
  rateTwoCenteredResidual (z.1 i) * observedNextChoiceValue ω F (z.2 i)

/-- Full-carrier predictable bracket increment, retaining the rate-two
one-quarter factor and the unscaled physical coefficient. -/
def observedNextChoiceFullBracketIncrement (ω : Environment) (F : BoundedObservable)
    (i : ℕ) (z : ObservedFullSegment) : ℝ :=
  (1 / 4 : ℝ) * (observedNextChoiceValue ω F (z.2 i)) ^ 2

/-- Arrival-indexed physical compensated process on the common carrier. -/
def observedNextChoiceFullProcess (ω : Environment) (F : BoundedObservable)
    (t : ℕ) (z : ObservedFullSegment) : ℝ :=
  ∑ i ∈ Finset.range t, observedNextChoiceFullInnovation ω F i z

/-- Arrival-indexed physical predictable bracket on the common carrier. -/
def observedNextChoiceFullBracket (ω : Environment) (F : BoundedObservable)
    (t : ℕ) (z : ObservedFullSegment) : ℝ :=
  ∑ i ∈ Finset.range t, observedNextChoiceFullBracketIncrement ω F i z

/-- Normalized joint process/bracket profile.  Amplitude scaling and bracket
inverse-square scaling remain exactly those of the finite observed model. -/
def normalizedObservedNextChoiceFullProfile (scale : ℝ) (ω : Environment)
    (F : BoundedObservable) (t : ℕ) (z : ObservedFullSegment) : ℝ × ℝ :=
  (scale * observedNextChoiceFullProcess ω F t z,
    scale ^ 2 * observedNextChoiceFullBracket ω F t z)

/-- A full innovation before the finite terminal arrival is exactly the
canonical finite physical innovation on the restricted observation. -/
theorem observedNextChoiceFullInnovation_eq_finiteAt {n : ℕ}
    (ω : Environment) (F : BoundedObservable) {k : ℕ} (hk : k < n + 1)
    (z : ObservedFullSegment) :
    observedNextChoiceFullInnovation ω F k z =
      observedFiniteInnovationAt (observedNextChoiceCoefficientFamily ω F n) k
        (observedFullRestrict n z) := by
  rw [observedFiniteInnovationAt_of_lt _ hk]
  rfl

/-- Bracket counterpart of the finite/full innovation dictionary. -/
theorem observedNextChoiceFullBracketIncrement_eq_finiteAt {n : ℕ}
    (ω : Environment) (F : BoundedObservable) {k : ℕ} (hk : k < n + 1)
    (z : ObservedFullSegment) :
    observedNextChoiceFullBracketIncrement ω F k z =
      observedFiniteBracketIncrementAt (observedNextChoiceCoefficientFamily ω F n) k
        (observedFullRestrict n z) := by
  rw [observedFiniteBracketIncrementAt_of_lt _ hk]
  rfl

/-- Through a finite terminal arrival, the full process is the root finite
process with the canonical next-choice coefficient family. -/
theorem observedNextChoiceFullProcess_eq_finite {n t : ℕ} (ht : t ≤ n + 1)
    (ω : Environment) (F : BoundedObservable) (z : ObservedFullSegment) :
    observedNextChoiceFullProcess ω F t z =
      observedFiniteProcess (observedNextChoiceCoefficientFamily ω F n) t
        (observedFullRestrict n z) := by
  unfold observedNextChoiceFullProcess observedFiniteProcess
  apply Finset.sum_congr rfl
  intro k hk
  apply observedNextChoiceFullInnovation_eq_finiteAt
  have hkt := Finset.mem_range.mp hk
  omega

/-- Through a finite terminal arrival, the full bracket is the explicit root
finite bracket, including every physical coefficient and the factor `1/4`. -/
theorem observedNextChoiceFullBracket_eq_finite {n t : ℕ} (ht : t ≤ n + 1)
    (ω : Environment) (F : BoundedObservable) (z : ObservedFullSegment) :
    observedNextChoiceFullBracket ω F t z =
      observedFiniteBracket (observedNextChoiceCoefficientFamily ω F n) t
        (observedFullRestrict n z) := by
  unfold observedNextChoiceFullBracket observedFiniteBracket
  apply Finset.sum_congr rfl
  intro k hk
  apply observedNextChoiceFullBracketIncrement_eq_finiteAt
  have hkt := Finset.mem_range.mp hk
  omega

/-- Joint normalized finite/full realizability of the physical profile. -/
theorem normalizedObservedNextChoiceFullProfile_eq_finite {n t : ℕ}
    (ht : t ≤ n + 1) (scale : ℝ) (ω : Environment) (F : BoundedObservable)
    (z : ObservedFullSegment) :
    normalizedObservedNextChoiceFullProfile scale ω F t z =
      normalizedObservedProfile scale (observedNextChoiceCoefficientFamily ω F n) t
        (observedFullRestrict n z) := by
  apply Prod.ext
  · exact congrArg (scale * ·)
      (observedNextChoiceFullProcess_eq_finite ht ω F z)
  · exact congrArg (scale ^ 2 * ·)
      (observedNextChoiceFullBracket_eq_finite ht ω F z)

/-- Exact cross-cutoff conditional law compatibility for the canonical
physical family.  Unlike the general coherence interface, no new restricted
family appears on the right-hand side. -/
theorem observedFiniteKernel_map_normalizedNextChoiceProfile {m n : ℕ}
    (hmn : m ≤ n) (ω : Environment) (start : Lattice) (a : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (scale : ℝ) (F : BoundedObservable) {t : ℕ} (ht : t ≤ m + 1) :
    (observedFiniteKernel ω start a n).map
        (normalizedObservedProfile scale (observedNextChoiceCoefficientFamily ω F n) t) p =
      (observedFiniteKernel ω start a m).map
        (normalizedObservedProfile scale (observedNextChoiceCoefficientFamily ω F m) t) p := by
  have h := observedFiniteKernel_map_normalizedObservedProfile hmn ω start a p scale
    (observedNextChoiceCoefficientFamily ω F n)
    (measurable_observedNextChoiceCoefficientFamily ω F n) ht
  rwa [observedCoefficientFamilyRestrict_nextChoice] at h

/-- The actual finite clock/choice kernel makes the physical compensated
process a martingale.  Only the fresh clocks are independent; the spatial
choices remain the original history-dependent ones. -/
theorem martingale_normalizedObservedNextChoiceProcess (ω : Environment)
    (start : Lattice) (a n : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (scale : ℝ) (F : BoundedObservable) :
    Martingale (normalizedObservedFiniteProcess scale
      (observedNextChoiceCoefficientFamily ω F n)) (observedFiniteFiltration n)
      (observedFiniteKernel ω start a n p) := by
  exact martingale_normalizedObservedFiniteProcess_observedFiniteKernel
    ω start a n p scale (observedNextChoiceCoefficientFamily ω F n)
    (measurable_observedNextChoiceCoefficientFamily ω F n) (fun _ ↦ F.bound)
    (norm_observedNextChoiceCoefficientFamily_le ω F n)

/-- Square minus the explicit path-dependent physical bracket is a martingale
on the same actual finite kernel and filtration. -/
theorem martingale_normalizedObservedNextChoiceCompensatedSquare (ω : Environment)
    (start : Lattice) (a n : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (scale : ℝ) (F : BoundedObservable) :
    Martingale (normalizedObservedFiniteCompensatedSquare scale
      (observedNextChoiceCoefficientFamily ω F n)) (observedFiniteFiltration n)
      (observedFiniteKernel ω start a n p) := by
  exact martingale_normalizedObservedFiniteCompensatedSquare_observedFiniteKernel
    ω start a n p scale (observedNextChoiceCoefficientFamily ω F n)
    (measurable_observedNextChoiceCoefficientFamily ω F n) (fun _ ↦ F.bound)
    (norm_observedNextChoiceCoefficientFamily_le ω F n)

/-- The common gap function used for real-time arrivals. -/
def observedFullGap : ℕ → ObservedFullSegment → ℝ :=
  fun i z ↦ z.1 i

lemma measurable_observedFullGap (i : ℕ) : Measurable (observedFullGap i) := by
  exact (measurable_pi_apply i).comp measurable_fst

/-- Positive-indexed arrival time on the full residual-gap carrier. -/
noncomputable def observedFullArrivalTime (n : ℕ) (z : ObservedFullSegment) : ℝ :=
  ArrivalCount.arrivalTime observedFullGap n z

/-- Arrival sums are globally measurable on the full observed carrier. -/
lemma measurable_observedFullArrivalTime (n : ℕ) :
    Measurable (observedFullArrivalTime n) := by
  unfold observedFullArrivalTime ArrivalCount.arrivalTime
  exact Finset.measurable_sum _ (fun i _hi ↦ measurable_observedFullGap i)

/-- Explicit number of residual arrivals no later than real time `t`. -/
noncomputable def observedFullArrivalCount (t : ℝ) (z : ObservedFullSegment) : ℕ :=
  ArrivalCount.arrivalNCard observedFullGap t z

/-- The explicit cardinality count is globally measurable, including on
non-good fibres.  No almost-everywhere modification is hidden here. -/
lemma measurable_observedFullArrivalCount (t : ℝ) :
    Measurable (observedFullArrivalCount t) := by
  unfold observedFullArrivalCount ArrivalCount.arrivalNCard
  apply measurable_ncard.comp
  apply MeasurableEquiv.setOfPred.measurable.comp
  apply measurable_pi_lambda
  intro n
  exact measurableSet_setOfPred.mp
    (measurableSet_le (measurable_observedFullArrivalTime (n + 1)) measurable_const)

/-- Real-time càdlàg candidate obtained by subordinating the common arrival
profile to the explicit residual-arrival count. -/
noncomputable def normalizedObservedNextChoiceRealTimeProfile (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (t : ℝ)
    (z : ObservedFullSegment) : ℝ × ℝ :=
  normalizedObservedNextChoiceFullProfile scale ω F (observedFullArrivalCount t z) z

lemma measurable_observedNextChoiceFullInnovation (ω : Environment)
    (F : BoundedObservable) (i : ℕ) :
    Measurable (observedNextChoiceFullInnovation ω F i) := by
  apply Measurable.mul
  · exact measurable_rateTwoCenteredResidual.comp (measurable_observedFullGap i)
  · exact (measurable_observedNextChoiceValue ω F).comp
      ((measurable_pi_apply i).comp measurable_snd)

lemma measurable_observedNextChoiceFullBracketIncrement (ω : Environment)
    (F : BoundedObservable) (i : ℕ) :
    Measurable (observedNextChoiceFullBracketIncrement ω F i) := by
  exact measurable_const.mul (((measurable_observedNextChoiceValue ω F).comp
    ((measurable_pi_apply i).comp measurable_snd)).pow_const 2)

lemma measurable_observedNextChoiceFullProcess (ω : Environment)
    (F : BoundedObservable) (t : ℕ) :
    Measurable (observedNextChoiceFullProcess ω F t) := by
  unfold observedNextChoiceFullProcess
  exact Finset.measurable_sum _ (fun i _hi ↦
    measurable_observedNextChoiceFullInnovation ω F i)

lemma measurable_observedNextChoiceFullBracket (ω : Environment)
    (F : BoundedObservable) (t : ℕ) :
    Measurable (observedNextChoiceFullBracket ω F t) := by
  unfold observedNextChoiceFullBracket
  exact Finset.measurable_sum _ (fun i _hi ↦
    measurable_observedNextChoiceFullBracketIncrement ω F i)

lemma measurable_normalizedObservedNextChoiceFullProfile (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (t : ℕ) :
    Measurable (normalizedObservedNextChoiceFullProfile scale ω F t) := by
  exact (measurable_const.mul (measurable_observedNextChoiceFullProcess ω F t)).prodMk
    (measurable_const.mul (measurable_observedNextChoiceFullBracket ω F t))

/-- At each deterministic real time the assembled joint profile is measurable
in the whole common observation.  This does not assert a joint time/path
strong-measurability theorem or predictability. -/
lemma measurable_normalizedObservedNextChoiceRealTimeProfile (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (t : ℝ) :
    Measurable (normalizedObservedNextChoiceRealTimeProfile scale ω F t) := by
  have hU : Measurable (fun q : ObservedFullSegment × ℕ ↦
      normalizedObservedNextChoiceFullProfile scale ω F q.2 q.1) :=
    measurable_from_prod_countable_left
      (measurable_normalizedObservedNextChoiceFullProfile scale ω F)
  exact hU.comp (measurable_id.prodMk (measurable_observedFullArrivalCount t))

/-- Unexpanded normalized real-time formula.  The upper limit is the actual
arrival count, so no completed interval or unfinished lag is discarded. -/
theorem normalizedObservedNextChoiceRealTimeProfile_expand (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (t : ℝ) (z : ObservedFullSegment) :
    normalizedObservedNextChoiceRealTimeProfile scale ω F t z =
      (scale * ∑ i ∈ Finset.range (observedFullArrivalCount t z),
          rateTwoCenteredResidual (z.1 i) * observedNextChoiceValue ω F (z.2 i),
        scale ^ 2 * ∑ i ∈ Finset.range (observedFullArrivalCount t z),
          (1 / 4 : ℝ) * (observedNextChoiceValue ω F (z.2 i)) ^ 2) := by
  rfl

@[simp] theorem observedNextChoiceFullProcess_zero (ω : Environment)
    (F : BoundedObservable) (z : ObservedFullSegment) :
    observedNextChoiceFullProcess ω F 0 z = 0 := by
  simp [observedNextChoiceFullProcess]

@[simp] theorem observedNextChoiceFullBracket_zero (ω : Environment)
    (F : BoundedObservable) (z : ObservedFullSegment) :
    observedNextChoiceFullBracket ω F 0 z = 0 := by
  simp [observedNextChoiceFullBracket]

@[simp] theorem observedNextChoiceFullProcess_succ (ω : Environment)
    (F : BoundedObservable) (t : ℕ) (z : ObservedFullSegment) :
    observedNextChoiceFullProcess ω F (t + 1) z =
      observedNextChoiceFullProcess ω F t z +
        observedNextChoiceFullInnovation ω F t z := by
  simp [observedNextChoiceFullProcess, Finset.sum_range_succ]

@[simp] theorem observedNextChoiceFullBracket_succ (ω : Environment)
    (F : BoundedObservable) (t : ℕ) (z : ObservedFullSegment) :
    observedNextChoiceFullBracket ω F (t + 1) z =
      observedNextChoiceFullBracket ω F t z +
        observedNextChoiceFullBracketIncrement ω F t z := by
  simp [observedNextChoiceFullBracket, Finset.sum_range_succ]

/-- The normalized predictable bracket is nonnegative even at pathwise real
time, with no expectation or spatial symmetry needed. -/
theorem normalizedObservedNextChoiceRealTimeBracket_nonneg (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (t : ℝ) (z : ObservedFullSegment) :
    0 ≤ (normalizedObservedNextChoiceRealTimeProfile scale ω F t z).2 := by
  change 0 ≤ scale ^ 2 * ∑ i ∈ Finset.range (observedFullArrivalCount t z),
    (1 / 4 : ℝ) * (observedNextChoiceValue ω F (z.2 i)) ^ 2
  apply mul_nonneg (sq_nonneg scale)
  apply Finset.sum_nonneg
  intro i _hi
  positivity

/-- The clock marginal of the common physical carrier is exactly the original
infinite rate-two gap product. -/
theorem observedFullKernel_map_clock (ω : Environment) (start : Lattice) (a : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice)) :
    (observedFullKernel ω start a).map Prod.fst p = rateTwoGapLaw := by
  rw [observedFullKernel, Kernel.map_apply _ measurable_fst,
    Kernel.map_apply _ (measurable_observedFullFutureProjection start a),
    Measure.map_map measurable_fst (measurable_observedFullFutureProjection start a)]
  change Measure.map Prod.fst (realTimeFullFutureKernel ω start a p) = rateTwoGapLaw
  unfold realTimeFullFutureKernel
  rw [Kernel.prod_apply]
  simp only [Kernel.const_apply, Kernel.prodMkLeft_apply]
  rw [Measure.map_fst_prod]
  simp

/-- Transport a good clock path to any common observed segment with that
clock.  The spatial trajectory is completely arbitrary. -/
theorem goodPath_observedFullSegment_of_clock (g : RateTwoClockSpace)
    (w : ℕ → Lattice) (hg : ArrivalCount.GoodPath (fun i (g : RateTwoClockSpace) ↦ g i) g) :
    ArrivalCount.GoodPath observedFullGap (g, w) := by
  exact {
    interarrival_pos := hg.interarrival_pos
    unbounded := fun t ↦ by
      obtain ⟨n, hn⟩ := hg.unbounded t
      refine ⟨n, ?_⟩
      have htime : ArrivalCount.arrivalTime observedFullGap (n + 1) (g, w) =
          ArrivalCount.arrivalTime (fun i (g : RateTwoClockSpace) ↦ g i) (n + 1) g := by
        simp only [ArrivalCount.arrivalTime, observedFullGap]
      rw [htime]
      exact hn }

/-- Almost every common physical realization has strictly positive,
nonexploding residual arrivals.  This uses only the clock marginal and its
independence; no independence of the spatial choices is asserted. -/
theorem ae_goodPath_observedFullKernel (ω : Environment) (start : Lattice) (a : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice)) :
    ∀ᵐ z ∂observedFullKernel ω start a p,
      ArrivalCount.GoodPath observedFullGap z := by
  have hg : ∀ᵐ g ∂rateTwoGapLaw,
      ArrivalCount.GoodPath (fun i (g : RateTwoClockSpace) ↦ g i) g :=
    ClockBridge.ae_goodPath (P := rateTwoGapLaw)
      (T := fun i (g : RateTwoClockSpace) ↦ g i) (r := (2 : ℝ≥0))
      (by norm_num) hasLaw_rateTwoGap iIndepFun_rateTwoGap
  have hm : ∀ᵐ g ∂(observedFullKernel ω start a).map Prod.fst p,
      ArrivalCount.GoodPath (fun i (g : RateTwoClockSpace) ↦ g i) g := by
    rw [observedFullKernel_map_clock]
    exact hg
  rw [Kernel.map_apply _ measurable_fst] at hm
  filter_upwards [ae_of_ae_map (μ := observedFullKernel ω start a p) (f := Prod.fst)
    measurable_fst.aemeasurable hm] with z hz
  exact {
    interarrival_pos := hz.interarrival_pos
    unbounded := fun t ↦ by
      obtain ⟨n, hn⟩ := hz.unbounded t
      refine ⟨n, ?_⟩
      have htime : ArrivalCount.arrivalTime observedFullGap (n + 1) z =
          ArrivalCount.arrivalTime (fun i (g : RateTwoClockSpace) ↦ g i) (n + 1) z.1 := by
        simp only [ArrivalCount.arrivalTime, observedFullGap]
      rw [htime]
      exact hn }

/-- At its own positive-indexed arrival time, the explicit real-time count is
exactly that arrival index. -/
theorem observedFullArrivalCount_arrivalTime (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) (n : ℕ) :
    observedFullArrivalCount (observedFullArrivalTime (n + 1) z) z = n + 1 := by
  exact ArrivalCount.arrivalNCard_arrivalTime observedFullGap z hz n

/-- Arrival endpoints recover the common arrival-indexed normalized profile. -/
theorem normalizedObservedNextChoiceRealTimeProfile_arrivalTime (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) (n : ℕ) :
    normalizedObservedNextChoiceRealTimeProfile scale ω F
        (observedFullArrivalTime (n + 1) z) z =
      normalizedObservedNextChoiceFullProfile scale ω F (n + 1) z := by
  unfold normalizedObservedNextChoiceRealTimeProfile
  rw [observedFullArrivalCount_arrivalTime z hz n]

/-- Combining the previous two dictionaries: at the `(n+1)`-st physical
arrival, the real-time càdlàg profile is literally the finite observed profile
with its full process, bracket, spatial histories and normalizations. -/
theorem normalizedObservedNextChoiceRealTimeProfile_arrivalTime_eq_finite
    (scale : ℝ) (ω : Environment) (F : BoundedObservable) (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) (n : ℕ) :
    normalizedObservedNextChoiceRealTimeProfile scale ω F
        (observedFullArrivalTime (n + 1) z) z =
      normalizedObservedProfile scale (observedNextChoiceCoefficientFamily ω F n)
        (n + 1) (observedFullRestrict n z) := by
  rw [normalizedObservedNextChoiceRealTimeProfile_arrivalTime scale ω F z hz n]
  exact normalizedObservedNextChoiceFullProfile_eq_finite (Nat.le_refl (n + 1)) scale ω F z

/-- There is no residual arrival at time zero on a good fibre, so the càdlàg
assembly starts at zero in both coordinates. -/
theorem normalizedObservedNextChoiceRealTimeProfile_zero (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) :
    normalizedObservedNextChoiceRealTimeProfile scale ω F 0 z = (0, 0) := by
  have hc : observedFullArrivalCount 0 z = 0 :=
    ArrivalCount.arrivalNCard_zero observedFullGap z hz
  unfold normalizedObservedNextChoiceRealTimeProfile
  rw [hc]
  apply Prod.ext <;> simp [normalizedObservedNextChoiceFullProfile]

/-- On every good fibre, the joint normalized real-time profile is càdlàg. -/
theorem isCadlagPath_normalizedObservedNextChoiceRealTimeProfile (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) :
    JumpClock.IsCadlagPath
      (fun t ↦ normalizedObservedNextChoiceRealTimeProfile scale ω F t z) := by
  exact ArrivalCount.isCadlagPath_arrivalNCard_subordinate observedFullGap z hz
    (normalizedObservedNextChoiceFullProfile scale ω F · z)

/-- **One actual almost-everywhere càdlàg real-time representation on the
full history-conditioned kernel.**  The null set is only the bad clock fibre;
there is no spatial exception and no replacement skeleton law. -/
theorem ae_isCadlagPath_normalizedObservedNextChoiceRealTimeProfile (scale : ℝ)
    (ω : Environment) (start : Lattice) (a : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (F : BoundedObservable) :
    ∀ᵐ z ∂observedFullKernel ω start a p,
      JumpClock.IsCadlagPath
        (fun t ↦ normalizedObservedNextChoiceRealTimeProfile scale ω F t z) := by
  filter_upwards [ae_goodPath_observedFullKernel ω start a p] with z hz
  exact isCadlagPath_normalizedObservedNextChoiceRealTimeProfile scale ω F z hz

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag
