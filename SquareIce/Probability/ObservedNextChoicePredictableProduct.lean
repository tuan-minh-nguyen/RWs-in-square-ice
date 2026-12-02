/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedFiniteSegmentPredictableProduct

set_option pp.fullNames true
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option warningAsError true

/-!
# Genuine next-choice mixed products and real-time residues

This file instantiates the finite mixed covariation with two genuine
next-choice physical observables on the common full clock/choice carrier.
The diagonal is exactly the previously defined physical bracket. The
real-time compensated-product increment retains every completed-arrival mixed
term, and the occupied-covariation integral has a separate unfinished holding
term. No optional stopping, continuous-time martingale property or bracket
limit is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableProduct.Physical

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Moments
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableFinite
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag.BracketVariation
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Coherence
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableProduct
open SquareIce.FullPlaneWalk.ArrivalCount
open SquareIce.PoissonRestart

/-- Mixed physical covariation density on the common full carrier. -/
def observedNextChoiceFullCovariationIncrement (ω : Environment)
    (F G : BoundedObservable) (i : ℕ) (z : ObservedFullSegment) : ℝ :=
  (1 / 4 : ℝ) * (observedNextChoiceValue ω F (z.2 i) *
    observedNextChoiceValue ω G (z.2 i))

/-- Full-carrier covariation of the two genuine physical residual processes. -/
def observedNextChoiceFullCovariation (ω : Environment) (F G : BoundedObservable)
    (t : ℕ) (z : ObservedFullSegment) : ℝ :=
  ∑ i ∈ Finset.range t, observedNextChoiceFullCovariationIncrement ω F G i z

/-- Normalized product of the two physical processes minus mixed covariation. -/
def normalizedObservedNextChoiceFullCompensatedProduct (scale : ℝ)
    (ω : Environment) (F G : BoundedObservable) (t : ℕ) (z : ObservedFullSegment) : ℝ :=
  (scale * observedNextChoiceFullProcess ω F t z) *
      (scale * observedNextChoiceFullProcess ω G t z) -
    scale ^ 2 * observedNextChoiceFullCovariation ω F G t z

/-- Mixed covariation subordinated to the literal residual-arrival count. -/
noncomputable def normalizedObservedNextChoiceRealTimeCovariation (scale : ℝ)
    (ω : Environment) (F G : BoundedObservable) (t : ℝ) (z : ObservedFullSegment) : ℝ :=
  scale ^ 2 * observedNextChoiceFullCovariation ω F G (observedFullArrivalCount t z) z

/-- Common compensated product subordinated to the same arrival count. -/
noncomputable def normalizedObservedNextChoiceRealTimeCompensatedProduct (scale : ℝ)
    (ω : Environment) (F G : BoundedObservable) (t : ℝ) (z : ObservedFullSegment) : ℝ :=
  normalizedObservedNextChoiceFullCompensatedProduct scale ω F G
    (observedFullArrivalCount t z) z

lemma normalizedObservedNextChoiceRealTimeCompensatedProduct_eq (scale : ℝ)
    (ω : Environment) (F G : BoundedObservable) (t : ℝ) (z : ObservedFullSegment) :
    normalizedObservedNextChoiceRealTimeCompensatedProduct scale ω F G t z =
      normalizedObservedNextChoiceRealTimeProcess scale ω F t z *
        normalizedObservedNextChoiceRealTimeProcess scale ω G t z -
      normalizedObservedNextChoiceRealTimeCovariation scale ω F G t z := by
  rfl

/-- The mixed diagonal is exactly the old physical bracket density. -/
lemma observedNextChoiceFullCovariationIncrement_self (ω : Environment)
    (F : BoundedObservable) (i : ℕ) (z : ObservedFullSegment) :
    observedNextChoiceFullCovariationIncrement ω F F i z =
      observedNextChoiceFullBracketIncrement ω F i z := by
  unfold observedNextChoiceFullCovariationIncrement observedNextChoiceFullBracketIncrement
  ring

/-- The mixed covariation is symmetric before any conditional expectation. -/
lemma observedNextChoiceFullCovariationIncrement_swap (ω : Environment)
    (F G : BoundedObservable) (i : ℕ) (z : ObservedFullSegment) :
    observedNextChoiceFullCovariationIncrement ω F G i z =
      observedNextChoiceFullCovariationIncrement ω G F i z := by
  unfold observedNextChoiceFullCovariationIncrement
  ring

/-- Pointwise Cauchy--Schwarz for the mixed physical bracket density. -/
lemma observedNextChoiceFullCovariationIncrement_sq_le (ω : Environment)
    (F G : BoundedObservable) (i : ℕ) (z : ObservedFullSegment) :
    (observedNextChoiceFullCovariationIncrement ω F G i z) ^ 2 ≤
      observedNextChoiceFullBracketIncrement ω F i z *
        observedNextChoiceFullBracketIncrement ω G i z := by
  unfold observedNextChoiceFullCovariationIncrement observedNextChoiceFullBracketIncrement
  nlinarith [sq_nonneg (observedNextChoiceValue ω F (z.2 i)),
    sq_nonneg (observedNextChoiceValue ω G (z.2 i))]

@[simp] lemma observedNextChoiceFullCovariation_zero (ω : Environment)
    (F G : BoundedObservable) (z : ObservedFullSegment) :
    observedNextChoiceFullCovariation ω F G 0 z = 0 := by
  simp [observedNextChoiceFullCovariation]

lemma observedNextChoiceFullCovariation_succ (ω : Environment) (F G : BoundedObservable)
    (t : ℕ) (z : ObservedFullSegment) :
    observedNextChoiceFullCovariation ω F G (t + 1) z =
      observedNextChoiceFullCovariation ω F G t z +
        observedNextChoiceFullCovariationIncrement ω F G t z := by
  unfold observedNextChoiceFullCovariation
  rw [Finset.sum_range_succ]

/-- One physical compensated-product step with both mixed lag terms and the
same residual-gap product in the two coordinates. -/
lemma normalizedObservedNextChoiceFullCompensatedProduct_succ (scale : ℝ)
    (ω : Environment) (F G : BoundedObservable) (t : ℕ) (z : ObservedFullSegment) :
    normalizedObservedNextChoiceFullCompensatedProduct scale ω F G (t + 1) z =
      normalizedObservedNextChoiceFullCompensatedProduct scale ω F G t z +
        (scale * observedNextChoiceFullProcess ω F t z) *
          (scale * observedNextChoiceFullInnovation ω G t z) +
        (scale * observedNextChoiceFullInnovation ω F t z) *
          (scale * observedNextChoiceFullProcess ω G t z) +
        (scale * observedNextChoiceFullInnovation ω F t z) *
          (scale * observedNextChoiceFullInnovation ω G t z) -
        scale ^ 2 * observedNextChoiceFullCovariationIncrement ω F G t z := by
  unfold normalizedObservedNextChoiceFullCompensatedProduct
  rw [observedNextChoiceFullProcess_succ, observedNextChoiceFullProcess_succ,
    observedNextChoiceFullCovariation_succ]
  ring

/-- Arbitrary physical arrival-window identity with no mixed term erased. -/
lemma normalizedObservedNextChoiceFullCompensatedProduct_sub (scale : ℝ)
    (ω : Environment) (F G : BoundedObservable) (z : ObservedFullSegment)
    {s t : ℕ} (hst : s ≤ t) :
    normalizedObservedNextChoiceFullCompensatedProduct scale ω F G t z -
        normalizedObservedNextChoiceFullCompensatedProduct scale ω F G s z =
      ∑ k ∈ Finset.Ico s t,
        ((scale * observedNextChoiceFullProcess ω F k z) *
          (scale * observedNextChoiceFullInnovation ω G k z) +
        (scale * observedNextChoiceFullInnovation ω F k z) *
          (scale * observedNextChoiceFullProcess ω G k z) +
        (scale * observedNextChoiceFullInnovation ω F k z) *
          (scale * observedNextChoiceFullInnovation ω G k z) -
        scale ^ 2 * observedNextChoiceFullCovariationIncrement ω F G k z) := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    rw [Finset.sum_Ico_succ_top hst, ← ih,
      normalizedObservedNextChoiceFullCompensatedProduct_succ]
    ring

/-- Full/finite dictionary for one mixed physical bracket density. -/
theorem observedNextChoiceFullCovariationIncrement_eq_finiteAt {n : ℕ}
    (ω : Environment) (F G : BoundedObservable) {k : ℕ} (hk : k < n + 1)
    (z : ObservedFullSegment) :
    observedNextChoiceFullCovariationIncrement ω F G k z =
      observedFiniteCovariationIncrementAt (observedNextChoiceCoefficientFamily ω F n)
        (observedNextChoiceCoefficientFamily ω G n) k (observedFullRestrict n z) := by
  rw [observedFiniteCovariationIncrementAt_of_lt _ _ hk]
  rfl

/-- Through a finite terminal arrival, the full mixed bracket is the explicit
finite predictable covariation for the two genuine coefficient families. -/
theorem observedNextChoiceFullCovariation_eq_finite {n t : ℕ} (ht : t ≤ n + 1)
    (ω : Environment) (F G : BoundedObservable) (z : ObservedFullSegment) :
    observedNextChoiceFullCovariation ω F G t z =
      observedFiniteCovariation (observedNextChoiceCoefficientFamily ω F n)
        (observedNextChoiceCoefficientFamily ω G n) t (observedFullRestrict n z) := by
  unfold observedNextChoiceFullCovariation observedFiniteCovariation
  apply Finset.sum_congr rfl
  intro k hk
  apply observedNextChoiceFullCovariationIncrement_eq_finiteAt
  have hkt := Finset.mem_range.mp hk
  omega

/-- Normalized finite/full product dictionary on the unchanged observation. -/
theorem normalizedObservedNextChoiceFullCompensatedProduct_eq_finite {n t : ℕ}
    (ht : t ≤ n + 1) (scale : ℝ) (ω : Environment) (F G : BoundedObservable)
    (z : ObservedFullSegment) :
    normalizedObservedNextChoiceFullCompensatedProduct scale ω F G t z =
      normalizedObservedFiniteCompensatedProduct scale
        (observedNextChoiceCoefficientFamily ω F n)
        (observedNextChoiceCoefficientFamily ω G n) t (observedFullRestrict n z) := by
  unfold normalizedObservedNextChoiceFullCompensatedProduct
    normalizedObservedFiniteCompensatedProduct normalizedObservedFiniteProcess
    normalizedObservedFiniteCovariation
  rw [observedNextChoiceFullProcess_eq_finite ht, observedNextChoiceFullProcess_eq_finite ht,
    observedNextChoiceFullCovariation_eq_finite ht]

/-- Actual-kernel mixed martingale for two genuine next-choice observables. -/
theorem martingale_normalizedObservedNextChoiceCompensatedProduct (ω : Environment)
    (start : Lattice) (a n : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (scale : ℝ) (F G : BoundedObservable) :
    Martingale (normalizedObservedFiniteCompensatedProduct scale
      (observedNextChoiceCoefficientFamily ω F n)
      (observedNextChoiceCoefficientFamily ω G n)) (observedFiniteFiltration n)
      (observedFiniteKernel ω start a n p) := by
  exact martingale_normalizedObservedFiniteCompensatedProduct_observedFiniteKernel
    ω start a n p scale (observedNextChoiceCoefficientFamily ω F n)
    (observedNextChoiceCoefficientFamily ω G n)
    (measurable_observedNextChoiceCoefficientFamily ω F n)
    (measurable_observedNextChoiceCoefficientFamily ω G n)
    (fun _ => F.bound) (fun _ => G.bound)
    (norm_observedNextChoiceCoefficientFamily_le ω F n)
    (norm_observedNextChoiceCoefficientFamily_le ω G n)

/-- On the diagonal this is the existing physical compensated square. -/
lemma normalizedObservedNextChoiceFullCompensatedProduct_self (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (t : ℕ) (z : ObservedFullSegment) :
    normalizedObservedNextChoiceFullCompensatedProduct scale ω F F t z =
      normalizedObservedNextChoiceFullCompensatedSquare scale ω F t z := by
  unfold normalizedObservedNextChoiceFullCompensatedProduct
    normalizedObservedNextChoiceFullCompensatedSquare
  have hc : observedNextChoiceFullCovariation ω F F t z =
      observedNextChoiceFullBracket ω F t z := by
    unfold observedNextChoiceFullCovariation observedNextChoiceFullBracket
    apply Finset.sum_congr rfl
    intro i _hi
    exact observedNextChoiceFullCovariationIncrement_self ω F i z
  rw [hc]
  ring

lemma measurable_observedNextChoiceFullCovariationIncrement (ω : Environment)
    (F G : BoundedObservable) (i : ℕ) :
    Measurable (observedNextChoiceFullCovariationIncrement ω F G i) := by
  exact measurable_const.mul (((measurable_observedNextChoiceValue ω F).comp
    ((measurable_pi_apply i).comp measurable_snd)).mul
      ((measurable_observedNextChoiceValue ω G).comp
        ((measurable_pi_apply i).comp measurable_snd)))

lemma measurable_observedNextChoiceFullCovariation (ω : Environment)
    (F G : BoundedObservable) (t : ℕ) :
    Measurable (observedNextChoiceFullCovariation ω F G t) := by
  unfold observedNextChoiceFullCovariation
  exact Finset.measurable_sum _ (fun i _hi =>
    measurable_observedNextChoiceFullCovariationIncrement ω F G i)

/-- Real-time compensated-product window on a good clock fibre. -/
lemma normalizedObservedNextChoiceRealTimeCompensatedProduct_sub (scale : ℝ)
    (ω : Environment) (F G : BoundedObservable) (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) {s t : ℝ} (hst : s ≤ t) :
    normalizedObservedNextChoiceRealTimeCompensatedProduct scale ω F G t z -
        normalizedObservedNextChoiceRealTimeCompensatedProduct scale ω F G s z =
      ∑ k ∈ Finset.Ico (observedFullArrivalCount s z) (observedFullArrivalCount t z),
        ((scale * observedNextChoiceFullProcess ω F k z) *
          (scale * observedNextChoiceFullInnovation ω G k z) +
        (scale * observedNextChoiceFullInnovation ω F k z) *
          (scale * observedNextChoiceFullProcess ω G k z) +
        (scale * observedNextChoiceFullInnovation ω F k z) *
          (scale * observedNextChoiceFullInnovation ω G k z) -
        scale ^ 2 * observedNextChoiceFullCovariationIncrement ω F G k z) := by
  apply normalizedObservedNextChoiceFullCompensatedProduct_sub
  exact ArrivalCount.monotone_arrivalNCard observedFullGap z hz hst

/-- The common compensated product is càdlàg on each good fibre. -/
lemma isCadlagPath_normalizedObservedNextChoiceRealTimeCompensatedProduct (scale : ℝ)
    (ω : Environment) (F G : BoundedObservable) (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) :
    JumpClock.IsCadlagPath
      (fun t => normalizedObservedNextChoiceRealTimeCompensatedProduct scale ω F G t z) := by
  exact ArrivalCount.isCadlagPath_arrivalNCard_subordinate observedFullGap z hz
    (normalizedObservedNextChoiceFullCompensatedProduct scale ω F G · z)

/-- Exact occupied mixed-covariation integral. The final term is the
unfinished current holding interval and is not absorbed into completed sums. -/
lemma intervalIntegral_normalizedObservedNextChoiceRealTimeCovariation (scale : ℝ)
    (ω : Environment) (F G : BoundedObservable) (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, normalizedObservedNextChoiceRealTimeCovariation scale ω F G s z) =
      (∑ k ∈ Finset.range (observedFullArrivalCount t z),
        (ArrivalCount.jumpClock observedFullGap z hz).holdingTime k *
          (scale ^ 2 * observedNextChoiceFullCovariation ω F G k z)) +
      (t - (ArrivalCount.jumpClock observedFullGap z hz).holdingStart
        (observedFullArrivalCount t z)) *
        (scale ^ 2 * observedNextChoiceFullCovariation ω F G
          (observedFullArrivalCount t z) z) := by
  simpa only [normalizedObservedNextChoiceRealTimeCovariation, observedFullArrivalCount,
    smul_eq_mul] using
    (ArrivalCount.integral_arrivalNCard_subordinate observedFullGap z hz
      (fun n => scale ^ 2 * observedNextChoiceFullCovariation ω F G n z) t)

/-- At an actual arrival endpoint, no real-time residue is introduced. -/
lemma normalizedObservedNextChoiceRealTimeCompensatedProduct_arrivalTime (scale : ℝ)
    (ω : Environment) (F G : BoundedObservable) (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) (n : ℕ) :
    normalizedObservedNextChoiceRealTimeCompensatedProduct scale ω F G
        (observedFullArrivalTime (n + 1) z) z =
      normalizedObservedNextChoiceFullCompensatedProduct scale ω F G (n + 1) z := by
  unfold normalizedObservedNextChoiceRealTimeCompensatedProduct
  rw [observedFullArrivalCount_arrivalTime z hz n]

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableProduct.Physical
