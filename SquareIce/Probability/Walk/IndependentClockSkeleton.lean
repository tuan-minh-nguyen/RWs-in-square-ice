import SquareIce.Probability.Walk.FiniteJoint
import SquareIce.Probability.Trajectories.CadlagClock
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.InfinitePi

/-!
# An independent exponential-clock/outgoing-skeleton product

The clock coordinate is the genuine infinite product of exponential laws of
real rate two. Its product with `skeletonLaw ω start` is quenched: the
environment is fixed. The separate annealed construction uses the existing
`D.π ⊗ₘ skeletonKernel start` on the environment/skeleton coordinate.

The first arrival is `arrivalTime g 0 = g 0`, and more generally
`arrivalTime g n = ∑ i ∈ range (n + 1), g i`. On gaps which are strictly
positive and whose arrival times are unbounded, this gives a `JumpClock`.
Away from that fibre, `realizedJumpClock` uses the explicit regular clock.
Consequently the subordinated path is defined everywhere, while its arrival
formula is asserted only on the good fibre. No fixed-time Poisson law,
independent-increment statement, optional-sampling theorem, or qip is claimed.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology Classical

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume

/-- The concrete sample space of real exponential interarrival gaps. -/
abbrev RateTwoClockSpace := ℕ → ℝ

/-- The product law of independent exponential gaps of rate two. -/
noncomputable def rateTwoGapLaw : Measure RateTwoClockSpace :=
  Measure.infinitePi (fun _ : ℕ => expMeasure (2 : ℝ))

local instance : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

instance : IsProbabilityMeasure rateTwoGapLaw := by
  unfold rateTwoGapLaw
  infer_instance

/-- Every coordinate of the concrete gap space has exactly the exponential
law of rate two. -/
theorem hasLaw_rateTwoGap (i : ℕ) :
    HasLaw (fun g : RateTwoClockSpace => g i) (expMeasure (2 : ℝ)) rateTwoGapLaw := by
  exact (measurePreserving_eval_infinitePi
    (fun _ : ℕ => expMeasure (2 : ℝ)) i).hasLaw

/-- The coordinate gaps are mutually independent under the actual infinite
product measure. -/
theorem iIndepFun_rateTwoGap :
    iIndepFun (fun i (g : RateTwoClockSpace) => g i) rateTwoGapLaw := by
  unfold rateTwoGapLaw
  exact iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)

/-- The independent clock/skeleton probability space with a frozen square-ice
environment. Tensor order is clock first, outgoing-choice sequence second. -/
noncomputable def independentQuenchedLaw (ω : Environment) (start : Lattice) :
    Measure (RateTwoClockSpace × (ℕ → Choice)) :=
  rateTwoGapLaw.prod (skeletonLaw ω start)

instance (ω : Environment) (start : Lattice) :
    IsProbabilityMeasure (independentQuenchedLaw ω start) := by
  unfold independentQuenchedLaw
  infer_instance

@[simp] theorem fst_independentQuenchedLaw (ω : Environment) (start : Lattice) :
    (independentQuenchedLaw ω start).fst = rateTwoGapLaw := by
  exact Measure.fst_prod

@[simp] theorem snd_independentQuenchedLaw (ω : Environment) (start : Lattice) :
    (independentQuenchedLaw ω start).snd = skeletonLaw ω start := by
  exact Measure.snd_prod

/-- The clock marginal of the quenched product is exactly `rateTwoGapLaw`. -/
theorem hasLaw_independentQuenched_clock (ω : Environment) (start : Lattice) :
    HasLaw (fun z : RateTwoClockSpace × (ℕ → Choice) => z.1)
      rateTwoGapLaw (independentQuenchedLaw ω start) := by
  refine ⟨measurable_fst.aemeasurable, ?_⟩
  exact fst_independentQuenchedLaw ω start

/-- The outgoing-skeleton marginal is literally the previously constructed
Ionescu--Tulcea law for the same fixed environment and starting point. -/
theorem hasLaw_independentQuenched_skeleton (ω : Environment) (start : Lattice) :
    HasLaw (fun z : RateTwoClockSpace × (ℕ → Choice) => z.2)
      (skeletonLaw ω start) (independentQuenchedLaw ω start) := by
  refine ⟨measurable_snd.aemeasurable, ?_⟩
  exact snd_independentQuenchedLaw ω start

/-- The entire clock sequence and entire outgoing-skeleton sequence are
independent, not merely their finite-time marginals. -/
theorem indepFun_independentQuenched (ω : Environment) (start : Lattice) :
    IndepFun (fun z : RateTwoClockSpace × (ℕ → Choice) => z.1)
      (fun z => z.2) (independentQuenchedLaw ω start) := by
  exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id

/-- Each lifted gap coordinate retains its exponential law on the quenched
product space. -/
theorem hasLaw_independentQuenched_gap (ω : Environment) (start : Lattice) (i : ℕ) :
    HasLaw (fun z : RateTwoClockSpace × (ℕ → Choice) => z.1 i)
      (expMeasure (2 : ℝ)) (independentQuenchedLaw ω start) := by
  simpa only [Function.comp_def] using
    (hasLaw_rateTwoGap i).fun_comp (hasLaw_independentQuenched_clock ω start)

/-- The independent clock/annealed-skeleton probability space. Its second
coordinate retains the root's tensor order `(environment, skeleton)`. -/
noncomputable def independentAnnealedLaw (D : StationaryModel) (start : Lattice) :
    Measure (RateTwoClockSpace × (Environment × (ℕ → Choice))) :=
  rateTwoGapLaw.prod (annealedSkeletonLaw D start)

instance (D : StationaryModel) (start : Lattice) :
    IsProbabilityMeasure (independentAnnealedLaw D start) := by
  unfold independentAnnealedLaw
  infer_instance

@[simp] theorem fst_independentAnnealedLaw (D : StationaryModel) (start : Lattice) :
    (independentAnnealedLaw D start).fst = rateTwoGapLaw := by
  exact Measure.fst_prod

@[simp] theorem snd_independentAnnealedLaw (D : StationaryModel) (start : Lattice) :
    (independentAnnealedLaw D start).snd = annealedSkeletonLaw D start := by
  exact Measure.snd_prod

/-- The environment marginal is exactly `D.π`, with no interchange of the
root's `D.π ⊗ₘ skeletonKernel start` tensor factors. -/
theorem map_independentAnnealed_environment (D : StationaryModel) (start : Lattice) :
    (independentAnnealedLaw D start).map (fun z => z.2.1) = D.π := by
  rw [show (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) => z.2.1) =
      Prod.fst ∘ Prod.snd from rfl]
  rw [← Measure.map_map measurable_fst measurable_snd]
  change ((independentAnnealedLaw D start).snd).fst = D.π
  rw [snd_independentAnnealedLaw, fst_annealedSkeletonLaw]

/-- The annealed skeleton marginal is the composition of the actual square-ice
skeleton kernel with `D.π`. -/
theorem map_independentAnnealed_skeleton (D : StationaryModel) (start : Lattice) :
    (independentAnnealedLaw D start).map (fun z => z.2.2) =
      (skeletonKernel start) ∘ₘ D.π := by
  rw [show (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) => z.2.2) =
      Prod.snd ∘ Prod.snd from rfl]
  rw [← Measure.map_map measurable_snd measurable_snd]
  change ((independentAnnealedLaw D start).snd).snd = (skeletonKernel start) ∘ₘ D.π
  rw [snd_independentAnnealedLaw, snd_annealedSkeletonLaw]

/-- The clock sequence is independent of the joint environment/skeleton
coordinate in the annealed product. -/
theorem indepFun_independentAnnealed_clock_joint (D : StationaryModel) (start : Lattice) :
    IndepFun (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) => z.1)
      (fun z => z.2) (independentAnnealedLaw D start) := by
  exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id

/-- In particular, the clock sequence and the skeleton sequence are
independent in the annealed product. -/
theorem indepFun_independentAnnealed_clock_skeleton (D : StationaryModel) (start : Lattice) :
    IndepFun (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) => z.1)
      (fun z => z.2.2) (independentAnnealedLaw D start) := by
  exact (indepFun_independentAnnealed_clock_joint D start).comp measurable_id measurable_snd

/-- The `n`-th arrival, with `n = 0` denoting the first arrival. -/
def arrivalTime (g : RateTwoClockSpace) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), g i

@[simp] theorem arrivalTime_zero (g : RateTwoClockSpace) :
    arrivalTime g 0 = g 0 := by
  simp [arrivalTime]

@[simp] theorem arrivalTime_succ (g : RateTwoClockSpace) (n : ℕ) :
    arrivalTime g (n + 1) = arrivalTime g n + g (n + 1) := by
  simp [arrivalTime, Finset.sum_range_succ]

/-- The fibre on which the partial arrivals form a genuine nonexplosive jump
clock. Strict positivity and unboundedness are separate hypotheses. -/
structure GoodRateTwoGaps (g : RateTwoClockSpace) : Prop where
  positive : ∀ n, 0 < g n
  unbounded : ∀ t : ℝ, ∃ n, t < arrivalTime g n

/-- The jump clock induced by the partial sums on the good arrival fibre. -/
noncomputable def goodJumpClock (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g) : JumpClock where
  jumpTime n := arrivalTime g n
  first_pos := by simpa using hg.positive 0
  strictMono := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [arrivalTime_succ]
    exact lt_add_of_pos_right _ (hg.positive (n + 1))
  unbounded := hg.unbounded

@[simp] theorem goodJumpClock_jumpTime (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g)
    (n : ℕ) : (goodJumpClock g hg).jumpTime n = arrivalTime g n := rfl

/-- A total clock map. The fallback is explicit and is never identified with
an exponential trajectory away from the good fibre. -/
noncomputable def realizedJumpClock (g : RateTwoClockSpace) : JumpClock :=
  if hg : GoodRateTwoGaps g then goodJumpClock g hg else JumpClock.regularClock

@[simp] theorem realizedJumpClock_of_good (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g) :
    realizedJumpClock g = goodJumpClock g hg := by
  simp [realizedJumpClock, hg]

/-- The continuous-time square-ice state on the independent quenched product. -/
def quenchedContinuousPath (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) (t : ℝ) : Lattice :=
  walkState start z.2 ((realizedJumpClock z.1).count t)

/-- On the good fibre, the continuous path is exactly the actual outgoing
skeleton sampled at the `Nat.find`-based count of its partial arrivals. -/
theorem quenchedContinuousPath_of_good (start : Lattice) (g : RateTwoClockSpace)
    (hg : GoodRateTwoGaps g) (C : ℕ → Choice) (t : ℝ) :
    quenchedContinuousPath start (g, C) t =
      walkState start C ((goodJumpClock g hg).count t) := by
  rw [quenchedContinuousPath, realizedJumpClock_of_good g hg]

/-- At the `n`-th arrival the count has already advanced to `n + 1`; thus the
path uses the state after `n + 1` outgoing choices. -/
theorem quenchedContinuousPath_at_arrival (start : Lattice) (g : RateTwoClockSpace)
    (hg : GoodRateTwoGaps g) (C : ℕ → Choice) (n : ℕ) :
    quenchedContinuousPath start (g, C) (arrivalTime g n) = walkState start C (n + 1) := by
  rw [quenchedContinuousPath_of_good start g hg]
  exact congrArg (walkState start C) (JumpClock.count_jumpTime (goodJumpClock g hg) n)

/-- Every product point has a cadlag state path. Off the good fibre this is
the explicitly disclosed regular-clock fallback. -/
theorem isCadlagPath_quenchedContinuousPath (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    JumpClock.IsCadlagPath (quenchedContinuousPath start z) := by
  exact (realizedJumpClock z.1).isCadlagPath_subordinate (walkState start z.2)

/-- Before the first jump, in particular at time zero, the path is at its
starting point. -/
theorem quenchedContinuousPath_zero (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    quenchedContinuousPath start z 0 = start := by
  rw [quenchedContinuousPath,
    ((realizedJumpClock z.1).count_eq_zero_iff 0).2 (realizedJumpClock z.1).first_pos]
  exact walkState_zero start z.2

/-- The constant unit-gap sequence is a concrete point of the good fibre, so
the pathwise interface is nonvacuous independently of probability estimates. -/
theorem goodRateTwoGaps_one : GoodRateTwoGaps (fun _ => (1 : ℝ)) where
  positive n := by norm_num
  unbounded t := by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    refine ⟨n, ?_⟩
    have harrival : arrivalTime (fun _ : ℕ => (1 : ℝ)) n = (n : ℝ) + 1 := by
      simp [arrivalTime]
    rw [harrival]
    exact hn.trans (by norm_num)

end

end SquareIce.FullPlaneWalk
