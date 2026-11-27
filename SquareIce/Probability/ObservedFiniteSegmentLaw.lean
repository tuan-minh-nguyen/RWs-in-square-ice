/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RealTimeFullSkeleton

/-!
# Finite observed segments of the renewed clock/skeleton experiment

On a positive-count real-time straddle, condition on the actual completed gap
prefix and the actual outgoing-choice prefix. For every `a,n`, this file
projects the full renewed experiment to the first `n+1` residual gaps and the
literal lattice states at skeleton times `a+1, …, a+n+1`.

The finite conditional law is an explicit product. Its clock factor is the
finite product of rate-two exponentials. Its spatial factor is the pushforward
of `Kernel.partialTraj` from the *actual* choice prefix. In particular, later
choices remain history-dependent; no fresh IID skeleton or state-only Markov
kernel is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeFullSkeleton
open SquareIce.PoissonRestart
open SquareIce.FixedTimePoisson

/-- A finite list of residual interarrival gaps, indexed by `0,…,n`. -/
abbrev ResidualGapSegment (n : ℕ) := (i : ↥(Finset.Iic n)) → ℝ

/-- A finite observed lattice segment, indexed by `0,…,n`. -/
abbrev ObservedWalkSegment (n : ℕ) := (i : ↥(Finset.Iic n)) → Lattice

/-- States at skeleton times `a+1,…,a+n+1`. Offset zero is the current state
after the completed choices through `a`; offset `n` uses choices through `a+n`. -/
def observedWalkSegment (start : Lattice) (a n : ℕ) (C : ℕ → Choice) :
    ObservedWalkSegment n :=
  fun i ↦ walkState start C (a + 1 + i.1)

/-- The same observed states, computed from the exact finite choice prefix
through `a+n`. The default values in `prefixChoices` are never used by these
states. -/
def observedWalkSegmentOfPrefix (start : Lattice) (a n : ℕ)
    (h : (i : ↥(Finset.Iic (a + n))) → Choice) : ObservedWalkSegment n :=
  fun i ↦ walkState start (prefixChoices h) (a + 1 + i.1)

/-- Finite residual-gap/observed-walk projection of a full renewed experiment. -/
def observedFutureProjection (start : Lattice) (a n : ℕ)
    (u : (ℕ → ℝ) × (ℕ → Choice)) : ResidualGapSegment n × ObservedWalkSegment n :=
  (frestrictLe n u.1, observedWalkSegment start a n u.2)

/-- The finite observation on the original real-time clock/choice space. -/
def observedRealTimeFuture (s : ℝ) (start : Lattice) (a n : ℕ)
    (z : RateTwoClockSpace × (ℕ → Choice)) : ResidualGapSegment n × ObservedWalkSegment n :=
  observedFutureProjection start a n (realTimeFullFuture s a z)

lemma measurable_observedWalkSegment (start : Lattice) (a n : ℕ) :
    Measurable (observedWalkSegment start a n) := by
  exact measurable_pi_lambda _ (fun i ↦ measurable_walkState start (a + 1 + i.1))

lemma measurable_observedWalkSegmentOfPrefix (start : Lattice) (a n : ℕ) :
    Measurable (observedWalkSegmentOfPrefix start a n) := by
  exact measurable_of_countable _

lemma measurable_observedFutureProjection (start : Lattice) (a n : ℕ) :
    Measurable (observedFutureProjection start a n) := by
  exact ((measurable_frestrictLe n).comp measurable_fst).prodMk
    ((measurable_observedWalkSegment start a n).comp measurable_snd)

lemma measurable_observedRealTimeFuture (s : ℝ) (start : Lattice) (a n : ℕ) :
    Measurable (observedRealTimeFuture s start a n) := by
  exact (measurable_observedFutureProjection start a n).comp
    (measurable_realTimeFullFuture s a)

/-- Kernel of the finite residual-gap/observed-walk projection, indexed by the
proper completed gap and choice prefix. -/
noncomputable def observedFiniteKernel (ω : Environment) (start : Lattice) (a n : ℕ) :
    Kernel ((↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
      (ResidualGapSegment n × ObservedWalkSegment n) :=
  (realTimeFullFutureKernel ω start a).map (observedFutureProjection start a n)

instance observedFiniteKernel_isMarkov (ω : Environment) (start : Lattice) (a n : ℕ) :
    IsMarkovKernel (observedFiniteKernel ω start a n) := by
  exact Kernel.IsMarkovKernel.map _ (measurable_observedFutureProjection start a n)

/-- The first `n+1` coordinates of the canonical rate-two gap product have the
literal finite product exponential law. -/
theorem hasLaw_frestrictLe_rateTwoGap (n : ℕ) :
    HasLaw (frestrictLe n : RateTwoClockSpace → ResidualGapSegment n)
      (Measure.pi fun _ : ↥(Finset.Iic n) ↦ expMeasure (2 : ℝ)) rateTwoGapLaw := by
  have hind : iIndepFun (fun (i : ↥(Finset.Iic n)) (g : RateTwoClockSpace) ↦ g i.1)
      rateTwoGapLaw := by
    exact iIndepFun_rateTwoGap.precomp (g := fun i : ↥(Finset.Iic n) ↦ i.1) (by
      intro i j hij
      exact Subtype.ext hij)
  exact hind.hasLaw_pi (fun i ↦ hasLaw_rateTwoGap i.1)

private lemma observedWalkSegment_comp_frestrictLe (start : Lattice) (a n : ℕ) :
    observedWalkSegmentOfPrefix start a n ∘ frestrictLe (a + n) =
      observedWalkSegment start a n := by
  funext C i
  apply walkState_congr_of_choice_prefix
  intro j hj
  have hi : i.1 ≤ n := Finset.mem_Iic.mp i.2
  have hjn : j ≤ a + n := by omega
  simp [prefixChoices, frestrictLe_apply, hjn]

/-- The observed-walk marginal of the history-conditioned full trajectory is
exactly the corresponding finite partial-trajectory pushforward. -/
theorem map_traj_observedWalkSegment (ω : Environment) (start : Lattice) (a n : ℕ)
    (p : (i : ↥(Finset.Iic a)) → Choice) :
    (Kernel.traj (X := fun _ : ℕ ↦ Choice) (nextChoiceKernel ω start) a p).map
        (observedWalkSegment start a n) =
      (Kernel.partialTraj (X := fun _ : ℕ ↦ Choice) (nextChoiceKernel ω start)
        a (a + n) p).map (observedWalkSegmentOfPrefix start a n) := by
  rw [← Kernel.traj_map_frestrictLe_apply (X := fun _ : ℕ ↦ Choice)
      (κ := nextChoiceKernel ω start) (a := a) (b := a + n) p,
    Measure.map_map (measurable_observedWalkSegmentOfPrefix start a n)
      (measurable_frestrictLe (a + n)),
    observedWalkSegment_comp_frestrictLe]

private lemma realTimeFullFutureKernel_apply (ω : Environment) (start : Lattice) (a : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice)) :
    realTimeFullFutureKernel ω start a p =
      rateTwoGapLaw.prod
        (Kernel.traj (X := fun _ : ℕ ↦ Choice) (nextChoiceKernel ω start) a p.2) := by
  rw [realTimeFullFutureKernel, Kernel.prod_apply]
  rfl

/-- **Exact finite observed conditional product law.** Given the proper past,
the residual-gap segment is independent of the observed walk segment. The
walk factor uses the original prefix-conditioned partial trajectory through
`a+n`; it is not a fresh or memoryless skeleton law. -/
theorem observedFiniteKernel_apply (ω : Environment) (start : Lattice) (a n : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice)) :
    observedFiniteKernel ω start a n p =
      (Measure.pi fun _ : ↥(Finset.Iic n) ↦ expMeasure (2 : ℝ)).prod
        ((Kernel.partialTraj (X := fun _ : ℕ ↦ Choice) (nextChoiceKernel ω start)
          a (a + n) p.2).map (observedWalkSegmentOfPrefix start a n)) := by
  rw [observedFiniteKernel, Kernel.map_apply _ (measurable_observedFutureProjection start a n),
    realTimeFullFutureKernel_apply]
  change (rateTwoGapLaw.prod
      (Kernel.traj (X := fun _ : ℕ ↦ Choice) (nextChoiceKernel ω start) a p.2)).map
    (Prod.map (frestrictLe n) (observedWalkSegment start a n)) = _
  rw [← Measure.map_prod_map rateTwoGapLaw
      (Kernel.traj (X := fun _ : ℕ ↦ Choice) (nextChoiceKernel ω start) a p.2)
      (measurable_frestrictLe n) (measurable_observedWalkSegment start a n),
    (hasLaw_frestrictLe_rateTwoGap n).map_eq, map_traj_observedWalkSegment]

/-- Past/future disintegration for the literal finite observation on every
positive-count real-time straddle. -/
theorem map_past_observedRealTimeFuture_succ
    (ω : Environment) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) (a n : ℕ) :
    ((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]).map
        (fun z ↦ (realTimePast a z, observedRealTimeFuture (s : ℝ) start a n z)) =
      (((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]).map
        (realTimePast a)) ⊗ₘ observedFiniteKernel ω start a n := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
  let Y := realTimeFullFuture (s : ℝ) a
  let F := observedFutureProjection start a n
  have hY : Measurable Y := measurable_realTimeFullFuture (s : ℝ) a
  have hF : Measurable F := measurable_observedFutureProjection start a n
  have hfull : Q.map (fun z ↦ (realTimePast a z, Y z)) =
      Q.map (realTimePast a) ⊗ₘ realTimeFullFutureKernel ω start a :=
    (condDistrib_ae_eq_iff_measure_eq_compProd (realTimePast a) hY.aemeasurable
      (realTimeFullFutureKernel ω start a)).mp
        (condDistrib_realTimeFullFuture_succ ω start (NNReal.coe_pos.mpr hs) a)
  calc
    Q.map (fun z ↦ (realTimePast a z, observedRealTimeFuture (s : ℝ) start a n z)) =
        Q.map (fun z ↦ (realTimePast a z, F (Y z))) := rfl
    _ = (Q.map (fun z ↦ (realTimePast a z, Y z))).map (Prod.map id F) := by
      rw [Measure.map_map (measurable_id.prodMap hF)
        ((measurable_realTimePast a).prodMk hY)]
      rfl
    _ = (Q.map (realTimePast a) ⊗ₘ realTimeFullFutureKernel ω start a).map
        (Prod.map id F) := by rw [hfull]
    _ = Q.map (realTimePast a) ⊗ₘ (realTimeFullFutureKernel ω start a).map F := by
      rw [Measure.compProd_map hF]
    _ = Q.map (realTimePast a) ⊗ₘ observedFiniteKernel ω start a n := rfl

/-- Regular conditional law of the finite observed segment given the actual
completed clock/choice prefix. The product formula is
`observedFiniteKernel_apply`. -/
theorem condDistrib_observedRealTimeFuture_succ
    (ω : Environment) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) (a n : ℕ) :
    condDistrib (observedRealTimeFuture (s : ℝ) start a n) (realTimePast a)
        ((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]) =ᵐ[
      ((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]).map
        (realTimePast a)] observedFiniteKernel ω start a n := by
  apply (condDistrib_ae_eq_iff_measure_eq_compProd (realTimePast a)
    (measurable_observedRealTimeFuture (s : ℝ) start a n).aemeasurable
    (observedFiniteKernel ω start a n)).2
  exact map_past_observedRealTimeFuture_succ ω start hs a n

/-- Offset zero is the current position after the completed choices. -/
@[simp] theorem observedWalkSegment_zero (start : Lattice) (a n : ℕ) (C : ℕ → Choice) :
    observedWalkSegment start a n C ⟨0, by simp⟩ = walkState start C (a + 1) := by
  rfl

/-- The last observed position is the literal skeleton state at `a+n+1`. -/
theorem observedWalkSegment_last (start : Lattice) (a n : ℕ) (C : ℕ → Choice) :
    observedWalkSegment start a n C ⟨n, by simp⟩ = walkState start C (a + n + 1) := by
  change walkState start C (a + 1 + n) = walkState start C (a + n + 1)
  rw [show a + 1 + n = a + n + 1 by omega]

-- Private-helper audit hooks. The complete-root external audit checks every
-- non-private declaration; these names are deliberately checked only here,
-- where the private identifiers are directly accessible.
#check @observedWalkSegment_comp_frestrictLe
#print axioms observedWalkSegment_comp_frestrictLe
#check @realTimeFullFutureKernel_apply
#print axioms realTimeFullFutureKernel_apply

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment
