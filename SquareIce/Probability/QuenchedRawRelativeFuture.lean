/-
The whole quenched raw future after a deterministic time.

`RealTimeFullSkeleton` supplies residual gaps and the original, prefix-conditioned
choice trajectory.  This file turns that experiment into the actual path-valued
relative walk future.  On a positive-count stratum the result is an exact joint
measure disintegration; the zero-count stratum has the corresponding explicit
path law.  No unconditional spatial independence is asserted.
-/
import SquareIce.Probability.RealTimeFullSkeleton
import SquareIce.Probability.CanonicalWholeFutureIndependence
import SquareIce.Probability.ContinuousCorrectedNaturalFiltration

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.QuenchedRawRelativeFuture

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeFullSkeleton
open SquareIce.FullPlaneWalk.PostStraddleCount
open SquareIce.PoissonRestart
open SquareIce.FixedTimePoisson
open SquareIce.FixedTimePoisson.IncrementDeconditioning

/-- The actual continuous-time raw future measured from its value at `s`.
The time index retains every `u ≥ s`, not merely a finite time grid. -/
noncomputable def quenchedRawRelativeFuture (start : Lattice) (s : ℝ≥0)
    (z : RateTwoClockSpace × (ℕ → Choice)) : (Ici s) → Lattice :=
  fun u ↦ quenchedContinuousPath start z (u.1 : ℝ) -
    quenchedContinuousPath start z (s : ℝ)

/-- Reconstruct a relative walk path from residual gaps, the full original
choice sequence, and the completed count `k` at `s`. -/
noncomputable def rawRelativeFutureOfFull (s : ℝ≥0) (k : ℕ) (start : Lattice)
    (v : (ℕ → ℝ) × (ℕ → Choice)) : (Ici s) → Lattice :=
  fun u ↦ displacement start v.2
      (k + count canonicalGap (u.1 - s) v.1) - displacement start v.2 k

/-- The full path-valued conditional kernel on the `(a+1)`-count stratum.
Its walker factor is exactly the original history-dependent continuation. -/
noncomputable def rawRelativeFutureKernel (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (a : ℕ) :
    Kernel ((↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
      ((Ici s) → Lattice) :=
  (realTimeFullFutureKernel ω start a).map (rawRelativeFutureOfFull s (a + 1) start)

lemma measurable_quenchedRawRelativeFuture (start : Lattice) (s : ℝ≥0) :
    Measurable (quenchedRawRelativeFuture start s) := by
  apply measurable_pi_lambda
  intro u
  exact (measurable_subordinatedState start).comp
      (((ContinuousNaturalFiltration.measurable_realizedCount u.1).comp
        measurable_fst).prodMk measurable_snd) |>.sub
    ((measurable_subordinatedState start).comp
      (((ContinuousNaturalFiltration.measurable_realizedCount s).comp
        measurable_fst).prodMk measurable_snd))

lemma measurable_rawRelativeFutureOfFull (s : ℝ≥0) (k : ℕ) (start : Lattice) :
    Measurable (rawRelativeFutureOfFull s k start) := by
  apply measurable_pi_lambda
  intro u
  have hshift : Measurable (fun C : ℕ → Choice ↦ fun n : ℕ ↦
      displacement start C (k + n)) := by
    exact measurable_pi_lambda _ (fun n ↦
      (measurable_walkState start (k + n)).sub measurable_const)
  exact (measurable_nat_eval.comp
      (((measurable_canonicalCount (u.1 - s)).comp measurable_fst).prodMk
        (hshift.comp measurable_snd))).sub
    (((measurable_walkState start k).sub measurable_const).comp measurable_snd)

instance rawRelativeFutureKernel_isMarkov (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (a : ℕ) : IsMarkovKernel (rawRelativeFutureKernel ω start s a) :=
  Kernel.IsMarkovKernel.map _ (measurable_rawRelativeFutureOfFull s (a + 1) start)

@[simp] theorem quenchedRawRelativeFuture_at_base (start : Lattice) (s : ℝ≥0)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    quenchedRawRelativeFuture start s z ⟨s, by simp⟩ = 0 := by
  simp [quenchedRawRelativeFuture]

/-- Exact whole-path reconstruction on any good fixed-time stratum.  The
residual clock changes only the count; the walker remains the original
history-dependent square-ice skeleton. -/
theorem quenchedRawRelativeFuture_eq_rawRelativeFutureOfFull
    (start : Lattice) (s : ℝ≥0) (k : ℕ)
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (hstr : z ∈ quenchedStraddle (s : ℝ) k) :
    quenchedRawRelativeFuture start s z =
      rawRelativeFutureOfFull s k start
        ((fun i ↦ futureGap quenchedGap (s : ℝ) k i z), z.2) := by
  funext u
  change quenchedContinuousPath start z (u.1 : ℝ) -
      quenchedContinuousPath start z (s : ℝ) =
    displacement start z.2
      (k + count canonicalGap (u.1 - s)
        (fun i ↦ futureGap quenchedGap (s : ℝ) k i z)) -
      displacement start z.2 k
  have hstr' : z.1 ∈ straddleEvent canonicalGap (s : ℝ) k := hstr
  have hcount_s : count canonicalGap s z.1 = k := by
    rw [ClockBridge.canonical_count_eq_goodJumpClock_count z.1 hg]
    exact goodJumpClock_count_eq_of_quenchedStraddle z hg hstr
  have hmono : count canonicalGap s z.1 ≤ count canonicalGap u.1 z.1 := by
    rw [ClockBridge.canonical_count_eq_goodJumpClock_count z.1 hg,
      ClockBridge.canonical_count_eq_goodJumpClock_count z.1 hg]
    exact (goodJumpClock z.1 hg).monotone_count u.2
  have hsub := canonical_count_sub_eq_postStraddleGap z.1 hg s u.1 u.2 k hstr'
  rw [postStraddleGap_eq_futureGap] at hsub
  change count canonicalGap u.1 z.1 - count canonicalGap s z.1 =
    count canonicalGap (u.1 - s)
      (fun i ↦ futureGap canonicalGap (s : ℝ) k i z.1) at hsub
  have hcount_u : count canonicalGap u.1 z.1 =
      k + count canonicalGap (u.1 - s)
        (fun i ↦ futureGap canonicalGap (s : ℝ) k i z.1) := by
    rw [hcount_s] at hmono
    omega
  rw [ClockBridge.quenchedContinuousPath_eq_walkState_canonical_count
      start z.1 hg z.2 u.1,
    ClockBridge.quenchedContinuousPath_eq_walkState_canonical_count
      start z.1 hg z.2 s]
  have hgap : (fun i ↦ futureGap canonicalGap (s : ℝ) k i z.1) =
      (fun i ↦ futureGap quenchedGap (s : ℝ) k i z) := by
    funext i
    cases i <;> simp [futureGap, futureTail, overshoot, arrival,
      quenchedGap, canonicalGap]
  rw [hgap] at hcount_u
  rw [hcount_u, hcount_s]
  simp only [displacement]
  abel

private lemma ae_goodRateTwoGaps_quenched (ω : Environment) (start : Lattice) :
    ∀ᵐ z ∂independentQuenchedLaw ω start, GoodRateTwoGaps z.1 :=
  Measure.quasiMeasurePreserving_fst.ae ClockBridge.ae_goodRateTwoGaps

/-- AE reconstruction by the accepted positive-count full experiment. -/
theorem ae_quenchedRawRelativeFuture_eq_realTimeFullFuture
    (ω : Environment) (start : Lattice) {s : ℝ≥0} (a : ℕ) :
    quenchedRawRelativeFuture start s =ᵐ[
      (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]]
      (rawRelativeFutureOfFull s (a + 1) start) ∘ realTimeFullFuture (s : ℝ) a := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  have hmem : ∀ᵐ z ∂Q, z ∈ quenchedStraddle (s : ℝ) (a + 1) :=
    ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) (a + 1))
  filter_upwards [hgood, hmem] with z hg hstr
  exact quenchedRawRelativeFuture_eq_rawRelativeFutureOfFull start s (a + 1) z hg hstr

/-- AE reconstruction by the accepted empty-past experiment on the zero-count
stratum. -/
theorem ae_quenchedRawRelativeFuture_eq_initialFullFuture
    (ω : Environment) (start : Lattice) {s : ℝ≥0} :
    quenchedRawRelativeFuture start s =ᵐ[
      (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) 0]]
      (rawRelativeFutureOfFull s 0 start) ∘ initialRealTimeFullFuture (s : ℝ) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) 0]
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  have hmem : ∀ᵐ z ∂Q, z ∈ quenchedStraddle (s : ℝ) 0 :=
    ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) 0)
  filter_upwards [hgood, hmem] with z hg hstr
  exact quenchedRawRelativeFuture_eq_rawRelativeFutureOfFull start s 0 z hg hstr

/-- The clock component is the accepted whole canonical-count future, with
its common fresh-residual path law.  This theorem deliberately contains no
spatial-independence assertion. -/
theorem hasLaw_quenchedCanonicalFutureProcess_succ
    (ω : Environment) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) (a : ℕ) :
    HasLaw (fun z : RateTwoClockSpace × (ℕ → Choice) ↦ canonicalFutureProcess s z.1)
      (canonicalFutureLaw s)
      ((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]) := by
  have hclock : HasLaw (fun z : RateTwoClockSpace × (ℕ → Choice) ↦ z.1)
      (rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) (a + 1)])
      ((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]) := by
    rw [cond_independentQuenched_straddle]
    exact measurePreserving_fst.hasLaw
  simpa only [Function.comp_def] using
    (hasLaw_canonicalFutureProcess_cond_straddle
      (s := s) (NNReal.coe_pos.mpr hs) (a + 1)).fun_comp hclock

/-- **Positive-count whole raw-future disintegration.**  The left side is the
literal joint law of the actual past and the entire relative continuous-time
walk path.  The right side pushes the accepted full residual-gap /
prefix-conditioned-choice kernel through the new exact path reconstruction.
This avoids assuming a `StandardBorelSpace` instance on uncountable-index path
space, and does not make the residual walker independent of its past. -/
theorem map_past_quenchedRawRelativeFuture_succ
    (ω : Environment) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) (a : ℕ) :
    ((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]).map
        (fun z ↦ (realTimePast a z, quenchedRawRelativeFuture start s z)) =
      (((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]).map
        (realTimePast a)) ⊗ₘ rawRelativeFutureKernel ω start s a := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
  let Y := realTimeFullFuture (s : ℝ) a
  let f := rawRelativeFutureOfFull s (a + 1) start
  have hY : Measurable Y := measurable_realTimeFullFuture (s : ℝ) a
  have hf : Measurable f := measurable_rawRelativeFutureOfFull s (a + 1) start
  have hraw : quenchedRawRelativeFuture start s =ᵐ[Q] f ∘ Y :=
    ae_quenchedRawRelativeFuture_eq_realTimeFullFuture ω start a
  have hfull : Q.map (fun z ↦ (realTimePast a z, Y z)) =
      Q.map (realTimePast a) ⊗ₘ realTimeFullFutureKernel ω start a :=
    (condDistrib_ae_eq_iff_measure_eq_compProd (realTimePast a) hY.aemeasurable
      (realTimeFullFutureKernel ω start a)).mp
        (condDistrib_realTimeFullFuture_succ ω start (NNReal.coe_pos.mpr hs) a)
  have hpair : (fun z ↦ (realTimePast a z, quenchedRawRelativeFuture start s z)) =ᵐ[Q]
      (fun z ↦ (realTimePast a z, f (Y z))) := by
    filter_upwards [hraw] with z hz
    rw [hz]
    rfl
  calc
    Q.map (fun z ↦ (realTimePast a z, quenchedRawRelativeFuture start s z)) =
        Q.map (fun z ↦ (realTimePast a z, f (Y z))) := Measure.map_congr hpair
    _ = (Q.map (fun z ↦ (realTimePast a z, Y z))).map (Prod.map id f) := by
      rw [Measure.map_map (measurable_id.prodMap hf)
        ((measurable_realTimePast a).prodMk hY)]
      rfl
    _ = (Q.map (realTimePast a) ⊗ₘ realTimeFullFutureKernel ω start a).map
        (Prod.map id f) := by rw [hfull]
    _ = Q.map (realTimePast a) ⊗ₘ (realTimeFullFutureKernel ω start a).map f := by
      rw [Measure.compProd_map hf]
    _ = Q.map (realTimePast a) ⊗ₘ rawRelativeFutureKernel ω start s a := rfl

/-- **Zero-count whole raw-future law.**  The initial stratum has no completed
choice prefix; its residual gaps and original skeleton have the accepted
product law, mapped through the same path-valued reconstruction. -/
theorem hasLaw_quenchedRawRelativeFuture_zero
    (ω : Environment) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) :
    HasLaw (quenchedRawRelativeFuture start s)
      ((rateTwoGapLaw.prod (skeletonLaw ω start)).map
        (rawRelativeFutureOfFull s 0 start))
      ((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) 0]) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) 0]
  let Y := initialRealTimeFullFuture (s : ℝ)
  let f := rawRelativeFutureOfFull s 0 start
  have hY : Measurable Y := measurable_initialRealTimeFullFuture (s : ℝ)
  have hf : Measurable f := measurable_rawRelativeFutureOfFull s 0 start
  have hfull : HasLaw Y (rateTwoGapLaw.prod (skeletonLaw ω start)) Q :=
    hasLaw_initialRealTimeFullFuture_zero ω start (NNReal.coe_pos.mpr hs)
  have hraw : quenchedRawRelativeFuture start s =ᵐ[Q] f ∘ Y :=
    ae_quenchedRawRelativeFuture_eq_initialFullFuture ω start
  refine ⟨(measurable_quenchedRawRelativeFuture start s).aemeasurable, ?_⟩
  calc
    Q.map (quenchedRawRelativeFuture start s) = Q.map (f ∘ Y) := Measure.map_congr hraw
    _ = (Q.map Y).map f := (AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hY.aemeasurable).symm
    _ = (rateTwoGapLaw.prod (skeletonLaw ω start)).map f := by rw [hfull.map_eq]

end

end SquareIce.FullPlaneWalk.QuenchedRawRelativeFuture
