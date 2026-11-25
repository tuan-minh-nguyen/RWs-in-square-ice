import SquareIce.Probability.RealTimeFullSkeleton
import SquareIce.Probability.RealTimePreStoppingBridge
import SquareIce.Probability.PhysicalOccupationBracket

/-!
# Fixed-stratum second moment of the actual raw walker/corrector innovation

On a positive real-time straddle, the completed raw innovation contains the
actual unit-step walker displacement, the bounded-corrector novelty, and the
continuous drift.  Given the genuine gap/choice past, its exact second moment
is the outgoing corrected-jump second moment plus `age² + 1/4` times the
squared current drift.  The quarter is the residual exponential variance; the
age term is not discarded.  The full history-dependent future kernel is used
for the final conditional statement.  No spatial future independence,
continuous-time bracket, or mesh limit is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.RealTimeWalkerSecondMoment

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeFullSkeleton
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FixedTimePoisson
open SquareIce.PoissonRestart

/-- Exact conditional second-moment density on a positive real-time straddle.
The first term is the genuine outgoing walker-plus-corrector novelty energy;
the age and residual-clock contributions multiply the same current drift. -/
noncomputable def realTimeNextSecondMoment (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s : ℝ) {a : ℕ}
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) : ℝ :=
  (∫ c, Complex.normSq (nextCorrectedIncrement i F ω start p.2 c)
      ∂nextChoiceKernel ω start a p.2) +
    ((realTimeCurrentAge s p.1) ^ 2 + 1 / 4 : ℝ) *
      Complex.normSq
        (continuousCorrectedDrift i F ω start (prefixChoices p.2) (a + 1))

lemma realTimeNextSecondMoment_nonneg (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s : ℝ) {a : ℕ}
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) :
    0 ≤ realTimeNextSecondMoment i F ω start s p := by
  unfold realTimeNextSecondMoment
  exact add_nonneg (integral_nonneg fun c => Complex.normSq_nonneg _)
    (mul_nonneg (by positivity) (Complex.normSq_nonneg _))

private lemma integrable_normSq_sub_const_of_integral_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : Ω → ℂ} (m : ℂ) (hI : Integrable I μ)
    (hI2 : Integrable (fun z => Complex.normSq (I z)) μ)
    (hmean : (∫ z, I z ∂μ) = 0) :
    (∫ z, Complex.normSq (I z - m) ∂μ) =
      (∫ z, Complex.normSq (I z) ∂μ) + Complex.normSq m := by
  have hQ : Integrable (fun z => I z * conj m) μ := hI.mul_const _
  have hQzero : (∫ z, I z * conj m ∂μ) = 0 := by
    rw [integral_mul_const, hmean, zero_mul]
  have hQre : (∫ z, (I z * conj m).re ∂μ) = 0 := by
    calc
      _ = (∫ z, I z * conj m ∂μ).re := integral_re (𝕜 := ℂ) hQ
      _ = 0 := by rw [hQzero]; rfl
  have hcross : Integrable (fun z => 2 * (I z * conj m).re) μ := hQ.re.const_mul 2
  simp_rw [Complex.normSq_sub]
  have hsub := integral_sub (μ := μ)
    (f := fun z => Complex.normSq (I z) + Complex.normSq m)
    (g := fun z => 2 * (I z * conj m).re) (hI2.add (integrable_const _)) hcross
  have hadd := integral_add (μ := μ) (f := fun z => Complex.normSq (I z))
    (g := fun _ => Complex.normSq m) hI2 (integrable_const _)
  rw [hsub, hadd, integral_const, probReal_univ, one_smul,
    integral_const_mul, hQre]
  ring

private lemma memLp_completedInnovation_realTimeNextKernel
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {a : ℕ}
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) :
    MemLp (fun y : ℝ × Choice => completedJumpNextInnovation i F ω start
      ((fun _ : ↥(Finset.Iic a) => (0 : ℝ), p.2), y)) 2
      (realTimeNextKernel ω start a p) := by
  let d : ℂ := continuousCorrectedDrift i F ω start (prefixChoices p.2) (a + 1)
  let J : Choice → ℂ := nextCorrectedIncrement i F ω start p.2
  let ν : Measure Choice := nextChoiceKernel ω start a p.2
  have hJ0 : MemLp J 2 ν := MemLp.of_bound
    (measurable_of_countable _).aestronglyMeasurable (completedJumpScalarBound F)
    (ae_of_all _ fun c => norm_nextCorrectedIncrement_le' i F ω start p.2 c)
  have hJ : MemLp (fun y : ℝ × Choice => J y.2) 2
      ((expMeasure (2 : ℝ)).prod ν) := hJ0.comp_snd _
  have hH : MemLp (fun y : ℝ × Choice => rateTwoCenteredValue y.1 * d) 2
      ((expMeasure (2 : ℝ)).prod ν) :=
    (memLp_rateTwoCenteredValue.mul_const d).comp_fst ν
  have hK : realTimeNextKernel ω start a p = (expMeasure (2 : ℝ)).prod ν := by
    rw [realTimeNextKernel, Kernel.prod_apply]
    rfl
  rw [hK]
  change MemLp (fun y : ℝ × Choice => J y.2 + rateTwoCenteredValue y.1 * d) 2
    ((expMeasure (2 : ℝ)).prod ν)
  exact hJ.add hH

/-- **Exact raw second moment against the real-time residual/choice kernel.**
Subtracting the deterministic age--drift from the centred completed innovation
adds its square; the mixed term vanishes by the proved conditional centring. -/
theorem integral_realTimeNextRawInnovation_normSq
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) {a : ℕ}
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) :
    (∫ y, Complex.normSq (realTimeNextRawInnovation i F ω start s (p, y))
      ∂realTimeNextKernel ω start a p) = realTimeNextSecondMoment i F ω start s p := by
  let dummy : ((j : ↥(Finset.Iic a)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice) :=
    (fun _ => 0, p.2)
  let I : ℝ × Choice → ℂ := fun y => completedJumpNextInnovation i F ω start (dummy, y)
  let d : ℂ := continuousCorrectedDrift i F ω start (prefixChoices p.2) (a + 1)
  let m : ℂ := (realTimeCurrentAge s p.1 : ℂ) * d
  have hraw (y : ℝ × Choice) : realTimeNextRawInnovation i F ω start s (p, y) = I y - m := by
    unfold realTimeNextRawInnovation realTimeNextCorrection
    dsimp [I, m, d, dummy]
    unfold completedJumpNextInnovation
    ring
  have hK : realTimeNextKernel ω start a p = completedJumpNextKernel ω start a dummy := by
    rw [realTimeNextKernel, completedJumpNextKernel]
    simp only [Kernel.prod_apply, Kernel.const_apply, Kernel.prodMkLeft_apply]
    rfl
  have hmem : MemLp I 2 (realTimeNextKernel ω start a p) := by
    exact memLp_completedInnovation_realTimeNextKernel i F ω start p
  have hI : Integrable I (realTimeNextKernel ω start a p) := hmem.integrable one_le_two
  have hI2 : Integrable (fun y => Complex.normSq (I y)) (realTimeNextKernel ω start a p) := by
    have h := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
    simpa only [Complex.normSq_eq_norm_sq] using h
  have hmean : (∫ y, I y ∂realTimeNextKernel ω start a p) = 0 := by
    rw [hK]
    exact integral_completedJumpNextInnovation i F ω start dummy
  calc
    _ = ∫ y, Complex.normSq (I y - m) ∂realTimeNextKernel ω start a p := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        simp only
        rw [hraw y]
    _ = (∫ y, Complex.normSq (I y) ∂realTimeNextKernel ω start a p) +
        Complex.normSq m :=
      integrable_normSq_sub_const_of_integral_eq_zero m hI hI2 hmean
    _ = completedJumpNextSecondMoment i F ω start dummy + Complex.normSq m := by
      rw [hK]
      exact congrArg (· + Complex.normSq m)
        (integral_completedJumpNextInnovation_normSq i F ω start dummy)
    _ = realTimeNextSecondMoment i F ω start s p := by
      unfold completedJumpNextSecondMoment realTimeNextSecondMoment
      dsimp [m, d, dummy]
      rw [Complex.normSq_mul]
      simp only [Complex.normSq_ofReal]
      ring

/-- The raw innovation read from the entire future experiment.  Only its
immediate residual/choice marginal is used; the remaining coordinates retain
the original history-dependent trajectory law. -/
private def realTimeFullRawInnovation (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s : ℝ) {a : ℕ}
    (q : ((↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) ×
      ((ℕ → ℝ) × (ℕ → Choice))) : ℂ :=
  realTimeNextRawInnovation i F ω start s (q.1, realTimeImmediateOfFull a q.2)

private lemma stronglyMeasurable_realTimeFullRawInnovation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) {a : ℕ} : StronglyMeasurable
      (realTimeFullRawInnovation i F ω start s (a := a)) := by
  apply (stronglyMeasurable_realTimeNextRawInnovation i F ω start s).comp_measurable
  exact measurable_fst.prodMk ((measurable_realTimeImmediateOfFull a).comp measurable_snd)

private lemma realTimeFullRawInnovation_apply
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) {a : ℕ} (z : RateTwoClockSpace × (ℕ → Choice)) :
    realTimeFullRawInnovation i F ω start s
      (realTimePast a z, realTimeFullFuture s a z) =
      rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1) := by
  unfold realTimeFullRawInnovation
  rw [realTimeImmediateOfFull_apply]
  exact realTimeNextRawInnovation_apply i F ω start s z

private lemma integral_realTimeFullRawInnovation_normSq
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) {a : ℕ}
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) :
    (∫ u, Complex.normSq (realTimeFullRawInnovation i F ω start s (p, u))
      ∂realTimeFullFutureKernel ω start a p) = realTimeNextSecondMoment i F ω start s p := by
  let K : Measure ((ℕ → ℝ) × (ℕ → Choice)) := realTimeFullFutureKernel ω start a p
  let g : ℝ × Choice → ℝ := fun y =>
    Complex.normSq (realTimeNextRawInnovation i F ω start s (p, y))
  have hmap : K.map (realTimeImmediateOfFull a) = realTimeNextKernel ω start a p := by
    change (realTimeFullFutureKernel ω start a p).map (realTimeImmediateOfFull a) = _
    rw [← Kernel.map_apply _ (measurable_realTimeImmediateOfFull a),
      map_realTimeFullFutureKernel_immediate]
  have hgm : StronglyMeasurable g := by
    apply Complex.continuous_normSq.comp_stronglyMeasurable
    apply (stronglyMeasurable_realTimeNextRawInnovation i F ω start s).comp_measurable
    exact measurable_const.prodMk measurable_id
  have hg : AEStronglyMeasurable g (K.map (realTimeImmediateOfFull a)) := by
    rw [hmap]
    exact hgm.aestronglyMeasurable
  calc
    _ = ∫ u, g (realTimeImmediateOfFull a u) ∂K := by rfl
    _ = ∫ y, g y ∂K.map (realTimeImmediateOfFull a) :=
      (integral_map (measurable_realTimeImmediateOfFull a).aemeasurable hg).symm
    _ = realTimeNextSecondMoment i F ω start s p := by
      rw [hmap]
      exact integral_realTimeNextRawInnovation_normSq i F ω start s p

/-- **Conditional raw walker/corrector second moment on a fixed straddle.**
Given all completed gaps and choices through `a`, the next raw innovation has
second moment `realTimeNextSecondMoment`.  The proof uses the conditional law
of the full future experiment and then takes only its immediate marginal; no
independence of the spatial future from the past is asserted. -/
theorem condExp_normSq_realTimeRawInnovation_succ
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} (hs : 0 < s) (a : ℕ) :
    ((independentQuenchedLaw ω start)[|quenchedStraddle s (a + 1)])[
      fun z => Complex.normSq
        (rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1)) |
        MeasurableSpace.comap (realTimePast a) inferInstance] =ᵐ[
      (independentQuenchedLaw ω start)[|quenchedStraddle s (a + 1)]]
      fun z => realTimeNextSecondMoment i F ω start s (realTimePast a z) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle s (a + 1)]
  let X := realTimePast a
  let Y := realTimeFullFuture s a
  let H := fun q => Complex.normSq
    (realTimeFullRawInnovation i F ω start s (a := a) q)
  have hfun : (fun z : RateTwoClockSpace × (ℕ → Choice) => Complex.normSq
      (rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1))) =
      (fun z => H (X z, Y z)) := by
    funext z
    exact congrArg Complex.normSq (realTimeFullRawInnovation_apply i F ω start s z).symm
  have hfi : Integrable (fun z => H (X z, Y z)) Q := by
    rw [← hfun]
    exact integrable_cond_of_integrable (quenchedStraddle_ne_zero ω start hs (a + 1))
      (integrable_normSq_rawContinuousDynkinInnovation i F ω start (a + 1))
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := Q) (X := X) (Y := Y) (f := H)
    (measurable_realTimePast a) (measurable_realTimeFullFuture s a).aemeasurable
    (Complex.continuous_normSq.comp_stronglyMeasurable
      (stronglyMeasurable_realTimeFullRawInnovation i F ω start s)) hfi
  have hdist : condDistrib Y X Q =ᵐ[Q.map X] realTimeFullFutureKernel ω start a :=
    condDistrib_realTimeFullFuture_succ ω start hs a
  have hdist' : ∀ᵐ z ∂Q, condDistrib Y X Q (X z) =
      realTimeFullFutureKernel ω start a (X z) :=
    ae_of_ae_map (measurable_realTimePast a).aemeasurable hdist
  rw [hfun]
  change Q[fun z => H (X z, Y z) | MeasurableSpace.comap X inferInstance] =ᵐ[Q]
    fun z => realTimeNextSecondMoment i F ω start s (X z)
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk]
  exact integral_realTimeFullRawInnovation_normSq i F ω start s (X z)

end

end SquareIce.FullPlaneWalk.RealTimeWalkerSecondMoment
