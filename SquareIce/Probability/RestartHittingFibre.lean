import SquareIce.Probability.FiniteGridFirstBridgeCorrector
import Mathlib.Probability.Independence.Integration

/-!
# Fixed-time future independence on actual corrected-path hitting fibres

The remaining future clock is independent of the whole continuous corrected
path through a deterministic time.  The proof uses the literal strict
clock/choice prefix on each arrival straddle and the independent quenched
clock/skeleton product.  It does not assume an optional strong-Markov theorem.
-/

open Filter Function MeasurableSpace MeasureTheory Set ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel Preorder
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.ArrivalPointProcess
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FixedTimePoisson
open SquareIce.FixedTimePoisson.IncrementDeconditioning
open SquareIce.FullPlaneWalk.PostStraddleCount
open SquareIce.PoissonRestart

/-- The actual lag of the AE-realized rate-two clock. -/
noncomputable def realizedClockLag (s δ : ℝ≥0) (z : QuenchedSpace) : ℕ :=
  realizedCount z.1 (s + δ) - realizedCount z.1 s

lemma measurable_realizedClockLag (s δ : ℝ≥0) : Measurable (realizedClockLag s δ) := by
  exact ((measurable_realizedCount (s + δ)).comp measurable_fst).sub
    ((measurable_realizedCount s).comp measurable_fst)

/-- On a positive fixed straddle, the actual lag has the rate-two Poisson law. -/
theorem hasLaw_realizedClockLag_cond_quenchedStraddle
    (ω : Environment) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) (δ : ℝ≥0) (k : ℕ) :
    HasLaw (realizedClockLag s δ) (poissonMeasure ((2 : ℝ≥0) * δ))
      ((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]) := by
  let Qc := rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k]
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
  let _ : IsProbabilityMeasure Qc :=
    ProbabilityTheory.cond_isProbabilityMeasure (straddle_clock_ne_zero (s.coe_pos.mpr hs) k)
  have hclock : HasLaw (fun z : QuenchedSpace ↦ z.1) Qc Q := by
    rw [show Q = Qc.prod (skeletonLaw ω start) from
      cond_independentQuenched_straddle ω start (s : ℝ) k]
    exact measurePreserving_fst.hasLaw
  have hbase := (hasLaw_actual_countIncrement_cond_straddle hs
    (le_add_of_nonneg_right (zero_le : 0 ≤ δ)) k).fun_comp hclock
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  have heq : (fun z : QuenchedSpace ↦
      count canonicalGap (s + δ) z.1 - count canonicalGap s z.1) =ᵐ[Q]
      realizedClockLag s δ := by
    filter_upwards [hgood] with z hz
    exact congrArg₂ (· - ·)
      (canonicalCount_eq_realizedCount_of_good z.1 hz (s + δ))
      (canonicalCount_eq_realizedCount_of_good z.1 hz s)
  have h := hbase.congr heq.symm
  simpa only [Q, Qc, add_tsub_cancel_left, realizedClockLag] using h

/-- A statistic of the strict clock prefix and the skeleton is independent of
whole residual gaps on a fixed positive straddle. -/
theorem indepFun_prefixSkeletonStatistic_futureGap_cond_straddle
    {𝓧 : Type*} [MeasurableSpace 𝓧]
    (ω : Environment) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) (k : ℕ)
    (G : ((↥(Finset.range k) → ℝ) × (ℕ → Choice)) → 𝓧) (hG : Measurable G) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
    IndepFun (fun z ↦ G (gapPrefix quenchedGap k z, z.2))
      (fun z i ↦ futureGap quenchedGap (s : ℝ) k i z) Q := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
  let V : QuenchedSpace → (↥(Finset.range k) → ℝ) := gapPrefix quenchedGap k
  let U : QuenchedSpace → (ℕ → ℝ) := fun z i ↦ futureGap quenchedGap (s : ℝ) k i z
  have hVm : Measurable V := measurable_gapPrefix measurable_quenchedGap k
  have hUm : Measurable U := measurable_pi_lambda _ (fun i ↦
    measurable_futureGap measurable_quenchedGap (s : ℝ) k i)
  have hVU : IndepFun V U Q := by
    exact indepFun_gapPrefix_futureGap_cond_straddle (by norm_num)
      (s.coe_pos.mpr hs) measurable_quenchedGap (hasLaw_quenchedGap ω start)
      (iIndepFun_quenchedGap ω start) k
  let _ : IsProbabilityMeasure (rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k]) :=
    ProbabilityTheory.cond_isProbabilityMeasure (straddle_clock_ne_zero (s.coe_pos.mpr hs) k)
  have hclockSkeleton : IndepFun (fun z : QuenchedSpace ↦ z.1) (fun z ↦ z.2) Q := by
    rw [show Q = (rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k]).prod
      (skeletonLaw ω start) from
        cond_independentQuenched_straddle ω start (s : ℝ) k]
    exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  let H : RateTwoClockSpace → (ℕ → ℝ) × (↥(Finset.range k) → ℝ) := fun g ↦
    ((fun i ↦ futureGap canonicalGap (s : ℝ) k i g), gapPrefix canonicalGap k g)
  have hH : Measurable H := by
    apply Measurable.prodMk
    · exact measurable_pi_lambda _ (fun i ↦
        measurable_futureGap measurable_canonicalGap (s : ℝ) k i)
    · exact measurable_gapPrefix measurable_canonicalGap k
  have hjoint : IndepFun (fun z ↦ (U z, V z)) (fun z : QuenchedSpace ↦ z.2) Q := by
    have heq : (fun z ↦ (U z, V z)) = (fun z ↦ H z.1) := by
      funext z
      rcases z with ⟨g, C⟩
      apply Prod.ext
      · funext j
        cases j <;> rfl
      · funext j
        rfl
    rw [heq]
    simpa only [Function.comp_def, id_eq] using
      hclockSkeleton.comp (φ := H) (ψ := id) hH measurable_id
  have hmain : IndepFun U (fun z ↦ (V z, z.2)) Q :=
    indepFun_prodMk_right_of_indepFun hUm hVm measurable_snd hVU.symm hjoint
  exact hmain.symm.comp (φ := G) (ψ := id) hG measurable_id

/-- The full corrected spatial past is independent of the whole residual gap
sequence on every positive-time fixed straddle. -/
theorem indepFun_correctedPastPath_futureGap_cond_straddle
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
    IndepFun (correctedPastPath i F ω start s)
      (fun z j ↦ futureGap quenchedGap (s : ℝ) k j z) Q := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  have hstr : ∀ᵐ z ∂Q, z ∈ quenchedStraddle (s : ℝ) k :=
    ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) k)
  cases k with
  | zero =>
      let G : ((↥(Finset.range 0) → ℝ) × (ℕ → Choice)) → (Set.Iic s → ℂ) :=
        fun _ t ↦ -(t.1 : ℂ) * (drift i (translate start ω) +
          complexEnvironmentGenerator F.toFun (translate start ω))
      have hGm : Measurable G := by
        apply measurable_pi_lambda
        intro t
        fun_prop
      have h := indepFun_prefixSkeletonStatistic_futureGap_cond_straddle
        (𝓧 := Set.Iic s → ℂ) ω start hs 0 G hGm
      apply h.congr _ Filter.EventuallyEq.rfl
      filter_upwards [hgood, hstr] with z hg hz
      have hz' : z ∈ goodRealTimeStratum s 0 := ⟨hz, hg⟩
      simpa only [G] using
        (correctedPastPath_eq_initial_on_zero_stratum i F ω start hz').symm
  | succ a =>
      let G : ((↥(Finset.range (a + 1)) → ℝ) × (ℕ → Choice)) → (Set.Iic s → ℂ) :=
        fun p t ↦ prefixCorrectedValue i F ω start a (p.1, frestrictLe a p.2) t.1
      have hGm : Measurable G := by
        apply measurable_pi_lambda
        intro t
        exact (measurable_prefixCorrectedValue i F ω start a t.1).comp
          (measurable_fst.prodMk ((measurable_frestrictLe a).comp measurable_snd))
      have h := indepFun_prefixSkeletonStatistic_futureGap_cond_straddle
        (𝓧 := Set.Iic s → ℂ) ω start hs (a + 1) G hGm
      apply h.congr _ Filter.EventuallyEq.rfl
      filter_upwards [hgood, hstr] with z hg hz
      have hz' : z ∈ goodRealTimeStratum s (a + 1) := ⟨hz, hg⟩
      simpa only [G, RealTimeStrongMarkov.realTimePast] using
        (correctedPastPath_eq_prefix_on_stratum i F ω start hz').symm

/-- Conditional independence of the actual corrected past and the actual lag. -/
theorem indepFun_correctedPastPath_realizedClockLag_cond_straddle
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (δ : ℝ≥0) (k : ℕ) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
    IndepFun (correctedPastPath i F ω start s) (realizedClockLag s δ) Q := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
  have h := (indepFun_correctedPastPath_futureGap_cond_straddle
    i F ω start hs k).comp (ψ := fun u : (ℕ → ℝ) ↦ count canonicalGap δ u)
      measurable_id (measurable_count measurable_canonicalGap δ)
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  have hstr : ∀ᵐ z ∂Q, z ∈ quenchedStraddle (s : ℝ) k :=
    ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) k)
  apply h.congr Filter.EventuallyEq.rfl
  filter_upwards [hgood, hstr] with z hg hz
  have hg' : ArrivalCount.GoodPath quenchedGap z := ⟨hg.positive, hg.unbounded⟩
  have hdict := count_sub_eq_postStraddleGap quenchedGap z hg' s (s + δ)
    (le_add_of_nonneg_right (zero_le : 0 ≤ δ)) k hz
  simp only [Function.comp_apply, realizedClockLag]
  rw [← canonicalCount_eq_realizedCount_of_good z.1 hg (s + δ),
    ← canonicalCount_eq_realizedCount_of_good z.1 hg s]
  rw [postStraddleGap_eq_futureGap, add_tsub_cancel_left] at hdict
  exact hdict.symm

/-- Deterministic-time independence of the whole actual corrected spatial past
and the actual post-time clock lag. -/
theorem indepFun_correctedPastPath_realizedClockLag
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) :
    IndepFun (correctedPastPath i F ω start s) (realizedClockLag s δ)
      (independentQuenchedLaw ω start) := by
  by_cases hs : s = 0
  · subst s
    have hconst : correctedPastPath i F ω start 0 =
        (fun (_ : QuenchedSpace) (_ : Set.Iic (0 : ℝ≥0)) ↦ (0 : ℂ)) := by
      funext z t
      have ht : t.1 = 0 := le_antisymm t.2 zero_le
      simp [correctedPastPath, ht]
    rw [hconst]
    exact indepFun_const_left _ _
  · have hspos : 0 < s := pos_iff_ne_zero.mpr hs
    exact indepFun_of_conditional_aePartition
      (measurable_correctedPastPath i F ω start s) (measurable_realizedClockLag s δ)
      (fun k ↦ measurableSet_quenchedStraddle (s : ℝ) k)
      (quenchedStraddle_aePartition ω start s).1
      (quenchedStraddle_aePartition ω start s).2
      (fun k _ ↦ hasLaw_realizedClockLag_cond_quenchedStraddle ω start hspos δ k)
      (fun k _ ↦ indepFun_correctedPastPath_realizedClockLag_cond_straddle
        i F ω start hspos δ k)

end
end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel Preorder
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.ArrivalPointProcess
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FixedTimePoisson
open SquareIce.FixedTimePoisson.IncrementDeconditioning
open SquareIce.FullPlaneWalk.PostStraddleCount
open SquareIce.PoissonRestart

/-- Exact fibre of a finite-grid hitting time, using only spatial values at grid
points strictly before the value and, for a nonterminal fibre, at the value. -/
private lemma finiteGridHittingTime_eq_coe_iff_past
    {Ω : Type*} (X : ℝ≥0 → Ω → ℂ) (A : Set ℂ) (S : ℝ≥0)
    (grid : Finset ℝ≥0) (r : ℝ≥0) (z : Ω) :
    finiteGridHittingTime X A S grid z = (r : WithTop ℝ≥0) ↔
      r ≤ S ∧ (∀ t ∈ grid, t < r → X t z ∉ A) ∧
        (r = S ∨ (r ∈ grid ∧ X r z ∈ A)) := by
  classical
  constructor
  · intro h
    have hrSc : (r : WithTop ℝ≥0) ≤ (S : WithTop ℝ≥0) := by
      rw [← h]
      exact finiteGridHittingTime_le X A S grid z
    have hrS : r ≤ S := WithTop.coe_le_coe.mp hrSc
    have hprior : ∀ t ∈ grid, t < r → X t z ∉ A := by
      intro t ht htr hhit
      have hle := finiteGridHittingTime_le_of_mem X A S ht hhit
      rw [h] at hle
      exact (not_le_of_gt (WithTop.coe_lt_coe.mpr htr)) hle
    refine ⟨hrS, hprior, ?_⟩
    by_cases hr : r = S
    · exact Or.inl hr
    · apply Or.inr
      have hle : finiteGridHittingTime X A S grid z ≤ (r : WithTop ℝ≥0) := le_of_eq h
      rw [finiteGridHittingTime_le_iff] at hle
      rcases hle with hS | ⟨t, ht, htr, hhit⟩
      · exfalso
        apply hr
        exact le_antisymm hrS (WithTop.coe_le_coe.mp hS)
      · have htr' : t = r := by
          apply le_antisymm (WithTop.coe_le_coe.mp htr)
          exact le_of_not_gt (fun hrt ↦ hprior t ht hrt hhit)
        subst t
        exact ⟨ht, hhit⟩
  · rintro ⟨hrS, hprior, hbranch⟩
    let hits := grid.filter (fun t ↦ X t z ∈ A)
    have hbelow : ∀ t ∈ hits, (r : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by
      intro t ht
      apply WithTop.coe_le_coe.mpr
      apply le_of_not_gt
      intro htr
      exact hprior t (Finset.mem_filter.mp ht).1 htr (Finset.mem_filter.mp ht).2
    by_cases hr : r = S
    · subst r
      have hmin : (S : WithTop ℝ≥0) ≤ hits.min := Finset.le_min hbelow
      change min (S : WithTop ℝ≥0) hits.min = (S : WithTop ℝ≥0)
      exact min_eq_left hmin
    · rcases hbranch with hrS' | ⟨hrgrid, hrhit⟩
      · exact (hr hrS').elim
      · have hrmem : r ∈ hits := Finset.mem_filter.mpr ⟨hrgrid, hrhit⟩
        have hmin : hits.min = (r : WithTop ℝ≥0) := by
          apply le_antisymm (Finset.min_le hrmem)
          exact Finset.le_min hbelow
        have hrSc : (r : WithTop ℝ≥0) ≤ (S : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hrS
        simp only [finiteGridHittingTime, show grid.filter (fun s ↦ X s z ∈ A) = hits from rfl,
          hmin, min_eq_right hrSc]

/-- Every value fibre of the literal corrected finite-grid hitting time is
measurable in the corrected path's own past at that value. -/
theorem measurableSet_correctedFiniteGridHittingTime_eq_past
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) (r : ℝ≥0) :
    MeasurableSet[correctedPastSigma i F ω start r]
      {z | correctedFiniteGridHittingTime i F ω start A S grid z = (r : WithTop ℝ≥0)} := by
  classical
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z ↦
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  have hchar (z : QuenchedSpace) :
      correctedFiniteGridHittingTime i F ω start A S grid z = (r : WithTop ℝ≥0) ↔
        r ≤ S ∧ (∀ t ∈ grid, t < r → X t z ∉ A) ∧
          (r = S ∨ (r ∈ grid ∧ X r z ∈ A)) := by
    exact finiteGridHittingTime_eq_coe_iff_past X A S grid r z
  have hmX (t : ℝ≥0) (ht : t ≤ r) : Measurable[correctedPastSigma i F ω start r] (X t) := by
    exact (measurable_pi_apply (⟨t, ht⟩ : Set.Iic r)).comp
      (measurable_correctedPastPath_own i F ω start r)
  by_cases hrS : r ≤ S
  · by_cases hr : r = S
    · subst r
      have hset : {z | correctedFiniteGridHittingTime i F ω start A S grid z =
          (S : WithTop ℝ≥0)} =
          ⋂ t ∈ grid.filter (fun t ↦ t < S), (X t) ⁻¹' Aᶜ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Set.mem_preimage,
          Set.mem_compl_iff]
        rw [hchar]
        simp
      rw [hset]
      apply MeasurableSet.biInter (grid.filter (fun t ↦ t < S)).countable_toSet
      intro t ht
      exact (hmX t (Finset.mem_filter.mp ht).2.le) hA.compl
    · by_cases hrgrid : r ∈ grid
      · have hset : {z | correctedFiniteGridHittingTime i F ω start A S grid z =
            (r : WithTop ℝ≥0)} =
            (X r) ⁻¹' A ∩ ⋂ t ∈ grid.filter (fun t ↦ t < r), (X t) ⁻¹' Aᶜ := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
            Finset.mem_filter, Set.mem_compl_iff]
          rw [hchar]
          simp [hrS, hr, hrgrid]
          tauto
        rw [hset]
        apply MeasurableSet.inter
        · exact hmX r le_rfl hA
        · apply MeasurableSet.biInter (grid.filter (fun t ↦ t < r)).countable_toSet
          intro t ht
          exact (hmX t (Finset.mem_filter.mp ht).2.le) hA.compl
      · have hset : {z | correctedFiniteGridHittingTime i F ω start A S grid z =
            (r : WithTop ℝ≥0)} = ∅ := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rw [hchar]
          simp [hrS, hr, hrgrid]
        rw [hset]
        exact @MeasurableSet.empty QuenchedSpace (correctedPastSigma i F ω start r)
  · have hset : {z | correctedFiniteGridHittingTime i F ω start A S grid z =
        (r : WithTop ℝ≥0)} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [hchar]
      simp [hrS]
    rw [hset]
    exact @MeasurableSet.empty QuenchedSpace (correctedPastSigma i F ω start r)

end
end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel Preorder
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.ArrivalPointProcess
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FixedTimePoisson
open SquareIce.FixedTimePoisson.IncrementDeconditioning
open SquareIce.FullPlaneWalk.PostStraddleCount
open SquareIce.PoissonRestart

/-- Unconditional rate-two Poisson law of the actual clock lag. -/
theorem hasLaw_realizedClockLag
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    HasLaw (realizedClockLag s δ) (poissonMeasure ((2 : ℝ≥0) * δ))
      (independentQuenchedLaw ω start) := by
  have h := hasLaw_quenchedRealizedIncrement_of_canonical ω start s (s + δ)
    (hasLaw_canonical_count_sub s (s + δ)
      (le_add_of_nonneg_right (zero_le : 0 ≤ δ)))
  change HasLaw (fun z : QuenchedSpace ↦ realizedCount z.1 (s + δ) - realizedCount z.1 s)
    (poissonMeasure ((2 : ℝ≥0) * δ)) (independentQuenchedLaw ω start)
  simpa only [add_tsub_cancel_left] using h

private lemma integrable_nat_sq_poisson_rateTwo_restart (δ : ℝ≥0) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (poissonMeasure ((2 : ℝ≥0) * δ)) := by
  rw [ProbabilityTheory.integrable_poissonMeasure_iff]
  apply (SquareIce.summable_nat_sq_mul_rateTwoPoissonWeight (δ : ℝ)).congr
  intro n
  rw [Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
  simp only [SquareIce.rateTwoPoissonWeight, NNReal.coe_mul, NNReal.coe_ofNat]
  ring

/-- Exact second moment of the actual clock lag. -/
theorem integral_realizedClockLag_sq
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    (∫ z : QuenchedSpace, ((realizedClockLag s δ z : ℕ) : ℝ) ^ 2
      ∂independentQuenchedLaw ω start) = (2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ) := by
  have hN := hasLaw_realizedClockLag ω start s δ
  calc
    _ = ∫ n : ℕ, (n : ℝ) ^ 2 ∂poissonMeasure ((2 : ℝ≥0) * δ) := by
      exact hN.integral_comp
        (measurable_of_countable (fun n : ℕ ↦ (n : ℝ) ^ 2)).aestronglyMeasurable
    _ = ∑' n : ℕ, (n : ℝ) ^ 2 * SquareIce.rateTwoPoissonWeight (δ : ℝ) n := by
      rw [ProbabilityTheory.integral_poissonMeasure'
        (integrable_nat_sq_poisson_rateTwo_restart δ)]
      apply tsum_congr
      intro n
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, SquareIce.rateTwoPoissonWeight,
        smul_eq_mul]
      ring
    _ = _ := SquareIce.tsum_nat_sq_mul_rateTwoPoissonWeight _

/-- Squared-lag integration over any event in the actual corrected spatial past
factors against the event's mass. -/
theorem setIntegral_realizedClockLag_sq_of_correctedPast
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (E : Set QuenchedSpace)
    (hE : MeasurableSet[correctedPastSigma i F ω start s] E) :
    (∫ z in E, ((realizedClockLag s δ z : ℕ) : ℝ) ^ 2
      ∂independentQuenchedLaw ω start) =
      (independentQuenchedLaw ω start).real E * ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) := by
  have hInd : Indep (correctedPastSigma i F ω start s)
      (MeasurableSpace.comap (realizedClockLag s δ) inferInstance)
      (independentQuenchedLaw ω start) := by
    exact (IndepFun_iff_Indep (correctedPastPath i F ω start s) (realizedClockLag s δ)
      (independentQuenchedLaw ω start)).mp
      (indepFun_correctedPastPath_realizedClockLag i F ω start s δ)
  calc
    _ = (independentQuenchedLaw ω start).real E *
        ∫ z : QuenchedSpace, ((realizedClockLag s δ z : ℕ) : ℝ) ^ 2
          ∂independentQuenchedLaw ω start := by
      exact Indep.setIntegral_eq_mul (correctedPastSigma_le i F ω start s) hInd
        (measurable_realizedClockLag s δ).aemeasurable hE
        (measurable_of_countable (fun n : ℕ ↦ (n : ℝ) ^ 2)).aestronglyMeasurable
    _ = _ := by rw [integral_realizedClockLag_sq]

/-- **Exact hitting-fibre clock second moment.**  The fibre is the literal value
fibre of the original corrected finite-grid hitting time, not a gap-prefix
surrogate or an independent-fibre construction. -/
theorem setIntegral_realizedClockLag_sq_correctedFiniteGridHittingFibre
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0)
    (s δ : ℝ≥0) :
    (∫ z in {z | correctedFiniteGridHittingTime i F ω start A S grid z =
        (s : WithTop ℝ≥0)}, ((realizedClockLag s δ z : ℕ) : ℝ) ^ 2
      ∂independentQuenchedLaw ω start) =
      (independentQuenchedLaw ω start).real
        {z | correctedFiniteGridHittingTime i F ω start A S grid z =
          (s : WithTop ℝ≥0)} * ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) := by
  exact setIntegral_realizedClockLag_sq_of_correctedPast i F ω start s δ _
    (measurableSet_correctedFiniteGridHittingTime_eq_past i F ω start A hA S grid s)

/-- The Wave73 bridge budget, with each genuine spatial hitting fibre evaluated
rather than bounded by the unconditional integral. -/
theorem correctedFiniteGridBridgeClockBudget_eq_sum_hittingMass_mul
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) :
    correctedFiniteGridBridgeClockBudget i F ω start A S grid δ =
      ∑ s ∈ insert S grid,
        (independentQuenchedLaw ω start).real
          {z | correctedFiniteGridHittingTime i F ω start A S grid z =
            (s : WithTop ℝ≥0)} * ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) := by
  classical
  unfold correctedFiniteGridBridgeClockBudget
  apply Finset.sum_congr rfl
  intro s hs
  exact setIntegral_realizedClockLag_sq_correctedFiniteGridHittingFibre
    i F ω start A hA S grid s δ

private lemma exists_mem_finiteGridValues_restart
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (S : ℝ≥0) (grid : Finset ℝ≥0) (z : QuenchedSpace) :
    ∃ s ∈ insert S grid, correctedFiniteGridHittingTime i F ω start A S grid z =
      (s : WithTop ℝ≥0) := by
  classical
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z ↦
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let hits := grid.filter fun s ↦ X s z ∈ A
  by_cases hS : (S : WithTop ℝ≥0) ≤ hits.min
  · exact ⟨S, Finset.mem_insert_self _ _, by
      change min (S : WithTop ℝ≥0) hits.min = (S : WithTop ℝ≥0)
      exact min_eq_left hS⟩
  · have hne : hits.Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.min_empty] at hS
      exact hS le_top
    obtain ⟨s, hsmin⟩ := Finset.min_of_nonempty hne
    have hsmem : s ∈ hits := Finset.mem_of_min hsmin
    have hsgrid : s ∈ grid := (Finset.mem_filter.mp hsmem).1
    refine ⟨s, Finset.mem_insert_of_mem hsgrid, ?_⟩
    have hsS : (s : WithTop ℝ≥0) ≤ (S : WithTop ℝ≥0) := by
      rw [← hsmin]
      exact le_of_not_ge hS
    change min (S : WithTop ℝ≥0) hits.min = (s : WithTop ℝ≥0)
    rw [hsmin]
    exact min_eq_right hsS

private lemma sum_measureReal_correctedFiniteGridHittingFibres
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) :
    ∑ s ∈ insert S grid, (independentQuenchedLaw ω start).real
      {z | correctedFiniteGridHittingTime i F ω start A S grid z =
        (s : WithTop ℝ≥0)} = 1 := by
  classical
  let E : ℝ≥0 → Set QuenchedSpace := fun s ↦
    {z | correctedFiniteGridHittingTime i F ω start A S grid z = (s : WithTop ℝ≥0)}
  have hE (s : ℝ≥0) : MeasurableSet (E s) := by
    exact correctedPastSigma_le i F ω start s _
      (measurableSet_correctedFiniteGridHittingTime_eq_past i F ω start A hA S grid s)
  have hdisj : Set.PairwiseDisjoint (↑(insert S grid) : Set ℝ≥0) E := by
    intro s _ t _ hst
    change Disjoint (E s) (E t)
    rw [Set.disjoint_left]
    intro z hzs hzt
    apply hst
    exact WithTop.coe_injective (hzs.symm.trans hzt)
  rw [← measureReal_biUnion_finset hdisj (fun s _ ↦ hE s)]
  have huniv : (⋃ s ∈ insert S grid, E s) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨s, hs, hzs⟩ := exists_mem_finiteGridValues_restart i F ω start A S grid z
    exact Set.mem_biUnion hs hzs
  rw [huniv]
  simp [measureReal_def]

/-- **Cardinality-free first-bridge clock budget.**  All the literal finite-grid
hitting fibres sum to one, so independence evaluates the entire Wave73 budget at
exactly the rate-two Poisson second moment. -/
theorem correctedFiniteGridBridgeClockBudget_eq_rateTwoSecondMoment
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) :
    correctedFiniteGridBridgeClockBudget i F ω start A S grid δ =
      (2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ) := by
  classical
  rw [correctedFiniteGridBridgeClockBudget_eq_sum_hittingMass_mul i F ω start A hA]
  rw [← Finset.sum_mul]
  rw [sum_measureReal_correctedFiniteGridHittingFibres i F ω start A hA, one_mul]

end
end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

/-- The actual stopped-corrector bridge energy now has a grid-independent
clock factor: no number of grid points enters its upper bound. -/
theorem integral_normSq_correctedFiniteGridCorrectorIncrement_le_rateTwoSecondMoment
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) :
    (∫ z, Complex.normSq (correctedFiniteGridCorrectorIncrement
      i F ω start A S grid δ z) ∂independentQuenchedLaw ω start) ≤
      (2 * F.bound) ^ 2 * ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) := by
  calc
    _ ≤ (2 * F.bound) ^ 2 * correctedFiniteGridBridgeClockBudget
        i F ω start A S grid δ :=
      integral_normSq_correctedFiniteGridCorrectorIncrement_le_bridgeBudget
        i F ω start A hA S grid δ
    _ = _ := by
      rw [correctedFiniteGridBridgeClockBudget_eq_rateTwoSecondMoment i F ω start A hA]

end
end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
