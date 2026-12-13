import SquareIce.Probability.Martingale.ContinuousCorrectedNaturalFiltration
import SquareIce.Probability.Stopping.RealTimeSecondMomentResidue

set_option maxHeartbeats 400000

/-!
# Two natural times for the continuous corrected trajectory

The completed-arrival optional-sampling theorem is transported to the literal
natural path past.  A natural-past test set need not belong to the stopped
sigma-algebra on the bad-clock fibre, where the regular fallback is used.
Instead we construct a stopped-past test set which agrees with the given one
almost everywhere.  Thus no global inclusion or equality of sigma-algebras is
asserted.

The resulting continuous increment has conditional expectation exactly the
difference of the conditional expectations of the two unfinished residues.
The completed-arrival terms cancel only after their separate natural-past
conditional expectations have been identified.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.PoissonRestart
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.RealTimeSecondMoment

/-- The strict real-time prefix is visible at the corresponding completed
arrival, including both clock and outgoing-choice coordinates. -/
lemma measurable_realTimePast_completedJump (a : ℕ) :
    Measurable[completedJumpFiltration (a + 1)] (realTimePast a) := by
  refine Measurable.prodMk (m := completedJumpFiltration (a + 1)) ?_ ?_
  · refine @measurable_pi_lambda QuenchedSpace (↥(Finset.range (a + 1)))
      (fun _ => ℝ) (completedJumpFiltration (a + 1)) (fun _ => inferInstance)
      (gapPrefix quenchedGap (a + 1)) ?_
    intro j
    exact (measurable_eval_piLE a j.1
      (Nat.le_of_lt_succ (Finset.mem_range.mp j.2))).comp
      (Measurable.of_comap_le le_sup_left)
  · refine @measurable_pi_lambda QuenchedSpace (↥(Finset.Iic a))
      (fun _ => Choice) (completedJumpFiltration (a + 1)) (fun _ => inferInstance)
      (fun z => frestrictLe a z.2) ?_
    intro j
    have heval : Measurable[Filtration.piLE a (X := fun _ : ℕ => Choice)]
        (fun C : ℕ → Choice => C j.1) := by
      rw [Filtration.piLE_eq_comap_frestrictLe]
      have hm : Measurable (fun h : (j : ↥(Finset.Iic a)) → Choice =>
          h ⟨j.1, j.2⟩) := measurable_pi_apply _
      exact hm.comp (Measurable.of_comap_le le_rfl)
    exact heval.comp (Measurable.of_comap_le le_sup_right)

/-- The strict past on arrival stratum `k` is contained in the completed
clock/choice history through index `k`. -/
lemma realTimeStratumPast_le_completedJump (k : ℕ) :
    realTimeStratumPast k ≤ completedJumpFiltration k := by
  cases k with
  | zero => exact bot_le
  | succ a => exact (measurable_realTimePast_completedJump a).comap_le

/-- Every stratified pre-stopping test set has a first-arrival-past
representative almost everywhere.  The representative is allowed to differ on
the null bad-clock fibre, which is exactly where a global inclusion can fail. -/
lemma exists_firstArrivalPast_testSet_eq_ae_of_preStopping
    (ω : Environment) (start : Lattice) (s : ℝ≥0) {A : Set QuenchedSpace}
    (hA : MeasurableSet[realTimePreStoppingMeasurableSpace s] A) :
    ∃ H : Set QuenchedSpace, MeasurableSet[firstArrivalPastSigma s] H ∧
      A =ᵐ[independentQuenchedLaw ω start] H := by
  let P := independentQuenchedLaw ω start
  let hσ := isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)
  choose B hB hAB using hA.2
  let H : Set QuenchedSpace := ⋃ k, B k ∩
    {z | firstArrivalAfter (s : ℝ) z = ((k + 1 : ℕ) : WithTop ℕ)}
  have hH : MeasurableSet[firstArrivalPastSigma s] H := by
    apply MeasurableSet.iUnion
    intro k
    change MeasurableSet[hσ.measurableSpace]
      (B k ∩ {z | firstArrivalAfter (s : ℝ) z = ((k + 1 : ℕ) : WithTop ℕ)})
    apply (hσ.measurableSet_inter_eq_iff (B k) (k + 1)).2
    exact (completedJumpFiltration.mono (Nat.le_succ k) _
      (realTimeStratumPast_le_completedJump k _ (hB k))).inter
      (hσ.measurableSet_eq (k + 1))
  refine ⟨H, hH, ?_⟩
  filter_upwards [ae_mem_iUnion_goodRealTimeStratum ω start s] with z hz
  obtain ⟨k, hzk⟩ := mem_iUnion.mp hz
  apply propext
  constructor
  · intro hzA
    have hzBG : z ∈ B k ∩ goodRealTimeStratum s k :=
      (Set.ext_iff.mp (hAB k) z).mp ⟨hzA, hzk⟩
    apply mem_iUnion.mpr
    refine ⟨k, hzBG.1, ?_⟩
    exact firstArrivalAfter_eq_of_quenchedStraddle z hzk.2 hzk.1
  · intro hzH
    obtain ⟨j, hzB, hzτ⟩ := mem_iUnion.mp hzH
    have hτk := firstArrivalAfter_eq_of_quenchedStraddle z hzk.2 hzk.1
    have heq : ((j + 1 : ℕ) : WithTop ℕ) = ((k + 1 : ℕ) : WithTop ℕ) :=
      hzτ.symm.trans hτk
    have hnat : j + 1 = k + 1 := by exact_mod_cast heq
    have hjk : j = k := by omega
    subst j
    exact ((Set.ext_iff.mp (hAB k) z).mpr ⟨hzB, hzk⟩).1

/-- Optional sampling holds on every natural-path test set.  Both stopped
integrals are transported through the same almost-everywhere representative. -/
lemma setIntegral_completedArrivalStoppedProcess_natural
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set QuenchedSpace}
    (hA : MeasurableSet[correctedNaturalFiltration i F ω start s] A) :
    (∫ z in A, completedArrivalStoppedProcess i F ω start t z
      ∂independentQuenchedLaw ω start) =
    ∫ z in A, completedArrivalStoppedProcess i F ω start s z
      ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  have hApre : MeasurableSet[realTimePreStoppingMeasurableSpace s] A :=
    correctedPastSigma_le_preStopping i F ω start s A hA
  obtain ⟨H, hH, hAH⟩ := exists_firstArrivalPast_testSet_eq_ae_of_preStopping
    ω start s hApre
  have hMt : Integrable (completedArrivalStoppedProcess i F ω start t) P :=
    integrable_completedArrivalStoppedProcess i F ω start t
  have hmσ : firstArrivalPastSigma s ≤
      (inferInstance : MeasurableSpace QuenchedSpace) :=
    (isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)).measurableSpace_le
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmσ) := isFiniteMeasure_trim hmσ
  let _ : SigmaFinite (P.trim hmσ) := inferInstance
  have hMcond : P[completedArrivalStoppedProcess i F ω start t |
      firstArrivalPastSigma s] =ᵐ[P]
      completedArrivalStoppedProcess i F ω start s := by
    exact condExp_completedJumpRawProcess_firstArrivalAfter i F ω start hst
  calc
    _ = ∫ z in H, completedArrivalStoppedProcess i F ω start t z ∂P :=
      setIntegral_congr_set hAH
    _ = ∫ z in H, P[completedArrivalStoppedProcess i F ω start t |
        firstArrivalPastSigma s] z ∂P :=
      (setIntegral_condExp hmσ hMt hH).symm
    _ = ∫ z in H, completedArrivalStoppedProcess i F ω start s z ∂P :=
      integral_congr_ae (ae_restrict_of_ae hMcond)
    _ = _ := setIntegral_congr_set hAH.symm

/-- **Two natural times for the completed-arrival martingale.**  Conditioning
is on the actual corrected path through `s`, not on the completed-arrival or
pre-stopping past. -/
theorem condExp_completedArrivalStoppedProcess_natural
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    P[completedArrivalStoppedProcess i F ω start t |
      correctedNaturalFiltration i F ω start s] =ᵐ[P]
    P[completedArrivalStoppedProcess i F ω start s |
      correctedNaturalFiltration i F ω start s] := by
  let P := independentQuenchedLaw ω start
  have hmN : correctedNaturalFiltration i F ω start s ≤
      (inferInstance : MeasurableSpace QuenchedSpace) :=
    (correctedNaturalFiltration i F ω start).le s
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmN) := isFiniteMeasure_trim hmN
  let _ : SigmaFinite (P.trim hmN) := inferInstance
  have hMt : Integrable (completedArrivalStoppedProcess i F ω start t) P :=
    integrable_completedArrivalStoppedProcess i F ω start t
  have hMs : Integrable (completedArrivalStoppedProcess i F ω start s) P :=
    integrable_completedArrivalStoppedProcess i F ω start s
  have hmain : P[completedArrivalStoppedProcess i F ω start s |
      correctedNaturalFiltration i F ω start s] =ᵐ[P]
    P[completedArrivalStoppedProcess i F ω start t |
      correctedNaturalFiltration i F ω start s] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hmN hMt
    · intro A _hA _hμ
      exact integrable_condExp.integrableOn
    · intro A hA _hμ
      calc
        _ = ∫ z in A, completedArrivalStoppedProcess i F ω start s z ∂P :=
          setIntegral_condExp hmN hMs hA
        _ = _ := (setIntegral_completedArrivalStoppedProcess_natural
          i F ω start hst hA).symm
    · exact (stronglyMeasurable_condExp (μ := P)
        (f := completedArrivalStoppedProcess i F ω start s)).aestronglyMeasurable
  exact hmain.symm

/-- Exact two-time decomposition before using optional sampling.  The earlier
continuous value is natural-past measurable, but neither its completed-arrival
term nor its unfinished residue is measurable separately.  Consequently all
four conditional expectations must remain in this formula. -/
theorem condExp_realizedContinuousCorrectedProcess_natural_split
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s t : ℝ≥0) :
    let P := independentQuenchedLaw ω start
    P[fun z => continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (t : ℝ) |
      correctedNaturalFiltration i F ω start s] =ᵐ[P]
    fun z => continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ) +
      ((P[completedArrivalStoppedProcess i F ω start t |
          correctedNaturalFiltration i F ω start s] z -
        P[completedArrivalStoppedProcess i F ω start s |
          correctedNaturalFiltration i F ω start s] z) +
       (P[realizedUnfinishedCorrection i F ω start t |
          correctedNaturalFiltration i F ω start s] z -
        P[realizedUnfinishedCorrection i F ω start s |
          correctedNaturalFiltration i F ω start s] z)) := by
  let P := independentQuenchedLaw ω start
  have hmN : correctedNaturalFiltration i F ω start s ≤
      (inferInstance : MeasurableSpace QuenchedSpace) :=
    (correctedNaturalFiltration i F ω start).le s
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmN) := isFiniteMeasure_trim hmN
  let _ : SigmaFinite (P.trim hmN) := inferInstance
  have hMt : Integrable (completedArrivalStoppedProcess i F ω start t) P :=
    integrable_completedArrivalStoppedProcess i F ω start t
  have hMs : Integrable (completedArrivalStoppedProcess i F ω start s) P :=
    integrable_completedArrivalStoppedProcess i F ω start s
  have hRt : Integrable (realizedUnfinishedCorrection i F ω start t) P :=
    integrable_realizedUnfinishedCorrection i F ω start t
  have hRs : Integrable (realizedUnfinishedCorrection i F ω start s) P :=
    integrable_realizedUnfinishedCorrection i F ω start s
  have hXt : Integrable (fun z => continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (t : ℝ)) P :=
    integrable_realized_continuousCorrectedProcess i F ω start t
  have hXs : Integrable (fun z => continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ)) P :=
    integrable_realized_continuousCorrectedProcess i F ω start s
  have hdecompT := stopped_continuous_process_ae_eq_completed_add_unfinished
    i F ω start t
  have hdecompS := stopped_continuous_process_ae_eq_completed_add_unfinished
    i F ω start s
  have hchangeT := condExp_congr_ae
    (m := correctedNaturalFiltration i F ω start s) hdecompT.symm
  have hchangeS := condExp_congr_ae
    (m := correctedNaturalFiltration i F ω start s) hdecompS.symm
  have hsumT := condExp_add hMt hRt
    (correctedNaturalFiltration i F ω start s)
  have hsumS := condExp_add hMs hRs
    (correctedNaturalFiltration i F ω start s)
  have hself := condExp_of_stronglyMeasurable hmN
    (stronglyAdapted_realized_continuousCorrectedProcess i F ω start s) hXs
  have hselfAe := Filter.EventuallyEq.of_eq (l := ae P) hself
  filter_upwards [hchangeT, hchangeS, hsumT, hsumS, hselfAe] with z
    hchangeTz hchangeSz hsumTz hsumSz hselfz
  simp only [Pi.add_apply] at hsumTz hsumSz
  have hbase :
      P[completedArrivalStoppedProcess i F ω start s |
        correctedNaturalFiltration i F ω start s] z +
      P[realizedUnfinishedCorrection i F ω start s |
        correctedNaturalFiltration i F ω start s] z =
      continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (s : ℝ) := by
    calc
      _ = P[fun z => completedArrivalStoppedProcess i F ω start s z +
          realizedUnfinishedCorrection i F ω start s z |
          correctedNaturalFiltration i F ω start s] z := hsumSz.symm
      _ = P[fun z => continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (s : ℝ) |
          correctedNaturalFiltration i F ω start s] z := hchangeSz.symm
      _ = _ := hselfz
  calc
    _ = P[fun z => completedArrivalStoppedProcess i F ω start t z +
        realizedUnfinishedCorrection i F ω start t z |
        correctedNaturalFiltration i F ω start s] z := hchangeTz
    _ = P[completedArrivalStoppedProcess i F ω start t |
        correctedNaturalFiltration i F ω start s] z +
      P[realizedUnfinishedCorrection i F ω start t |
        correctedNaturalFiltration i F ω start s] z := hsumTz
    _ = _ := by rw [← hbase]; abel

/-- After the separately conditioned completed-arrival terms cancel, the later
continuous value is the earlier value plus the exact difference of unfinished
conditional residues. -/
theorem condExp_realizedContinuousCorrectedProcess_natural_residue
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    P[fun z => continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (t : ℝ) |
      correctedNaturalFiltration i F ω start s] =ᵐ[P]
    fun z => continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ) +
      (P[realizedUnfinishedCorrection i F ω start t |
        correctedNaturalFiltration i F ω start s] z -
       P[realizedUnfinishedCorrection i F ω start s |
        correctedNaturalFiltration i F ω start s] z) := by
  let P := independentQuenchedLaw ω start
  have hsplit := condExp_realizedContinuousCorrectedProcess_natural_split
    i F ω start s t
  have hM := condExp_completedArrivalStoppedProcess_natural
    i F ω start hst
  filter_upwards [hsplit, hM] with z hz hMz
  rw [hz, hMz]
  ring

/-- **Conditional expectation of the actual later continuous increment.**
The expression on the right contains both literal terminal unfinished
corrections, including their skeleton jump and rate-two holding/drift terms.
No next-step law or zero-residue substitution is used. -/
theorem condExp_realizedContinuousCorrectedIncrement_natural
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    P[(fun z => continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) -
      (fun z => continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (s : ℝ)) |
      correctedNaturalFiltration i F ω start s] =ᵐ[P]
    P[realizedUnfinishedCorrection i F ω start t |
      correctedNaturalFiltration i F ω start s] -
    P[realizedUnfinishedCorrection i F ω start s |
      correctedNaturalFiltration i F ω start s] := by
  let P := independentQuenchedLaw ω start
  have hmN : correctedNaturalFiltration i F ω start s ≤
      (inferInstance : MeasurableSpace QuenchedSpace) :=
    (correctedNaturalFiltration i F ω start).le s
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmN) := isFiniteMeasure_trim hmN
  let _ : SigmaFinite (P.trim hmN) := inferInstance
  have hXt : Integrable (fun z => continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (t : ℝ)) P :=
    integrable_realized_continuousCorrectedProcess i F ω start t
  have hXs : Integrable (fun z => continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ)) P :=
    integrable_realized_continuousCorrectedProcess i F ω start s
  have hsub := condExp_sub hXt hXs (correctedNaturalFiltration i F ω start s)
  have hred := condExp_realizedContinuousCorrectedProcess_natural_residue
    i F ω start hst
  have hself := condExp_of_stronglyMeasurable hmN
    (stronglyAdapted_realized_continuousCorrectedProcess i F ω start s) hXs
  have hselfAe := Filter.EventuallyEq.of_eq (l := ae P) hself
  filter_upwards [hsub, hred, hselfAe] with z hsubz hredz hselfz
  simp only [Pi.sub_apply] at hsubz ⊢
  rw [hsubz, hredz, hselfz]
  abel

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
