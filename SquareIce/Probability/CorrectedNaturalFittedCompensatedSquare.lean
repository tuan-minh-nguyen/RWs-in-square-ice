import SquareIce.Probability.CorrectedNaturalPredictableOccupation
import SquareIce.Probability.CorrectedNaturalContinuousOccupationVariation
import SquareIce.Probability.PhysicalOccupationFittedIncrement
import SquareIce.Probability.CorrectedNaturalJointRawExitStopped

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# A joint-natural compensated square with the complete occupation defect

For a strongly predictable occupation version `A`, let `C` be the full
remaining-current occupation plus unfinished self/cross residue.  The process
constructed here is

`|V_t(i)|² - A_t - E[C_t | N_t]`,

where `N` is the literal joint corrected-natural filtration.  It is strongly
adapted and integrable, and is a genuine martingale.  Its conditional increment
law also identifies the squared increment after subtracting the predictable
occupation increment.  The current and unfinished residue is not asserted to
vanish, to be predictable, or to have a continuous modification.

The selected `A` is simultaneously strongly predictable and, on one common AE
event, continuous, monotone, initially zero and locally of bounded variation.
This compatibility uses the all-time identification with the literal physical
occupation, rather than merely a family of fixed-time versions.

No `O`-alone predictable bracket, model-level prefix reconstruction, normalized
covariation, optional sampling of the compensated square, or principal
square-ice theorem is claimed.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalFittedCompensatedSquare

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.NaturalPhysicalOccupationCandidate
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.PhysicalOccupationFittedIncrement
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalPredictableOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalJointRawExitStopped

/-- The complete current/unfinished correction made strongly adapted by taking
its conditional expectation on the literal joint-natural past at the same time. -/
noncomputable def jointNaturalCurrentResidueProjection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) : QuenchedSpace → ℝ :=
  (independentQuenchedLaw ω start)[physicalCurrentResidueCorrection i F ω start t |
    jointCorrectedNaturalFiltration F ω start t]

/-- Square compensated by a chosen occupation version and by the joint-natural
projection of the entire current/unfinished defect. -/
noncomputable def fittedCompensatedSquareProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ) (t : ℝ≥0) (z : QuenchedSpace) : ℝ :=
  Complex.normSq (realizedCorrectedVectorProcess F ω start t z i) - A t z -
    jointNaturalCurrentResidueProjection i F ω start t z

private lemma integrable_currentResidue_fitted
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    Integrable (physicalCurrentResidueCorrection i F ω start t)
      (independentQuenchedLaw ω start) := by
  exact (integrable_currentJumpPhysicalBracketOccupation i F ω start t).add
    (integrable_unfinishedSecondMomentResidue_firstArrivalAfter i F ω start t)

private lemma integrable_normSq_vectorCoordinate_fitted
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    Integrable (fun z => Complex.normSq
      (realizedCorrectedVectorProcess F ω start t z i))
      (independentQuenchedLaw ω start) := by
  have h := (memLp_realizedContinuousCorrectedProcess_two i F ω start t).integrable_norm_pow
    (by norm_num)
  simpa only [Complex.normSq_eq_norm_sq, realizedCorrectedVectorProcess] using h

private lemma stronglyMeasurable_vectorCoordinate_jointExit
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    StronglyMeasurable[jointCorrectedNaturalFiltration F ω start t]
      (fun z => realizedCorrectedVectorProcess F ω start t z i) := by
  have h := (isStronglyProgressive_realizedCorrectedVectorProcess_jointExit
    F ω start).stronglyAdapted t
  exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℂ) i).continuous.comp_stronglyMeasurable h

private lemma adapted_fittedCompensatedSquareProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A) :
    StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
      (fittedCompensatedSquareProcess i F ω start A) := by
  intro t
  apply StronglyMeasurable.sub
  · apply StronglyMeasurable.sub
    · exact Complex.continuous_normSq.comp_stronglyMeasurable
        (stronglyMeasurable_vectorCoordinate_jointExit i F ω start t)
    · exact (hApred.stronglyAdapted t).mono
        (correctedPastSigma_le_jointCorrectedPastSigma i F ω start t)
  · exact stronglyMeasurable_condExp

private lemma integrable_fittedCompensatedSquareProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (t : ℝ≥0) :
    Integrable (fittedCompensatedSquareProcess i F ω start A t)
      (independentQuenchedLaw ω start) := by
  have hA : Integrable (A t) (independentQuenchedLaw ω start) :=
    (integrable_fixedTimePhysicalBracketOccupation i F ω start t).congr
      (hAversion t).symm
  exact ((integrable_normSq_vectorCoordinate_fitted i F ω start t).sub hA).sub
    integrable_condExp

/-- The compensated square is exactly the joint-natural projection of the
completed-arrival residual martingale at the same deterministic time. -/
theorem fittedCompensatedSquareProcess_eq_condExp_residual
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hAadapt : StronglyAdapted (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (t : ℝ≥0) :
    let P := independentQuenchedLaw ω start
    let N := jointCorrectedNaturalFiltration F ω start
    fittedCompensatedSquareProcess i F ω start A t =ᵐ[P]
      P[physicalSquareResidualProcess i F ω start t | N t] := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let V := realizedCorrectedVectorProcess F ω start
  let C := physicalCurrentResidueCorrection i F ω start
  let Q := physicalSquareResidualProcess i F ω start
  let O := fixedTimePhysicalBracketOccupation i F ω start
  let X2 : QuenchedSpace → ℝ := fun z => Complex.normSq (V t z i)
  let _ : IsProbabilityMeasure P := inferInstance
  have hX2 : Integrable X2 P := integrable_normSq_vectorCoordinate_fitted i F ω start t
  have hO : Integrable (O t) P := integrable_fixedTimePhysicalBracketOccupation i F ω start t
  have hA : Integrable (A t) P := hO.congr (hAversion t).symm
  have hC : Integrable (C t) P := integrable_currentResidue_fitted i F ω start t
  have hrep : Q t =ᵐ[P] fun z => X2 z - O t z - C t z := by
    filter_upwards [physicalSquareResidualProcess_ae_eq_occupation i F ω start t] with z hz
    exact hz
  have hQ := condExp_congr_ae (m := N t) hrep
  have hsub1 := condExp_sub hX2 hO (N t)
  have hsub2 := condExp_sub (hX2.sub hO) hC (N t)
  have hXself : P[X2 | N t] = X2 := by
    apply condExp_of_stronglyMeasurable (N.le t)
    · exact Complex.continuous_normSq.comp_stronglyMeasurable
        (stronglyMeasurable_vectorCoordinate_jointExit i F ω start t)
    · exact hX2
  have hAself : P[A t | N t] = A t := by
    apply condExp_of_stronglyMeasurable (N.le t)
    · exact (hAadapt t).mono (correctedPastSigma_le_jointCorrectedPastSigma i F ω start t)
    · exact hA
  have hOA : P[O t | N t] =ᵐ[P] P[A t | N t] :=
    condExp_congr_ae (hAversion t).symm
  change (fun z => X2 z - A t z - P[C t | N t] z) =ᵐ[P] P[Q t | N t]
  filter_upwards [hQ, hsub1, hsub2, hOA] with z hQz hsub1z hsub2z hOAz
  change P[Q t | N t] z = P[X2 - O t - C t | N t] z at hQz
  simp only [Pi.sub_apply] at hsub1z hsub2z
  rw [hQz, hsub2z, hsub1z, hOAz]
  change X2 z - A t z - P[C t | N t] z =
    (P[X2 | N t] z - P[A t | N t] z) - P[C t | N t] z
  rw [show P[X2 | N t] z = X2 z from congrFun hXself z,
    show P[A t | N t] z = A t z from congrFun hAself z]

/-- Exact conditional squared increment after subtracting the predictable
occupation increment.  The right side is precisely the increment of the full
projected current/unfinished defect. -/
theorem condExp_normSq_increment_sub_occupationVersion_eq_projectedDefect
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hAadapt : StronglyAdapted (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    let N := jointCorrectedNaturalFiltration F ω start
    let D := realizedCorrectedVectorIncrement F ω start
    let C := physicalCurrentResidueCorrection i F ω start
    P[fun z => Complex.normSq (D s t z i) - (A t z - A s z) | N s] =ᵐ[P]
      fun z => P[C t | N s] z - jointNaturalCurrentResidueProjection i F ω start s z := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let D := realizedCorrectedVectorIncrement F ω start
  let C := physicalCurrentResidueCorrection i F ω start
  let _ : IsProbabilityMeasure P := inferInstance
  have hDint : Integrable (fun z => Complex.normSq (D s t z i)) P := by
    have h := (memLp_realizedCorrectedIncrement_two i F ω start s t).integrable_norm_pow
      (by norm_num)
    simpa only [D, Complex.normSq_eq_norm_sq, realizedCorrectedVectorIncrement] using h
  have hAint (u : ℝ≥0) : Integrable (A u) P :=
    (integrable_fixedTimePhysicalBracketOccupation i F ω start u).congr
      (hAversion u).symm
  have hfit := condExp_normSq_realizedCorrectedIncrement_eq_occupationVersion_add_defect
    i F ω start A hAadapt hAversion hst
  have hsub := condExp_sub hDint ((hAint t).sub (hAint s)) (N s)
  have hAsub := condExp_sub (hAint t) (hAint s) (N s)
  have hAself : P[A s | N s] = A s := by
    apply condExp_of_stronglyMeasurable (N.le s)
    · exact (hAadapt s).mono (correctedPastSigma_le_jointCorrectedPastSigma i F ω start s)
    · exact hAint s
  change P[fun z => Complex.normSq (D s t z i) | N s] =ᵐ[P]
    fun z => P[A t | N s] z - A s z + P[C t | N s] z - P[C s | N s] z at hfit
  change P[(fun z => Complex.normSq (D s t z i)) - (A t - A s) | N s] =ᵐ[P]
    fun z => P[C t | N s] z - P[C s | N s] z
  filter_upwards [hfit, hsub, hAsub] with z hfitz hsubz hAsubz
  simp only [Pi.sub_apply] at hsubz hAsubz
  rw [hsubz, hAsubz, hfitz, show P[A s | N s] z = A s z from congrFun hAself z]
  ring

/-- The square compensated by occupation and the entire projected defect is a
joint-natural martingale.  Adaptation uses the raw joint progressive theorem;
integrability is verified separately at every deterministic time. -/
theorem martingale_fittedCompensatedSquareProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u) :
    let P := independentQuenchedLaw ω start
    let N := jointCorrectedNaturalFiltration F ω start
    StronglyAdapted N (fittedCompensatedSquareProcess i F ω start A) ∧
      (∀ t, Integrable (fittedCompensatedSquareProcess i F ω start A t) P) ∧
      Martingale (fittedCompensatedSquareProcess i F ω start A) N P := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let Q := physicalSquareResidualProcess i F ω start
  let K := fittedCompensatedSquareProcess i F ω start A
  let _ : IsProbabilityMeasure P := inferInstance
  have hAadapt := hApred.stronglyAdapted
  have hrep (u : ℝ≥0) : K u =ᵐ[P] P[Q u | N u] :=
    fittedCompensatedSquareProcess_eq_condExp_residual
      i F ω start A hAadapt hAversion u
  refine ⟨adapted_fittedCompensatedSquareProcess i F ω start A hApred,
    integrable_fittedCompensatedSquareProcess i F ω start A hAversion,
    adapted_fittedCompensatedSquareProcess i F ω start A hApred, ?_⟩
  intro s t hst
  have htower : P[P[Q t | N t] | N s] =ᵐ[P] P[Q t | N s] :=
    condExp_condExp_of_le (N.mono hst) (N.le t)
  have hQ := condExp_physicalSquareResidualProcess_jointNatural i F ω start hst
  have ht := condExp_congr_ae (m := N s) (hrep t)
  filter_upwards [ht, htower, hQ, hrep s] with z htz htowerz hQz hsz
  exact htz.trans (htowerz.trans (hQz.trans hsz.symm))

/-- Explicit prefix reconstruction gives a strongly predictable occupation
version for which the defect-preserving compensated square is a martingale.
On one common AE event the same version has the complete continuous monotone
finite-variation structure and all physical energy-cap bounds. -/
theorem exists_predictable_regular_fittedCompensatedSquare
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s) :
    ∃ A : ℝ≥0 → QuenchedSpace → ℝ,
      IsStronglyPredictable (correctedNaturalFiltration i F ω start) A ∧
      (∀ t, A t =ᵐ[independentQuenchedLaw ω start]
        fixedTimePhysicalBracketOccupation i F ω start t) ∧
      (∀ t, Integrable (fittedCompensatedSquareProcess i F ω start A t)
        (independentQuenchedLaw ω start)) ∧
      Martingale (fittedCompensatedSquareProcess i F ω start A)
        (jointCorrectedNaturalFiltration F ω start)
        (independentQuenchedLaw ω start) ∧
      (∀ {s t : ℝ≥0}, s ≤ t →
        let P := independentQuenchedLaw ω start
        let N := jointCorrectedNaturalFiltration F ω start
        let D := realizedCorrectedVectorIncrement F ω start
        let C := physicalCurrentResidueCorrection i F ω start
        P[fun z => Complex.normSq (D s t z i) - (A t z - A s z) | N s] =ᵐ[P]
          fun z => P[C t | N s] z -
            jointNaturalCurrentResidueProjection i F ω start s z) ∧
      ∀ᵐ z ∂independentQuenchedLaw ω start,
        (∀ t, A t z = fixedTimePhysicalBracketOccupation i F ω start t z) ∧
        Continuous (fun t => A t z) ∧
        A 0 z = 0 ∧
        Monotone (fun t => A t z) ∧
        LocallyBoundedVariationOn (fun t => A t z) Set.univ ∧
        (∀ s t : ℝ≥0,
          eVariationOn (fun r : ℝ≥0 => A r z) (Set.univ ∩ Set.Icc s t) =
            ENNReal.ofReal (A t z - A s z)) ∧
        (∀ {s t : ℝ≥0}, s ≤ t →
          eVariationOn (fun r : ℝ≥0 => A r z) (Set.univ ∩ Set.Icc s t) ≤
            ENNReal.ofReal (2 * completedJumpEnergyCap i F ω start *
              ((t : ℝ) - (s : ℝ)))) ∧
        ∀ {s t : ℝ≥0}, s ≤ t →
          ‖A t z - A s z‖ ≤ 2 * completedJumpEnergyCap i F ω start *
            ((t : ℝ) - (s : ℝ)) := by
  obtain ⟨A, hApred, hAll, hAversion⟩ := exists_isStronglyPredictable_occupationVersion R
  have hAadapt := hApred.stronglyAdapted
  obtain ⟨_hKadapt, hKint, hKmart⟩ :=
    martingale_fittedCompensatedSquareProcess i F ω start A hApred hAversion
  refine ⟨A, hApred, hAversion, hKint, hKmart, ?_, ?_⟩
  · intro s t hst
    exact condExp_normSq_increment_sub_occupationVersion_eq_projectedDefect
      i F ω start A hAadapt hAversion hst
  · filter_upwards [hAll] with z hz
    have hfun : (fun t => A t z) =
        (fun t => fixedTimePhysicalBracketOccupation i F ω start t z) := by
      funext t
      exact hz t
    refine ⟨hz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfun]
      exact continuous_fixedTimePhysicalBracketOccupation i F ω start z
    · rw [hz, fixedTimePhysicalBracketOccupation_zero]
    · rw [hfun]
      exact monotone_fixedTimePhysicalBracketOccupation i F ω start z
    · rw [hfun]
      exact locallyBoundedVariationOn_fixedTimePhysicalBracketOccupation i F ω start z
    · intro s t
      rw [hfun]
      simpa only [hz] using
        eVariationOn_fixedTimePhysicalBracketOccupation i F ω start s t z
    · intro s t hst
      rw [hfun]
      exact eVariationOn_fixedTimePhysicalBracketOccupation_le i F ω start hst z
    · intro s t hst
      simpa only [hz] using
        norm_fixedTimePhysicalBracketOccupation_sub_le i F ω start hst z

end

end SquareIce.FullPlaneWalk.CorrectedNaturalFittedCompensatedSquare
