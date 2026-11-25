import SquareIce.Probability.CorrectedNaturalContinuousOccupation
import SquareIce.Probability.JointHermitianCovariationBridge
import SquareIce.Probability.PhysicalOccupationConditionalDefect

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Fitted conditional increments for the continuous physical occupation

The compensated-square residual is restricted from the completed-arrival past
to the joint corrected-natural past by the existing almost-everywhere test-set
representative. No global inclusion of those sigma-algebras is asserted.
Combining that restriction with the two-axis martingale gives an exact
conditional squared-increment identity for any strongly adapted occupation
version. The remaining-current occupation and the unfinished self/cross
residue occur at both endpoints, conditionally on the joint natural past.

The continuous occupation selected from explicit prefix reconstruction is a
client of this identity. This is not a covariation theorem, a negligible-defect
claim, or a martingale claim for square minus occupation alone.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.PhysicalOccupationFittedIncrement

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
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.CorrectedNaturalContinuousOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation

/-- The residual martingale has equal integrals on every stratified
pre-stopping set. The first-arrival test set may differ on the null bad-clock
fibre; this is deliberately not a global filtration inclusion. -/
theorem setIntegral_physicalSquareResidualProcess_preStopping
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set QuenchedSpace}
    (hA : MeasurableSet[realTimePreStoppingMeasurableSpace s] A) :
    (∫ z in A, physicalSquareResidualProcess i F ω start t z
      ∂independentQuenchedLaw ω start) =
    ∫ z in A, physicalSquareResidualProcess i F ω start s z
      ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  obtain ⟨H, hH, hAH⟩ := exists_firstArrivalPast_testSet_eq_ae_of_preStopping
    ω start s hA
  have hMt : Integrable (physicalSquareResidualProcess i F ω start t) P :=
    (martingale_physicalSquareResidualProcess i F ω start).integrable t
  have hmσ : firstArrivalPastSigma s ≤
      (inferInstance : MeasurableSpace QuenchedSpace) :=
    completedArrivalRealTimeFiltration.le s
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmσ) := isFiniteMeasure_trim hmσ
  let _ : SigmaFinite (P.trim hmσ) := inferInstance
  have hMcond : P[physicalSquareResidualProcess i F ω start t |
      firstArrivalPastSigma s] =ᵐ[P]
      physicalSquareResidualProcess i F ω start s :=
    (martingale_physicalSquareResidualProcess i F ω start).condExp_ae_eq hst
  calc
    _ = ∫ z in H, physicalSquareResidualProcess i F ω start t z ∂P :=
      setIntegral_congr_set hAH
    _ = ∫ z in H, P[physicalSquareResidualProcess i F ω start t |
        firstArrivalPastSigma s] z ∂P :=
      (setIntegral_condExp hmσ hMt hH).symm
    _ = ∫ z in H, physicalSquareResidualProcess i F ω start s z ∂P :=
      integral_congr_ae (ae_restrict_of_ae hMcond)
    _ = _ := setIntegral_congr_set hAH.symm

/-- Two joint-natural times for the complete compensated-square residual.
The right side remains a conditional expectation: its current and unfinished
terms are not asserted to be separately natural-past measurable. -/
theorem condExp_physicalSquareResidualProcess_jointNatural
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    P[physicalSquareResidualProcess i F ω start t |
      jointCorrectedNaturalFiltration F ω start s] =ᵐ[P]
    P[physicalSquareResidualProcess i F ω start s |
      jointCorrectedNaturalFiltration F ω start s] := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let Q := physicalSquareResidualProcess i F ω start
  have hmN : N s ≤ (inferInstance : MeasurableSpace QuenchedSpace) := N.le s
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmN) := isFiniteMeasure_trim hmN
  let _ : SigmaFinite (P.trim hmN) := inferInstance
  have hQt : Integrable (Q t) P :=
    (martingale_physicalSquareResidualProcess i F ω start).integrable t
  have hQs : Integrable (Q s) P :=
    (martingale_physicalSquareResidualProcess i F ω start).integrable s
  have hmain : P[Q s | N s] =ᵐ[P] P[Q t | N s] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hmN hQt
    · intro A _hA _hμ
      exact integrable_condExp.integrableOn
    · intro A hA _hμ
      calc
        _ = ∫ z in A, Q s z ∂P := setIntegral_condExp hmN hQs hA
        _ = _ := (setIntegral_physicalSquareResidualProcess_preStopping
          i F ω start hst (jointCorrectedPastSigma_le_preStopping F ω start s A hA)).symm
    · exact (stronglyMeasurable_condExp (μ := P) (f := Q s)).aestronglyMeasurable
  exact hmain.symm

private lemma condExp_mul_conj_self_eq_ofReal_fitted
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} {G : Ω → ℂ}
    (hG : MemLp G 2 P) :
    P[fun z => G z * conj (G z) | m] =ᵐ[P]
      fun z => (P[fun w => Complex.normSq (G w) | m] z : ℂ) := by
  have hGstar : MemLp (fun z => conj (G z)) 2 P := by
    change MemLp (star G) 2 P
    exact hG.star
  have hprod : Integrable (fun z => G z * conj (G z)) P :=
    hG.integrable_mul hGstar
  have hnorm : Integrable (fun z => Complex.normSq (G z)) P := by
    have h := hG.norm.integrable_sq
    simpa only [Complex.normSq_eq_norm_sq] using h
  have hcomm := Complex.ofRealCLM.comp_condExp_comm (μ := P) (m := m) hnorm
  have heq : (fun z => G z * conj (G z)) =
      (Complex.ofRealCLM ∘ fun z => Complex.normSq (G z)) := by
    funext z
    exact Complex.mul_conj (G z)
  rw [heq]
  filter_upwards [hcomm] with z hz
  exact hz.symm

/-- Real diagonal form of the joint-natural Hermitian increment identity. -/
theorem condExp_normSq_realizedCorrectedProcess_jointNatural_eq_add_increment
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    let N := jointCorrectedNaturalFiltration F ω start
    let V := realizedCorrectedVectorProcess F ω start
    let D := realizedCorrectedVectorIncrement F ω start
    P[fun z => Complex.normSq (V t z i) | N s] =ᵐ[P]
      fun z => Complex.normSq (V s z i) +
        P[fun w => Complex.normSq (D s t w i) | N s] z := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let V := realizedCorrectedVectorProcess F ω start
  let D := realizedCorrectedVectorIncrement F ω start
  let _ : IsProbabilityMeasure P := inferInstance
  have hherm := condExp_realizedCorrectedHermitianSecondMoment_jointNatural
    i i F ω start hst
  have hT := condExp_mul_conj_self_eq_ofReal_fitted
    (m := N s) (memLp_realizedContinuousCorrectedProcess_two i F ω start t)
  have hD := condExp_mul_conj_self_eq_ofReal_fitted
    (m := N s) (memLp_realizedCorrectedIncrement_two i F ω start s t)
  change P[fun z => V t z i * conj (V t z i) | N s] =ᵐ[P]
    fun z => V s z i * conj (V s z i) +
      P[fun w => D s t w i * conj (D s t w i) | N s] z at hherm
  have hcomplex : (fun z => (P[fun w => Complex.normSq (V t w i) | N s] z : ℂ)) =ᵐ[P]
      fun z => (Complex.normSq (V s z i) : ℂ) +
        (P[fun w => Complex.normSq (D s t w i) | N s] z : ℂ) := by
    filter_upwards [hherm, hT, hD] with z hz hTz hDz
    calc
      (P[fun w => Complex.normSq (V t w i) | N s] z : ℂ) =
          P[fun w => V t w i * conj (V t w i) | N s] z := hTz.symm
      _ = V s z i * conj (V s z i) +
          P[fun w => D s t w i * conj (D s t w i) | N s] z := hz
      _ = (Complex.normSq (V s z i) : ℂ) +
          (P[fun w => Complex.normSq (D s t w i) | N s] z : ℂ) := by
        rw [Complex.mul_conj, hDz]
  filter_upwards [hcomplex] with z hz
  exact_mod_cast hz

/-- Exact fitted conditional increment for any strongly adapted version of
physical occupation. Both conditional defect endpoints remain present. -/
theorem condExp_normSq_realizedCorrectedIncrement_eq_occupationVersion_add_defect
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (Y : ℝ≥0 → QuenchedSpace → ℝ)
    (hYadapt : StronglyAdapted (correctedNaturalFiltration i F ω start) Y)
    (hYversion : ∀ u, Y u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    let N := jointCorrectedNaturalFiltration F ω start
    let D := realizedCorrectedVectorIncrement F ω start
    let C := physicalCurrentResidueCorrection i F ω start
    P[fun z => Complex.normSq (D s t z i) | N s] =ᵐ[P]
      fun z => P[Y t | N s] z - Y s z + P[C t | N s] z - P[C s | N s] z := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let V := realizedCorrectedVectorProcess F ω start
  let D := realizedCorrectedVectorIncrement F ω start
  let C := physicalCurrentResidueCorrection i F ω start
  let Q := physicalSquareResidualProcess i F ω start
  let X2 : ℝ≥0 → QuenchedSpace → ℝ := fun u z => Complex.normSq (V u z i)
  let _ : IsProbabilityMeasure P := inferInstance
  have hX2 (u : ℝ≥0) : Integrable (X2 u) P := by
    have h := (memLp_realizedContinuousCorrectedProcess_two i F ω start u).integrable_norm_pow
      (by norm_num)
    simpa only [X2, V, Complex.normSq_eq_norm_sq, realizedCorrectedVectorProcess] using h
  have hYint (u : ℝ≥0) : Integrable (Y u) P :=
    (integrable_fixedTimePhysicalBracketOccupation i F ω start u).congr (hYversion u).symm
  have hCint (u : ℝ≥0) : Integrable (C u) P := by
    have hU : Integrable (currentJumpPhysicalBracketOccupation i F ω start u) P :=
      integrable_currentJumpPhysicalBracketOccupation i F ω start u
    have hR : Integrable (fun z => unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter (u : ℝ)) z)
        (realizedUnfinishedCorrection i F ω start u z)) P :=
      integrable_unfinishedSecondMomentResidue_firstArrivalAfter i F ω start u
    exact hU.add hR
  have hQrep (u : ℝ≥0) : Q u =ᵐ[P] fun z => X2 u z - Y u z - C u z := by
    filter_upwards [physicalSquareResidualProcess_ae_eq_occupation i F ω start u,
      hYversion u] with z hz hy
    rw [hy]
    exact hz
  have hQcond (u : ℝ≥0) : P[Q u | N s] =ᵐ[P]
      fun z => P[X2 u | N s] z - P[Y u | N s] z - P[C u | N s] z := by
    have hrep : P[Q u | N s] =ᵐ[P] P[fun z => X2 u z - Y u z - C u z | N s] :=
      condExp_congr_ae (hQrep u)
    have hsub1 := condExp_sub (hX2 u) (hYint u) (N s)
    have hsub2 := condExp_sub ((hX2 u).sub (hYint u)) (hCint u) (N s)
    filter_upwards [hrep, hsub1, hsub2] with z hz h1 h2
    calc
      P[Q u | N s] z = P[fun w => X2 u w - Y u w - C u w | N s] z := hz
      _ = P[X2 u - Y u | N s] z - P[C u | N s] z := h2
      _ = (P[X2 u | N s] z - P[Y u | N s] z) - P[C u | N s] z := by
        rw [h1, Pi.sub_apply]
      _ = _ := by ring
  have hXself : P[X2 s | N s] = X2 s := by
    apply condExp_of_stronglyMeasurable (N.le s)
    · exact Complex.continuous_normSq.comp_stronglyMeasurable
        (stronglyAdapted_realizedContinuousCorrectedProcess_joint i F ω start s)
    · exact hX2 s
  have hYself : P[Y s | N s] = Y s := by
    apply condExp_of_stronglyMeasurable (N.le s)
    · exact (hYadapt s).mono (correctedPastSigma_le_jointCorrectedPastSigma i F ω start s)
    · exact hYint s
  have hQ := condExp_physicalSquareResidualProcess_jointNatural i F ω start hst
  have hjoint := condExp_normSq_realizedCorrectedProcess_jointNatural_eq_add_increment
    i F ω start hst
  change P[Q t | N s] =ᵐ[P] P[Q s | N s] at hQ
  change P[X2 t | N s] =ᵐ[P] fun z => X2 s z + P[fun w => Complex.normSq (D s t w i) | N s] z
    at hjoint
  filter_upwards [hQ, hQcond t, hQcond s, hjoint,
    Filter.EventuallyEq.of_eq hXself, Filter.EventuallyEq.of_eq hYself]
    with z hQz hQt hQs hjointz hXsz hYsz
  linarith

/-- Arbitrary real normalization of the fitted conditional increment. -/
theorem condExp_const_mul_normSq_realizedCorrectedIncrement_eq_occupationVersion_add_defect
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (Y : ℝ≥0 → QuenchedSpace → ℝ)
    (hYadapt : StronglyAdapted (correctedNaturalFiltration i F ω start) Y)
    (hYversion : ∀ u, Y u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    {s t : ℝ≥0} (hst : s ≤ t) (c : ℝ) :
    let P := independentQuenchedLaw ω start
    let N := jointCorrectedNaturalFiltration F ω start
    let D := realizedCorrectedVectorIncrement F ω start
    let C := physicalCurrentResidueCorrection i F ω start
    P[fun z => c * Complex.normSq (D s t z i) | N s] =ᵐ[P]
      fun z => c * (P[Y t | N s] z - Y s z + P[C t | N s] z - P[C s | N s] z) := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let D := realizedCorrectedVectorIncrement F ω start
  have hmain := condExp_normSq_realizedCorrectedIncrement_eq_occupationVersion_add_defect
    i F ω start Y hYadapt hYversion hst
  have hscale := condExp_smul c (fun z => Complex.normSq (D s t z i)) (N s) (μ := P)
  change P[c • (fun z => Complex.normSq (D s t z i)) | N s] =ᵐ[P] _
  filter_upwards [hscale, hmain] with z hz hmainz
  simp only [Pi.smul_apply, smul_eq_mul] at hz ⊢
  rw [hz, hmainz]

/-- Explicit prefix reconstruction supplies a continuous strongly adapted
occupation version satisfying the fitted conditional increment identity. -/
theorem exists_continuousOccupation_fittedConditionalIncrement
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ u : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start u) :
    ∃ Y : ℝ≥0 → QuenchedSpace → ℝ,
      StronglyAdapted (correctedNaturalFiltration i F ω start) Y ∧
      (∀ᵐ z ∂independentQuenchedLaw ω start, Continuous (fun u => Y u z)) ∧
      (∀ᵐ z ∂independentQuenchedLaw ω start, ∀ u,
        Y u z = fixedTimePhysicalBracketOccupation i F ω start u z) ∧
      ∀ {s t : ℝ≥0}, s ≤ t → ∀ c : ℝ,
        let P := independentQuenchedLaw ω start
        let N := jointCorrectedNaturalFiltration F ω start
        let D := realizedCorrectedVectorIncrement F ω start
        let C := physicalCurrentResidueCorrection i F ω start
        P[fun z => c * Complex.normSq (D s t z i) | N s] =ᵐ[P]
          fun z => c * (P[Y t | N s] z - Y s z + P[C t | N s] z - P[C s | N s] z) := by
  obtain ⟨Y, hYadapt, hYversion, hlim, hind⟩ :=
    exists_continuous_stronglyAdapted_occupationVersion R
  refine ⟨Y, hYadapt, ?_, hind, ?_⟩
  · filter_upwards [hlim] with z hz
    exact hz.1
  · intro s t hst c
    exact condExp_const_mul_normSq_realizedCorrectedIncrement_eq_occupationVersion_add_defect
      i F ω start Y hYadapt hYversion hst c

end

end SquareIce.FullPlaneWalk.PhysicalOccupationFittedIncrement
