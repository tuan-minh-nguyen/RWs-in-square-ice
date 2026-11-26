/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

All constructions and proofs in this file are native to the pinned SquareIce
source revision. No external compiled artifacts are used.
-/
import SquareIce.Probability.CorrectedNaturalMixedZeroArrival

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# All-count pre-stopping projection of the mixed current correction

The initial and positive-count mixed kernel identities are combined on the
actual pre-stopping sigma-algebra. Countable deconditioning uses the same
residual exponential law and the exact Poisson masses as the original strata.
The completed Hermitian terms are not obtained by polarization or by setting
an off-diagonal correction to zero.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalMixedPreStopping

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedCurrentMartingale
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedCurrentCompensation
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedZeroArrival

private lemma stronglyMeasurable_density_realTimePast
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) :
    StronglyMeasurable[realTimeStratumPast k]
      (completedHermitianBracketDensity i j F ω start k) := by
  cases k with
  | zero =>
      have hconst : completedHermitianBracketDensity i j F ω start 0 =
          fun _ => ∫ w, rawContinuousDynkinInnovation w.1 i F ω start w.2 0 *
            conj (rawContinuousDynkinInnovation w.1 j F ω start w.2 0)
            ∂dynkinQuenchedClockSkeletonLaw ω start := by
        funext z
        exact completedHermitianBracketDensity_zero i j F ω start z
      rw [hconst]
      exact stronglyMeasurable_const
  | succ a =>
      have hD : StronglyMeasurable[completedJumpFiltration (a + 1)]
          (completedHermitianBracketDensity i j F ω start (a + 1)) := by
        unfold completedHermitianBracketDensity completedJumpHermitianCovariation
        rw [predictablePart_add_one]
        exact ((stronglyAdapted_predictablePart' (a + 1)).add
          stronglyMeasurable_condExp).sub (stronglyAdapted_predictablePart' (a + 1))
      apply hD.mono
      change ((Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
        (Filtration.piLE a (X := fun _ : ℕ => Choice))) ≤
          MeasurableSpace.comap (realTimePast a) inferInstance
      rw [completedJumpPast_eq_comap_prefix,
        completedJumpPrefix_eq_realTimePastToCompletedPrefix]
      exact ((measurable_realTimePastToCompletedPrefix a).comp
        (Measurable.of_comap_le le_rfl)).comap_le

private lemma memLp_overshoot_complex_cond
    (ω : Environment) (start : Lattice) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    MemLp (fun z => ((quenchedOvershoot s k z : ℝ) : ℂ)) 2
      ((independentQuenchedLaw ω start)[|quenchedStraddle s k]) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle s k]
  let O : QuenchedSpace → ℂ := fun z => ((quenchedOvershoot s k z : ℝ) : ℂ)
  have hRlaw := hasLaw_quenchedOvershoot_cond_straddle ω start hs k
  have hexp : Integrable (fun r : ℝ => Complex.normSq ((r : ℂ))) (expMeasure (2 : ℝ)) := by
    simpa only [Complex.normSq_ofReal, pow_two] using
      (SquareIce.Probability.integrable_pow_expMeasure_of_pos
        (r := (2 : ℝ)) (by norm_num) 2)
  have hV : Integrable (fun z => Complex.normSq (O z)) Q := by
    change Integrable ((fun r : ℝ => Complex.normSq ((r : ℂ))) ∘
      quenchedOvershoot s k) Q
    exact (hRlaw.measurePreserving (measurable_quenchedOvershoot s k)).integrable_comp
      hexp.1 |>.2 hexp
  change MemLp O 2 Q
  apply (memLp_two_iff_integrable_sq_norm (f := O) (μ := Q)
    (Complex.measurable_ofReal.comp
      (measurable_quenchedOvershoot s k)).aestronglyMeasurable).2
  simpa only [Complex.normSq_eq_norm_sq] using hV

private lemma ae_norm_density_le
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (_hs : 0 < s) (k : ℕ) :
    ∀ᵐ z ∂((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]),
      ‖completedHermitianBracketDensity i j F ω start k z‖ ≤
        ‖∫ w, rawContinuousDynkinInnovation w.1 i F ω start w.2 0 *
          conj (rawContinuousDynkinInnovation w.1 j F ω start w.2 0)
          ∂dynkinQuenchedClockSkeletonLaw ω start‖ +
          completedJumpEnergyCap i F ω start := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) k]
  cases k with
  | zero =>
      apply ae_of_all
      intro z
      rw [completedHermitianBracketDensity_zero]
      exact le_add_of_nonneg_right (completedJumpEnergyCap_nonneg i F ω start)
  | succ a =>
      have hP : completedHermitianBracketDensity i j F ω start (a + 1) =ᵐ[P]
          fun z => completedJumpNextHermitianMoment i j F ω start
            (completedJumpPrefix a z) := by
        simpa only [P, independentQuenchedLaw_eq_dynkin] using
          completedHermitianBracketDensity_succ_ae_eq i j F ω start a
      filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le hP] with z hz
      rw [hz]
      exact (norm_completedJumpNextHermitianMoment_le i j F ω start
        (completedJumpPrefix a z)).trans (le_add_of_nonneg_left (norm_nonneg _))

private lemma integrable_currentJumpHermitianOccupation_cond
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    Integrable (currentJumpHermitianOccupation i j F ω start s)
      ((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]) := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) k]
  let D := completedHermitianBracketDensity i j F ω start k
  let H := hermitianOccupationDensity i j F ω start k
  let O : QuenchedSpace → ℂ := fun z => ((quenchedOvershoot (s : ℝ) k z : ℝ) : ℂ)
  let B : ℝ := ‖∫ w, rawContinuousDynkinInnovation w.1 i F ω start w.2 0 *
    conj (rawContinuousDynkinInnovation w.1 j F ω start w.2 0)
    ∂dynkinQuenchedClockSkeletonLaw ω start‖ + completedJumpEnergyCap i F ω start
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
  have hDbound : ∀ᵐ z ∂Q, ‖D z‖ ≤ B := ae_norm_density_le i j F ω start hs k
  have hDmeas : StronglyMeasurable[realTimeStratumPast k] D :=
    stronglyMeasurable_density_realTimePast i j F ω start k
  have hDmem : MemLp D 2 Q := MemLp.of_bound
    (hDmeas.mono (realTimeStratumPast_le k)).aestronglyMeasurable B hDbound
  have hHmem : MemLp H 2 Q := by
    change MemLp (fun z => 2 * D z) 2 Q
    exact hDmem.const_mul (2 : ℂ)
  have hOmem : MemLp O 2 Q := memLp_overshoot_complex_cond ω start (s.coe_pos.mpr hs) k
  have hInt : Integrable (fun z => O z * H z) Q := hOmem.integrable_mul hHmem
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  apply hInt.congr
  filter_upwards [hgood, ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) k)]
    with z hg hz
  exact (currentJumpHermitianOccupation_eq_overshoot_straddle
    z hg i j F ω start hz).symm

private lemma integral_norm_overshoot_complex_cond
    (ω : Environment) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    (∫ z, ‖((quenchedOvershoot (s : ℝ) k z : ℝ) : ℂ)‖
      ∂((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k])) = 1 / 2 := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
  have hRlaw := hasLaw_quenchedOvershoot_cond_straddle ω start (s.coe_pos.mpr hs) k
  have hnonneg : ∀ᵐ z ∂Q, 0 ≤ quenchedOvershoot (s : ℝ) k z :=
    (hRlaw.ae_iff measurableSet_Ici.mem).2 ae_nonneg_expMeasure_two
  have hnorm : (fun z => ‖((quenchedOvershoot (s : ℝ) k z : ℝ) : ℂ)‖) =ᵐ[Q]
      quenchedOvershoot (s : ℝ) k := by
    filter_upwards [hnonneg] with z hz
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz]
  rw [integral_congr_ae hnorm]
  have h := hRlaw.integral_comp (f := id) aestronglyMeasurable_id
  simpa only [Function.comp_def, id_eq,
    SquareIce.Probability.integral_id_expMeasure_two] using h

private lemma integral_norm_currentJumpHermitianOccupation_cond_le
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    (∫ z, ‖currentJumpHermitianOccupation i j F ω start s z‖
      ∂((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k])) ≤
      ‖∫ w, rawContinuousDynkinInnovation w.1 i F ω start w.2 0 *
        conj (rawContinuousDynkinInnovation w.1 j F ω start w.2 0)
        ∂dynkinQuenchedClockSkeletonLaw ω start‖ +
        completedJumpEnergyCap i F ω start := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) k]
  let D := completedHermitianBracketDensity i j F ω start k
  let H := hermitianOccupationDensity i j F ω start k
  let O : QuenchedSpace → ℂ := fun z => ((quenchedOvershoot (s : ℝ) k z : ℝ) : ℂ)
  let B : ℝ := ‖∫ w, rawContinuousDynkinInnovation w.1 i F ω start w.2 0 *
    conj (rawContinuousDynkinInnovation w.1 j F ω start w.2 0)
    ∂dynkinQuenchedClockSkeletonLaw ω start‖ + completedJumpEnergyCap i F ω start
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
  have hDbound : ∀ᵐ z ∂Q, ‖D z‖ ≤ B := ae_norm_density_le i j F ω start hs k
  have hDmeas : StronglyMeasurable[realTimeStratumPast k] D :=
    stronglyMeasurable_density_realTimePast i j F ω start k
  have hDmem : MemLp D 2 Q := MemLp.of_bound
    (hDmeas.mono (realTimeStratumPast_le k)).aestronglyMeasurable B hDbound
  have hHmem : MemLp H 2 Q := by
    change MemLp (fun z => 2 * D z) 2 Q
    exact hDmem.const_mul (2 : ℂ)
  have hOmem : MemLp O 2 Q := memLp_overshoot_complex_cond ω start (s.coe_pos.mpr hs) k
  have hprod : Integrable (fun z => O z * H z) Q := hOmem.integrable_mul hHmem
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  have hrep : currentJumpHermitianOccupation i j F ω start s =ᵐ[Q]
      (fun z => O z * H z) := by
    filter_upwards [hgood, ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) k)]
      with z hg hz
    exact currentJumpHermitianOccupation_eq_overshoot_straddle z hg i j F ω start hz
  have hbound : ∀ᵐ z ∂Q, ‖O z * H z‖ ≤ 2 * B * ‖O z‖ := by
    filter_upwards [hDbound] with z hz
    rw [norm_mul]
    change ‖O z‖ * ‖2 * D z‖ ≤ 2 * B * ‖O z‖
    calc
      _ ≤ ‖O z‖ * (2 * B) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simpa only [norm_mul, Complex.norm_ofNat] using
          mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 2)
      _ = 2 * B * ‖O z‖ := by ring
  have hOint : Integrable (fun z => ‖O z‖) Q := (hOmem.integrable one_le_two).norm
  change (∫ z, ‖currentJumpHermitianOccupation i j F ω start s z‖ ∂Q) ≤ B
  calc
    _ = ∫ z, ‖O z * H z‖ ∂Q := by
      apply integral_congr_ae
      filter_upwards [hrep] with z hz
      rw [hz]
    _ ≤ ∫ z, 2 * B * ‖O z‖ ∂Q :=
      integral_mono_ae hprod.norm (hOint.const_mul (2 * B)) hbound
    _ = B := by
      rw [integral_const_mul, integral_norm_overshoot_complex_cond ω start hs k]
      ring

/-- The mixed remaining-current occupation is integrable at every positive
deterministic time on the original quenched law. -/
theorem integrable_currentJumpHermitianOccupation_pos
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    Integrable (currentJumpHermitianOccupation i j F ω start s)
      (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let U := currentJumpHermitianOccupation i j F ω start s
  let B : ℝ := ‖∫ w, rawContinuousDynkinInnovation w.1 i F ω start w.2 0 *
    conj (rawContinuousDynkinInnovation w.1 j F ω start w.2 0)
    ∂dynkinQuenchedClockSkeletonLaw ω start‖ + completedJumpEnergyCap i F ω start
  have hint (k : ℕ) : IntegrableOn U (goodRealTimeStratum s k) P := by
    have hQ : Integrable U (P[|quenchedStraddle (s : ℝ) k]) :=
      integrable_currentJumpHermitianOccupation_cond i j F ω start hs k
    have hE : Integrable U (P.restrict (quenchedStraddle (s : ℝ) k)) :=
      integrable_restrict_of_integrable_cond
        (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k) hQ
    change Integrable U (P.restrict (goodRealTimeStratum s k))
    rw [Measure.restrict_congr_set (goodRealTimeStratum_ae_eq_straddle ω start s k)]
    exact hE
  apply integrable_of_integrableOn_goodRealTimeStrata ω start s hint
  have hmajor : Summable (fun k => P.real (quenchedStraddle (s : ℝ) k) * B) := by
    have h := (summable_rateTwoPoissonWeight (s : ℝ)).mul_right B
    apply h.congr
    intro k
    rw [measureReal_quenchedStraddle]
  apply Summable.of_nonneg_of_le
    (fun k => integral_nonneg (fun z => norm_nonneg _)) _ hmajor
  intro k
  let Q := P[|quenchedStraddle (s : ℝ) k]
  calc
    _ = ∫ z in quenchedStraddle (s : ℝ) k, ‖U z‖ ∂P := by
      rw [Measure.restrict_congr_set (goodRealTimeStratum_ae_eq_straddle ω start s k)]
    _ = P.real (quenchedStraddle (s : ℝ) k) * ∫ z, ‖U z‖ ∂Q := by
      rw [setIntegral_eq_measureReal_mul_cond, smul_eq_mul]
    _ ≤ P.real (quenchedStraddle (s : ℝ) k) * B :=
      mul_le_mul_of_nonneg_left
        (integral_norm_currentJumpHermitianOccupation_cond_le i j F ω start hs k)
        measureReal_nonneg


private lemma integrable_unfinishedHermitianResidue
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    Integrable (fun z => unfinishedHermitianResidue
      (stoppedValue (completedJumpRawProcess i F ω start)
        (firstArrivalAfter (s : ℝ)) z)
      (stoppedValue (completedJumpRawProcess j F ω start)
        (firstArrivalAfter (s : ℝ)) z)
      (realizedUnfinishedCorrection i F ω start s z)
      (realizedUnfinishedCorrection j F ω start s z))
      (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let Mi := stoppedValue (completedJumpRawProcess i F ω start)
    (firstArrivalAfter (s : ℝ))
  let Mj := stoppedValue (completedJumpRawProcess j F ω start)
    (firstArrivalAfter (s : ℝ))
  let Ri := realizedUnfinishedCorrection i F ω start s
  let Rj := realizedUnfinishedCorrection j F ω start s
  have hMi : MemLp Mi 2 P :=
    memLp_completedJumpRawProcess_firstArrivalAfter_two_independent i F ω start s
  have hMj : MemLp Mj 2 P :=
    memLp_completedJumpRawProcess_firstArrivalAfter_two_independent j F ω start s
  have hRi : MemLp Ri 2 P := memLp_realizedUnfinishedCorrection_two i F ω start s
  have hRj : MemLp Rj 2 P := memLp_realizedUnfinishedCorrection_two j F ω start s
  exact ((hRi.integrable_mul hRj.star).add
    (hMi.integrable_mul hRj.star)).add (hRi.integrable_mul hMj.star)

/-- The full mixed current/unfinished correction is integrable at positive
deterministic time. -/
theorem integrable_hermitianCurrentResidueCorrection_pos
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    Integrable (hermitianCurrentResidueCorrection i j F ω start s)
      (independentQuenchedLaw ω start) := by
  exact (integrable_currentJumpHermitianOccupation_pos i j F ω start hs).add
    (integrable_unfinishedHermitianResidue i j F ω start s)

private lemma setIntegral_hermitianCorrection_on_goodStratum
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) {A : Set QuenchedSpace}
    (hA : MeasurableSet[realTimePreStoppingMeasurableSpace s] A) (k : ℕ) :
    (∫ z in A ∩ goodRealTimeStratum s k,
      hermitianCurrentResidueCorrection i j F ω start s z
        ∂independentQuenchedLaw ω start) = 0 := by
  let P := independentQuenchedLaw ω start
  let E := quenchedStraddle (s : ℝ) k
  let G := goodRealTimeStratum s k
  let Q := P[|E]
  let C := hermitianCurrentResidueCorrection i j F ω start s
  obtain ⟨B, hBpast, hAB⟩ := hA.2 k
  have hB : MeasurableSet B := realTimeStratumPast_le k B hBpast
  have hsets : (A ∩ G : Set QuenchedSpace) =ᵐ[P] (E ∩ B : Set QuenchedSpace) := by
    filter_upwards [goodRealTimeStratum_ae_eq_straddle ω start s k] with z hz
    apply propext
    change (z ∈ A ∧ z ∈ G) ↔ (z ∈ E ∧ z ∈ B)
    have hAG : (z ∈ A ∧ z ∈ G) ↔ (z ∈ B ∧ z ∈ G) := by
      simpa only [mem_inter_iff] using Set.ext_iff.mp hAB z
    have hz' : z ∈ G ↔ z ∈ E := Iff.of_eq hz
    apply hAG.trans
    constructor
    · rintro ⟨hzB, hzG⟩
      exact ⟨hz'.mp hzG, hzB⟩
    · rintro ⟨hzE, hzB⟩
      exact ⟨hzB, hz'.mpr hzE⟩
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
  let _ : IsFiniteMeasure (Q.trim (realTimeStratumPast_le k)) :=
    isFiniteMeasure_trim (realTimeStratumPast_le k)
  let _ : SigmaFinite (Q.trim (realTimeStratumPast_le k)) := inferInstance
  have hCint : Integrable C Q := integrable_cond_of_integrable
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
    (integrable_hermitianCurrentResidueCorrection_pos i j F ω start hs)
  have hcond := condExp_hermitianCurrentResidueCorrection_stratum i j F ω start hs k
  calc
    _ = ∫ z in E ∩ B, C z ∂P := by rw [Measure.restrict_congr_set hsets]
    _ = P.real E • ∫ z in B, C z ∂Q := by
      exact setIntegral_quenchedStraddle_inter_eq_measureReal_mul_cond
        ω start s k B hB C
    _ = P.real E • ∫ z in B, Q[C | realTimeStratumPast k] z ∂Q := by
      congr 1
      exact (setIntegral_condExp (realTimeStratumPast_le k) hCint hBpast).symm
    _ = P.real E • ∫ z in B, (0 : QuenchedSpace → ℂ) z ∂Q := by
      congr 1
      exact integral_congr_ae (ae_restrict_of_ae hcond)
    _ = 0 := by simp

private lemma setIntegral_hermitianCorrection_of_preStopping
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) {A : Set QuenchedSpace}
    (hA : MeasurableSet[realTimePreStoppingMeasurableSpace s] A) :
    (∫ z in A, hermitianCurrentResidueCorrection i j F ω start s z
      ∂independentQuenchedLaw ω start) = 0 := by
  let P := independentQuenchedLaw ω start
  let C := hermitianCurrentResidueCorrection i j F ω start s
  let H : ℕ → Set QuenchedSpace := fun k => A ∩ goodRealTimeStratum s k
  have hHm : ∀ k, NullMeasurableSet (H k) P := fun k =>
    (hA.1.inter (measurableSet_goodRealTimeStratum s k)).nullMeasurableSet
  have hdisjExact : Pairwise (Disjoint on H) := by
    intro a b hab
    exact (pairwise_disjoint_goodRealTimeStratum s hab).mono
      inter_subset_right inter_subset_right
  have hdisj : Pairwise (Function.onFun (AEDisjoint P) H) :=
    hdisjExact.mono fun _ _ h => h.aedisjoint
  have hcover : (⋃ k, H k) =ᵐ[P] A := by
    filter_upwards [ae_mem_iUnion_goodRealTimeStratum ω start s] with z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    apply propext
    constructor
    · intro hzu
      obtain ⟨j, hzA, _⟩ := mem_iUnion.mp hzu
      exact hzA
    · intro hzA
      exact mem_iUnion.mpr ⟨k, hzA, hk⟩
  have hCint : Integrable C P := integrable_hermitianCurrentResidueCorrection_pos i j F ω start hs
  calc
    _ = ∫ z in ⋃ k, H k, C z ∂P := by rw [Measure.restrict_congr_set hcover]
    _ = ∑' k, ∫ z in H k, C z ∂P := integral_iUnion_ae hHm hdisj hCint.integrableOn
    _ = ∑' _k : ℕ, (0 : ℂ) := by
      apply tsum_congr
      intro k
      exact setIntegral_hermitianCorrection_on_goodStratum i j F ω start hs hA k
    _ = 0 := by simp

/-- **All-count mixed pre-stopping cancellation.** At every positive
deterministic time, the complete remaining-current Hermitian occupation plus
unfinished self/cross residue has conditional mean zero on the actual
real-time pre-stopping past. -/
theorem condExp_hermitianCurrentResidueCorrection_preStopping
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (independentQuenchedLaw ω start)[hermitianCurrentResidueCorrection i j F ω start s |
      realTimePreStoppingMeasurableSpace s] =ᵐ[independentQuenchedLaw ω start] 0 := by
  let P := independentQuenchedLaw ω start
  let C := hermitianCurrentResidueCorrection i j F ω start s
  have hm : realTimePreStoppingMeasurableSpace s ≤
      (inferInstance : MeasurableSpace QuenchedSpace) :=
    realTimePreStoppingMeasurableSpace_le s
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  let _ : SigmaFinite (P.trim hm) := inferInstance
  have hCint : Integrable C P := integrable_hermitianCurrentResidueCorrection_pos i j F ω start hs
  have hmain : (0 : QuenchedSpace → ℂ) =ᵐ[P]
      P[C | realTimePreStoppingMeasurableSpace s] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hm hCint
    · intro A hA hμ
      exact (integrable_const (0 : ℂ)).integrableOn
    · intro A hA hμ
      simpa using (setIntegral_hermitianCorrection_of_preStopping
        i j F ω start hs hA).symm
    · exact stronglyMeasurable_zero.aestronglyMeasurable
  exact hmain.symm

/-- Joint-natural conditional projection of the full mixed correction. -/
noncomputable def jointNaturalHermitianCurrentResidueProjection
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : QuenchedSpace → ℂ :=
  (independentQuenchedLaw ω start)[hermitianCurrentResidueCorrection i j F ω start s |
    jointCorrectedNaturalFiltration F ω start s]

/-- At every positive deterministic time the joint-natural projection of the
complete mixed current/unfinished correction vanishes almost surely. -/
theorem jointNaturalHermitianCurrentResidueProjection_eq_zero_of_pos
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    jointNaturalHermitianCurrentResidueProjection i j F ω start s =ᵐ[
      independentQuenchedLaw ω start] 0 := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start s
  let C := hermitianCurrentResidueCorrection i j F ω start s
  have hNm : N ≤ realTimePreStoppingMeasurableSpace s :=
    jointCorrectedPastSigma_le_preStopping F ω start s
  have hm : realTimePreStoppingMeasurableSpace s ≤
      (Prod.instMeasurableSpace : MeasurableSpace QuenchedSpace) :=
    realTimePreStoppingMeasurableSpace_le s
  have htower : P[P[C | realTimePreStoppingMeasurableSpace s] | N] =ᵐ[P] P[C | N] :=
    condExp_condExp_of_le hNm hm
  have hzero : P[P[C | realTimePreStoppingMeasurableSpace s] | N] =ᵐ[P] 0 := by
    have h := condExp_congr_ae (m := N)
      (condExp_hermitianCurrentResidueCorrection_preStopping i j F ω start hs)
    simpa using h
  change P[C | N] =ᵐ[P] 0
  exact htower.symm.trans hzero


private lemma good_mem_initial_straddle
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1) :
    z ∈ quenchedStraddle (0 : ℝ) 0 := by
  have hcount : (goodJumpClock z.1 hg).count 0 = 0 :=
    (goodJumpClock z.1 hg).count_eq_zero_iff 0 |>.2 (goodJumpClock z.1 hg).first_pos
  simpa only [hcount] using
    (mem_quenchedStraddle_count (s := (0 : ℝ)) z hg (by norm_num))

private lemma hermitianCompletedHoldingResidual_zero_of_good
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    hermitianCompletedHoldingResidual i j F ω start 0 z =
      completedJumpCompensatedHermitianProduct i j F ω start 1 z -
        hermitianHoldingDefectProcess i j F ω start 1 z := by
  have hk := good_mem_initial_straddle z hg
  unfold hermitianCompletedHoldingResidual
  have hstop : firstArrivalAfter (0 : ℝ) z = ((1 : ℕ) : WithTop ℕ) := by
    simpa using firstArrivalAfter_eq_of_quenchedStraddle z hg hk
  change stoppedValue (completedJumpCompensatedHermitianProduct i j F ω start)
      (firstArrivalAfter (0 : ℝ)) z -
    stoppedValue (hermitianHoldingDefectProcess i j F ω start)
      (firstArrivalAfter (0 : ℝ)) z = _
  simp [hstop, stoppedValue]

private lemma integrable_hermitianHoldingDefectProcess_one_dynkin
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Integrable (hermitianHoldingDefectProcess i j F ω start 1)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let D := completedHermitianBracketDensity i j F ω start 0
  have hDconst : D = fun _ => ∫ w, rawContinuousDynkinInnovation w.1 i F ω start w.2 0 *
      conj (rawContinuousDynkinInnovation w.1 j F ω start w.2 0) ∂P := by
    funext z
    exact completedHermitianBracketDensity_zero i j F ω start z
  have hlaw : HasLaw (fun z : (ℕ → ℝ) × (ℕ → Choice) => z.1 0)
      (expMeasure (2 : ℝ)) P := hasLaw_quenchedGap ω start 0
  have hφ : Integrable (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      centeredHoldingReal (z.1 0)) P := by
    exact (hlaw.measurePreserving ((measurable_pi_apply 0).comp measurable_fst)).integrable_comp
      measurable_centeredHoldingReal.aestronglyMeasurable |>.2 integrable_centeredHoldingReal
  have hH : hermitianHoldingDefectProcess i j F ω start 1 =
      hermitianHoldingDefectIncrement i j F ω start 0 := by
    funext z
    simp [hermitianHoldingDefectProcess]
  rw [hH]
  unfold hermitianHoldingDefectIncrement
  change Integrable (fun z => ((centeredHoldingReal (z.1 0) : ℝ) : ℂ) * D z) P
  rw [hDconst]
  exact hφ.ofReal.mul_const _

private lemma integral_hermitianHoldingDefectProcess_one_dynkin
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    (∫ z, hermitianHoldingDefectProcess i j F ω start 1 z
      ∂dynkinQuenchedClockSkeletonLaw ω start) = 0 := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let D := completedHermitianBracketDensity i j F ω start 0
  have hDconst : D = fun _ => ∫ w, rawContinuousDynkinInnovation w.1 i F ω start w.2 0 *
      conj (rawContinuousDynkinInnovation w.1 j F ω start w.2 0) ∂P := by
    funext z
    exact completedHermitianBracketDensity_zero i j F ω start z
  have hlaw : HasLaw (fun z : (ℕ → ℝ) × (ℕ → Choice) => z.1 0)
      (expMeasure (2 : ℝ)) P := hasLaw_quenchedGap ω start 0
  have hmean : (∫ z : (ℕ → ℝ) × (ℕ → Choice), centeredHoldingReal (z.1 0) ∂P) = 0 := by
    have h := hlaw.integral_comp (f := centeredHoldingReal)
      measurable_centeredHoldingReal.aestronglyMeasurable
    simpa only [Function.comp_apply, integral_centeredHoldingReal] using h
  have hmeanC : (∫ z : (ℕ → ℝ) × (ℕ → Choice),
      ((centeredHoldingReal (z.1 0) : ℝ) : ℂ) ∂P) = 0 := by
    rw [integral_complex_ofReal, hmean]
    exact Complex.ofReal_zero
  have hH : hermitianHoldingDefectProcess i j F ω start 1 =
      hermitianHoldingDefectIncrement i j F ω start 0 := by
    funext z
    simp [hermitianHoldingDefectProcess]
  rw [hH]
  unfold hermitianHoldingDefectIncrement
  change (∫ z, ((centeredHoldingReal (z.1 0) : ℝ) : ℂ) * D z ∂P) = 0
  rw [hDconst, integral_mul_const, hmeanC, zero_mul]

private lemma integrable_completedJumpCompensatedHermitianProduct_one
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Integrable (completedJumpCompensatedHermitianProduct i j F ω start 1)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  unfold completedJumpCompensatedHermitianProduct
  exact (integrable_completedJumpRawProcess_mul_conj i j F ω start 1).sub
    (integrable_completedJumpHermitianCovariation i j F ω start 1)

private lemma integral_completedJumpCompensatedHermitianProduct_one
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    (∫ z, completedJumpCompensatedHermitianProduct i j F ω start 1 z
      ∂dynkinQuenchedClockSkeletonLaw ω start) = 0 := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let Q := completedJumpCompensatedHermitianProduct i j F ω start
  have hm := (martingale_completedJumpCompensatedHermitianProduct
    i j F ω start).condExp_ae_eq (Nat.zero_le 1)
  calc
    _ = ∫ z, P[Q 1 | completedJumpFiltration 0] z ∂P :=
      (integral_condExp (completedJumpFiltration.le 0)).symm
    _ = ∫ z, Q 0 z ∂P := integral_congr_ae hm
    _ = 0 := by simp [Q]

private lemma hermitianCorrection_zero_ae_eq_neg_fixedDefect
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    hermitianCurrentResidueCorrection i j F ω start 0 =ᵐ[
      independentQuenchedLaw ω start]
      -(completedJumpCompensatedHermitianProduct i j F ω start 1 -
        hermitianHoldingDefectProcess i j F ω start 1) := by
  let P := independentQuenchedLaw ω start
  let Q := completedJumpCompensatedHermitianProduct i j F ω start 1 -
    hermitianHoldingDefectProcess i j F ω start 1
  filter_upwards [ae_goodRateTwoGaps_quenched ω start] with z hg
  have hk := good_mem_initial_straddle z hg
  have hk' : z ∈ quenchedStraddle ((0 : ℝ≥0) : ℝ) 0 := by simpa using hk
  have hp := realizedHermitianProduct_eq_fixedOccupation_currentResidue_add_residual_of_good
    z hg i j F ω start hk'
    (firstArrivalHermitianOccupation_eq_fixed_add_current_of_good z hg i j F ω start 0)
  have hr := hermitianCompletedHoldingResidual_zero_of_good z hg i j F ω start
  rw [hr] at hp
  simp only [NNReal.coe_zero, realizedCorrectedVectorProcess,
    continuousCorrectedProcess_zero, fixedTimeHermitianOccupation,
    intervalIntegral.integral_same] at hp
  change hermitianCurrentResidueCorrection i j F ω start 0 z = -Q z
  dsimp only [Q]
  simp only [Pi.sub_apply]
  linear_combination -hp

/-- The initial mixed joint-natural projection also vanishes. Its expectation
is computed from the fixed index-one compensated product and holding defect. -/
theorem jointNaturalHermitianCurrentResidueProjection_eq_zero_at_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    jointNaturalHermitianCurrentResidueProjection i j F ω start 0 =ᵐ[
      independentQuenchedLaw ω start] 0 := by
  let P := independentQuenchedLaw ω start
  let C := hermitianCurrentResidueCorrection i j F ω start 0
  let Q := completedJumpCompensatedHermitianProduct i j F ω start 1 -
    hermitianHoldingDefectProcess i j F ω start 1
  have hrep : C =ᵐ[P] -Q := hermitianCorrection_zero_ae_eq_neg_fixedDefect i j F ω start
  have hcompInt : Integrable (completedJumpCompensatedHermitianProduct i j F ω start 1) P := by
    dsimp only [P]
    rw [independentQuenchedLaw_eq_dynkin]
    exact integrable_completedJumpCompensatedHermitianProduct_one i j F ω start
  have hholdInt : Integrable (hermitianHoldingDefectProcess i j F ω start 1) P := by
    dsimp only [P]
    rw [independentQuenchedLaw_eq_dynkin]
    exact integrable_hermitianHoldingDefectProcess_one_dynkin i j F ω start
  have hQint : Integrable Q P := hcompInt.sub hholdInt
  have hQzero : (∫ z, Q z ∂P) = 0 := by
    dsimp only [Q]
    change (∫ z, completedJumpCompensatedHermitianProduct i j F ω start 1 z -
      hermitianHoldingDefectProcess i j F ω start 1 z ∂P) = 0
    rw [integral_sub hcompInt hholdInt]
    dsimp only [P]
    rw [independentQuenchedLaw_eq_dynkin,
      integral_completedJumpCompensatedHermitianProduct_one,
      integral_hermitianHoldingDefectProcess_one_dynkin, sub_zero]
  have hCint : (∫ z, C z ∂P) = 0 := by
    calc
      _ = ∫ z, (-Q) z ∂P := integral_congr_ae hrep
      _ = -∫ z, Q z ∂P := integral_neg _
      _ = 0 := by rw [hQzero, neg_zero]
  change P[C | jointCorrectedNaturalFiltration F ω start 0] =ᵐ[P] 0
  rw [jointCorrectedNaturalFiltration_zero, condExp_bot]
  apply ae_of_all
  intro z
  change (∫ w, C w ∂P) = 0
  exact hCint

/-- The complete mixed correction has zero joint-natural projection at every
deterministic time, including the separately checked initial time. -/
theorem jointNaturalHermitianCurrentResidueProjection_eq_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    jointNaturalHermitianCurrentResidueProjection i j F ω start s =ᵐ[
      independentQuenchedLaw ω start] 0 := by
  by_cases hs : s = 0
  · subst s
    exact jointNaturalHermitianCurrentResidueProjection_eq_zero_at_zero i j F ω start
  · exact jointNaturalHermitianCurrentResidueProjection_eq_zero_of_pos i j F ω start
      (pos_iff_ne_zero.mpr hs)

/-- The fixed-time joint-natural projections of the complete mixed correction
form a martingale. This is a projection statement, not a common all-time
representative or an assertion that the correction path is zero. -/
theorem martingale_jointNaturalHermitianCurrentResidueProjection
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (jointNaturalHermitianCurrentResidueProjection i j F ω start)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let J := jointNaturalHermitianCurrentResidueProjection i j F ω start
  have hJadapt : StronglyAdapted N J := by
    intro t
    exact stronglyMeasurable_condExp
  refine ⟨hJadapt, ?_⟩
  intro s t hst
  have hct : P[J t | N s] =ᵐ[P] 0 := by
    have h := condExp_congr_ae (m := N s)
      (jointNaturalHermitianCurrentResidueProjection_eq_zero i j F ω start t)
    simpa using h
  have hs0 := jointNaturalHermitianCurrentResidueProjection_eq_zero i j F ω start s
  filter_upwards [hct, hs0] with z htz hsz
  change P[J t | N s] z = J s z
  rw [htz]
  exact hsz.symm

end

end SquareIce.FullPlaneWalk.CorrectedNaturalMixedPreStopping
