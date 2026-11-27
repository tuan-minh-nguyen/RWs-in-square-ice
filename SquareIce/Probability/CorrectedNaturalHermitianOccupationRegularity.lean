/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalHermitianCompensator
import SquareIce.Probability.CorrectedNaturalNormalizedGridOccupation
import SquareIce.Probability.CorrectedNaturalPredictableOccupation

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Regularity and diagonal normalization of literal mixed occupation

The mixed Hermitian occupation is a clock-subordinated interval integral.  Its
path continuity therefore needs no prefix reconstruction and no conditional
expectation modification.  Once the literal mixed occupation is jointly
natural adapted, the same every-path continuity proves strong predictability
and discharges the separate right-continuity premise of the residual-version
construction.

The Hermitian/minus-real compensator identities also give a common-event
identification of every diagonal density with the established real physical
density.  This is an AE statement about conditional-expectation
representatives, not an every-path rewriting of their definitions.  No joint
prefix reconstruction, null completion, residual deletion, or normalized
bracket convergence is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationRegularity

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonOptionalRepresentative
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalPredictableOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.NaturalPhysicalOccupationCandidate

/-- Strong predictability is inherited along a pointwise inclusion of the
underlying filtrations.  The proof compares the actual predictable sigma
algebras, not merely their fixed-time adapted sigma algebras. -/
lemma isStronglyPredictable_mono_filtration
    {Ω ι E : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace E] {ℱ 𝒢 : Filtration ι m} (hFG : ∀ t, ℱ t ≤ 𝒢 t)
    {u : ι → Ω → E} (hu : IsStronglyPredictable ℱ u) :
    IsStronglyPredictable 𝒢 u := by
  let _ : MeasurableSpace (ι × Ω) := 𝒢.predictable
  refine hu.mono ?_
  apply MeasurableSpace.generateFrom_le
  rintro S (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · exact measurableSet_predictable_singleton_bot_prod (hFG ⊥ A hA)
  · exact measurableSet_predictable_Ioi_prod (hFG i A hA)

/-- The literal mixed occupation starts at zero on every clock/choice fibre. -/
@[simp] theorem fixedTimeHermitianOccupation_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) :
    fixedTimeHermitianOccupation i j F ω start 0 z = 0 := by
  simp [fixedTimeHermitianOccupation]

/-- Exact interval increments, including the unfinished current interval at
both endpoints. -/
theorem fixedTimeHermitianOccupation_sub
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s t : ℝ≥0) (z : QuenchedSpace) :
    fixedTimeHermitianOccupation i j F ω start t z -
        fixedTimeHermitianOccupation i j F ω start s z =
      ∫ u in (s : ℝ)..(t : ℝ), hermitianOccupationDensity i j F ω start
        ((realizedJumpClock z.1).count u) z := by
  let c := realizedJumpClock z.1
  let A : ℕ → ℂ := fun k => hermitianOccupationDensity i j F ω start k z
  have h := intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable_subordinate A 0 (s : ℝ))
    (c.intervalIntegrable_subordinate A (s : ℝ) (t : ℝ))
  change (∫ u in (0 : ℝ)..(t : ℝ), A (c.count u)) -
    (∫ u in (0 : ℝ)..(s : ℝ), A (c.count u)) =
      ∫ u in (s : ℝ)..(t : ℝ), A (c.count u)
  linear_combination -h

/-- Every sample path of the literal mixed occupation is continuous.  Neither
adaptedness nor a density bound is needed: nonexplosiveness of each realized
clock supplies local interval integrability of its finite complex densities. -/
theorem continuous_fixedTimeHermitianOccupation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) :
    Continuous (fun s : ℝ≥0 => fixedTimeHermitianOccupation i j F ω start s z) := by
  let c := realizedJumpClock z.1
  let A : ℕ → ℂ := fun k => hermitianOccupationDensity i j F ω start k z
  have hR : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, A (c.count u)) :=
    intervalIntegral.continuous_primitive
      (fun a b => c.intervalIntegrable_subordinate A a b) 0
  exact hR.comp NNReal.continuous_coe

/-- Joint-natural adaptedness is now sufficient for strong predictability of
the *literal* mixed occupation.  This is not a separately selected predictable
version and does not assume null visibility. -/
theorem isStronglyPredictable_fixedTimeHermitianOccupation_of_adapted
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hOadapt : StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
      (fixedTimeHermitianOccupation i j F ω start)) :
    IsStronglyPredictable (jointCorrectedNaturalFiltration F ω start)
      (fixedTimeHermitianOccupation i j F ω start) := by
  apply isStronglyPredictable_of_stronglyAdapted_of_isLeftContinuous hOadapt
  intro z t
  exact (continuous_fixedTimeHermitianOccupation i j F ω start z).continuousWithinAt

/-- The every-path right-continuity input to the common residual-version
construction is redundant after the preceding path theorem.  Joint-natural
adaptedness remains an explicit and genuinely unresolved hypothesis. -/
theorem exists_rightContinuous_stronglyAdapted_residualProjection_version_of_adapted
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hOadapt : StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
      (fixedTimeHermitianOccupation i j F ω start)) :
    ∃ Q : ℝ≥0 → QuenchedSpace → ℂ,
      StronglyAdapted (jointCorrectedNaturalFiltration F ω start) Q ∧
      (∀ z t, ContinuousWithinAt (fun u => Q u z) (Set.Ici t) t) ∧
      (∀ t, Q t =ᵐ[independentQuenchedLaw ω start]
        jointNaturalHermitianResidualProjection i j F ω start t) ∧
      Martingale Q (jointCorrectedNaturalFiltration F ω start)
        (independentQuenchedLaw ω start) :=
  exists_rightContinuous_stronglyAdapted_residualProjection_version
    i j F ω start hOadapt (fun z _t =>
      (continuous_fixedTimeHermitianOccupation i j F ω start z).continuousWithinAt)

/-- If one fibre has a uniform cap on every completed Hermitian density, its
ordered mixed-occupation increments satisfy the corresponding Lipschitz bound.
The factor two is exactly the rate-two occupation normalization. -/
theorem norm_fixedTimeHermitianOccupation_sub_le_of_density_bound
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) {C : ℝ}
    (hA : ∀ k, ‖completedHermitianBracketDensity i j F ω start k z‖ ≤ C)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ‖fixedTimeHermitianOccupation i j F ω start t z -
        fixedTimeHermitianOccupation i j F ω start s z‖ ≤
      2 * C * ((t : ℝ) - (s : ℝ)) := by
  rw [fixedTimeHermitianOccupation_sub]
  have hstR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u : ℝ => hermitianOccupationDensity i j F ω start
      ((realizedJumpClock z.1).count u) z)
    (a := (s : ℝ)) (b := (t : ℝ)) (C := 2 * C) (fun u _hu => by
      unfold hermitianOccupationDensity
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact mul_le_mul_of_nonneg_left (hA ((realizedJumpClock z.1).count u))
        (by norm_num))
  rw [abs_of_nonneg (sub_nonneg.mpr hstR)] at hnorm
  exact hnorm

/-- One common quenched event supports the energy-cap estimate at every ordered
pair of nonnegative times.  The two-axis constant is preserved literally. -/
theorem ae_norm_fixedTimeHermitianOccupation_sub_le
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ {s t : ℝ≥0}, s ≤ t →
      ‖fixedTimeHermitianOccupation i j F ω start t z -
          fixedTimeHermitianOccupation i j F ω start s z‖ ≤
        2 * (completedJumpEnergyCap i F ω start +
          completedJumpEnergyCap j F ω start) * ((t : ℝ) - (s : ℝ)) := by
  have hden : ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ k,
      ‖completedHermitianBracketDensity i j F ω start k z‖ ≤
        completedJumpEnergyCap i F ω start + completedJumpEnergyCap j F ω start := by
    rw [independentQuenchedLaw_eq_dynkin]
    exact ae_all_iff.2 (completedHermitianBracketDensity_norm_le_energy i j F ω start)
  filter_upwards [hden] with z hz
  intro s t hst
  exact norm_fixedTimeHermitianOccupation_sub_le_of_density_bound
    i j F ω start z hz hst

/-- On one common event, every diagonal completed Hermitian density is the
real completed-arrival bracket density embedded in `ℂ`. -/
theorem ae_completedHermitianBracketDensity_self_eq_ofReal
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ k,
      completedHermitianBracketDensity i i F ω start k z =
        (completedJumpBracketDensity i F ω start k z : ℂ) := by
  rw [independentQuenchedLaw_eq_dynkin]
  have hcov : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, ∀ n,
      completedJumpHermitianCovariation i i F ω start n z =
        (completedJumpCumulativeBracket i F ω start n z : ℂ) := by
    exact ae_all_iff.2 (completedJumpHermitianCovariation_diagonal_ae_eq i F ω start)
  filter_upwards [hcov] with z hz
  intro k
  unfold completedHermitianBracketDensity
  rw [hz (k + 1), hz k]
  unfold completedJumpCumulativeBracket
  rw [Finset.sum_range_succ]
  simp only [Pi.add_apply, Finset.sum_apply, Complex.ofReal_add,
    Complex.ofReal_sum]
  ring

/-- The rate-two diagonal Hermitian occupation density agrees with the actual
physical jump bracket density on one common event. -/
theorem ae_hermitianOccupationDensity_self_eq_ofReal
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ k,
      hermitianOccupationDensity i i F ω start k z =
        (physicalJumpBracketDensity i F ω start k z : ℂ) := by
  filter_upwards [ae_completedHermitianBracketDensity_self_eq_ofReal i F ω start]
    with z hz
  intro k
  unfold hermitianOccupationDensity
  rw [hz k, physicalJumpBracketDensity_eq_two_completed]
  push_cast
  ring

/-- **Common-event diagonal normalization.**  The literal diagonal mixed
occupation is indistinguishable from the complex embedding of the established
real physical occupation.  This is stronger than a separately proved AE
identity at each deterministic time and is obtained without reconstruction. -/
theorem ae_fixedTimeHermitianOccupation_self_eq_ofReal
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ s : ℝ≥0,
      fixedTimeHermitianOccupation i i F ω start s z =
        (fixedTimePhysicalBracketOccupation i F ω start s z : ℂ) := by
  filter_upwards [ae_hermitianOccupationDensity_self_eq_ofReal i F ω start]
    with z hz
  intro s
  unfold fixedTimeHermitianOccupation fixedTimePhysicalBracketOccupation
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro u _hu
  exact hz ((realizedJumpClock z.1).count u)

/-- **Common diagonal mixed-occupation representative.**  A one-axis prefix
reconstruction gives a strongly predictable process on the genuine joint
natural filtration, indistinguishable from the literal diagonal mixed
occupation.  The two sigma-algebra inclusions (one-axis to joint and real to
complex) and both common events are explicit.  No off-diagonal analogue or
literal unreconstructed adaptedness is asserted. -/
theorem exists_isStronglyPredictable_hermitianOccupationVersion_self
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s) :
    ∃ A : ℝ≥0 → QuenchedSpace → ℂ,
      IsStronglyPredictable (jointCorrectedNaturalFiltration F ω start) A ∧
      (∀ᵐ z ∂independentQuenchedLaw ω start, ∀ t,
        A t z = fixedTimeHermitianOccupation i i F ω start t z) ∧
      ∀ t, A t =ᵐ[independentQuenchedLaw ω start]
        fixedTimeHermitianOccupation i i F ω start t := by
  obtain ⟨A, hApred, hAall, _hAfixed⟩ :=
    exists_isStronglyPredictable_occupationVersion R
  let C : ℝ≥0 → QuenchedSpace → ℂ := fun t z => (A t z : ℂ)
  have hlift : IsStronglyPredictable (jointCorrectedNaturalFiltration F ω start) A :=
    isStronglyPredictable_mono_filtration
      (correctedPastSigma_le_jointCorrectedPastSigma i F ω start) hApred
  have hCpred : IsStronglyPredictable (jointCorrectedNaturalFiltration F ω start) C := by
    change StronglyMeasurable[(jointCorrectedNaturalFiltration F ω start).predictable]
      (fun p : ℝ≥0 × QuenchedSpace => ((A p.1 p.2 : ℝ) : ℂ))
    exact Complex.continuous_ofReal.comp_stronglyMeasurable hlift
  have hall : ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ t,
      C t z = fixedTimeHermitianOccupation i i F ω start t z := by
    filter_upwards [hAall, ae_fixedTimeHermitianOccupation_self_eq_ofReal i F ω start]
      with z hreal hherm
    intro t
    change (A t z : ℂ) = _
    rw [hreal t, hherm t]
  refine ⟨C, hCpred, hall, fun t => ?_⟩
  filter_upwards [hall] with z hz
  exact hz t

/-- The real-line extension by the standard positive-part time map.  Negative
times have occupation zero by definition; no new process or correction term is
introduced. -/
noncomputable def fixedTimeHermitianOccupationReal
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ) (z : QuenchedSpace) : ℂ :=
  fixedTimeHermitianOccupation i j F ω start (Real.toNNReal t) z

@[simp] theorem fixedTimeHermitianOccupationReal_coe
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) (z : QuenchedSpace) :
    fixedTimeHermitianOccupationReal i j F ω start (t : ℝ) z =
      fixedTimeHermitianOccupation i j F ω start t z := by
  simp [fixedTimeHermitianOccupationReal]

/-- A pointwise ordered-increment bound gives a genuine Lipschitz path on the
nonnegative time domain. -/
theorem lipschitzWith_fixedTimeHermitianOccupation_of_increment_bound
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ {s t : ℝ≥0}, s ≤ t →
      ‖fixedTimeHermitianOccupation i j F ω start t z -
          fixedTimeHermitianOccupation i j F ω start s z‖ ≤
        2 * C * ((t : ℝ) - (s : ℝ))) :
    LipschitzWith (Real.toNNReal (2 * C))
      (fun s : ℝ≥0 => fixedTimeHermitianOccupation i j F ω start s z) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  have htwo : 0 ≤ 2 * C := mul_nonneg (by norm_num) hC
  rw [Real.coe_toNNReal _ htwo, NNReal.dist_eq]
  rcases le_total s t with hst | hts
  · have hstR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    rw [abs_of_nonpos (sub_nonpos.mpr hstR), neg_sub, dist_comm,
      dist_eq_norm]
    exact h hst
  · have htsR : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast hts
    rw [abs_of_nonneg (sub_nonneg.mpr htsR), dist_eq_norm]
    exact h hts

/-- The common energy event makes the literal mixed occupation globally
Lipschitz on every admitted fibre, with exactly the two-axis cap. -/
theorem ae_lipschitzWith_fixedTimeHermitianOccupation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ∀ᵐ z ∂independentQuenchedLaw ω start,
      LipschitzWith (Real.toNNReal (2 * (completedJumpEnergyCap i F ω start +
        completedJumpEnergyCap j F ω start)))
        (fun s : ℝ≥0 => fixedTimeHermitianOccupation i j F ω start s z) := by
  filter_upwards [ae_norm_fixedTimeHermitianOccupation_sub_le i j F ω start]
    with z hz
  exact lipschitzWith_fixedTimeHermitianOccupation_of_increment_bound
    i j F ω start z (add_nonneg (completedJumpEnergyCap_nonneg i F ω start)
      (completedJumpEnergyCap_nonneg j F ω start)) hz

/-- The same event controls the real-line extension. -/
theorem ae_lipschitzWith_fixedTimeHermitianOccupationReal
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ∀ᵐ z ∂independentQuenchedLaw ω start,
      LipschitzWith (Real.toNNReal (2 * (completedJumpEnergyCap i F ω start +
        completedJumpEnergyCap j F ω start)))
        (fun t : ℝ => fixedTimeHermitianOccupationReal i j F ω start t z) := by
  filter_upwards [ae_lipschitzWith_fixedTimeHermitianOccupation i j F ω start]
    with z hz
  simpa only [fixedTimeHermitianOccupationReal, Function.comp_def, mul_one] using
    hz.comp Real.lipschitzWith_toNNReal

/-- Consequently the literal mixed occupation has locally bounded variation on
its actual nonnegative-time domain, again on one common quenched event. -/
theorem ae_locallyBoundedVariationOn_fixedTimeHermitianOccupation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ∀ᵐ z ∂independentQuenchedLaw ω start,
      LocallyBoundedVariationOn
        (fun s : ℝ≥0 => fixedTimeHermitianOccupation i j F ω start s z) Set.univ := by
  filter_upwards [ae_lipschitzWith_fixedTimeHermitianOccupationReal i j F ω start]
    with z hz
  have hcoe : LocallyBoundedVariationOn (fun t : ℝ≥0 => (t : ℝ)) Set.univ :=
    ((show Monotone (fun t : ℝ≥0 => (t : ℝ)) from
      fun _ _ h => by exact_mod_cast h).monotoneOn Set.univ).locallyBoundedVariationOn
  intro a b _ha _hb
  have hcomp := hz.comp_boundedVariationOn (hcoe a b (Set.mem_univ a) (Set.mem_univ b))
  simpa only [Function.comp_def, fixedTimeHermitianOccupationReal,
    Real.toNNReal_coe] using hcomp

end

end SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationRegularity
