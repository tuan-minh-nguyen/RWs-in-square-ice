/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.CorrectedNaturalDiagonalProjectedOccupationOrder

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Mixed Hermitian occupation from one-axis prefix reconstruction

The completed mixed Hermitian density is measurable from the strict real-time
clock/choice prefix. Consequently one-axis `CorrectedNaturalPrefixReconstruction`,
which reconstructs that entire prefix, also reconstructs the occupation for
*every* ordered pair of axes. Null visibility then gives exact joint-natural
adaptedness of the literal mixed occupation. Its already proved path
continuity gives strong predictability, and the existing all-count compensator
becomes a martingale with this same common continuous process.

The hypotheses `R` and `hnull` are retained verbatim. This is not a
construction of either hypothesis for the intended square-ice law, and the
known native lost-prefix examples are not asserted to satisfy them. No
normalized bracket limit, tightness, FCLT or QIP is claimed.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationAdaptation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedCurrentCompensation
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedZeroArrival
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationRegularity
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonOrderedResidual
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonOptionalRepresentative
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.PhysicalNaturalPrefixOccupation

/-- The mixed completed-arrival density is exactly strictly-prefix measurable.
This is the public mixed analogue of the real diagonal density statement. -/
theorem stronglyMeasurable_completedHermitianBracketDensity_realTimePast
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (k : ℕ) :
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

/-- The completed mixed covariation is strictly-prefix measurable. -/
theorem stronglyMeasurable_completedJumpHermitianCovariation_realTimePast
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (k : ℕ) :
    StronglyMeasurable[realTimeStratumPast k]
      (completedJumpHermitianCovariation i j F ω start k) := by
  have heq (z : QuenchedSpace) :
      (∑ l ∈ Finset.range k, completedHermitianBracketDensity i j F ω start l z) =
        completedJumpHermitianCovariation i j F ω start k z := by
    simpa only [completedHermitianBracketDensity,
      completedJumpHermitianCovariation_zero, sub_zero] using
      (Finset.sum_range_sub
        (fun l => completedJumpHermitianCovariation i j F ω start l z) k)
  have hfun : completedJumpHermitianCovariation i j F ω start k =
      ∑ l ∈ Finset.range k, completedHermitianBracketDensity i j F ω start l := by
    funext z
    rw [Finset.sum_apply]
    exact (heq z).symm
  rw [hfun]
  apply Finset.stronglyMeasurable_sum
  intro l hl
  exact (stronglyMeasurable_completedHermitianBracketDensity_realTimePast
    i j F ω start l).mono (realTimeStratumPast_mono
      (Nat.le_of_lt (Finset.mem_range.mp hl)))

/-- Exact occupied mixed bracket at arbitrary time, retaining the completed
centred-holding terms and the unfinished current interval. -/
theorem fixedTimeHermitianOccupation_eq_explicit
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : QuenchedSpace) :
    fixedTimeHermitianOccupation i j F ω start s z =
      completedJumpHermitianCovariation i j F ω start
        ((realizedJumpClock z.1).count (s : ℝ)) z +
      (∑ k ∈ Finset.range ((realizedJumpClock z.1).count (s : ℝ)),
        (2 * (realizedHoldingTime z.1 k - 1 / 2)) •
          completedHermitianBracketDensity i j F ω start k z) +
      ((s : ℝ) - ∑ k ∈ Finset.range ((realizedJumpClock z.1).count (s : ℝ)),
        realizedHoldingTime z.1 k) •
        hermitianOccupationDensity i j F ω start
          ((realizedJumpClock z.1).count (s : ℝ)) z := by
  let c := realizedJumpClock z.1
  let D : ℕ → ℂ := fun k => completedHermitianBracketDensity i j F ω start k z
  have hcov (k : ℕ) : completedJumpHermitianCovariation i j F ω start k z =
      ∑ l ∈ Finset.range k, D l := by
    simpa only [D, completedHermitianBracketDensity,
      completedJumpHermitianCovariation_zero, sub_zero] using
      (Finset.sum_range_sub
        (fun l => completedJumpHermitianCovariation i j F ω start l z) k).symm
  have hcompleted (k : ℕ) :
      (∑ l ∈ Finset.range k, c.holdingTime l • hermitianOccupationDensity
        i j F ω start l z) =
      completedJumpHermitianCovariation i j F ω start k z +
        ∑ l ∈ Finset.range k, (2 * (c.holdingTime l - 1 / 2)) • D l := by
    rw [hcov]
    simp only [hermitianOccupationDensity, Complex.real_smul]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _hl
    push_cast
    ring
  change (∫ u in (0 : ℝ)..(s : ℝ),
    hermitianOccupationDensity i j F ω start (c.count u) z) = _
  rw [c.integral_subordinate
    (fun k => hermitianOccupationDensity i j F ω start k z) (s : ℝ)]
  change (∑ k ∈ Finset.range (c.count (s : ℝ)), c.holdingTime k •
      hermitianOccupationDensity i j F ω start k z) + _ = _
  rw [hcompleted]
  congr 2
  rw [jumpClock_holdingStart_eq_sum_holdingTime]
  rfl

/-- Strict-prefix representative of the mixed occupied integral. Raw gaps are
used deliberately; on good fibres they are the realized holding times. -/
noncomputable def strictPrefixHermitianOccupation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (k : ℕ) (z : QuenchedSpace) : ℂ :=
  completedJumpHermitianCovariation i j F ω start k z +
    (∑ l ∈ Finset.range k, (2 * (z.1 l - 1 / 2)) •
      completedHermitianBracketDensity i j F ω start l z) +
    realTimePrefixAge s k z • hermitianOccupationDensity i j F ω start k z

/-- All mixed completed, holding and unfinished-current data are measurable
from the strict clock/choice prefix. -/
theorem stronglyMeasurable_strictPrefixHermitianOccupation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (k : ℕ) :
    StronglyMeasurable[realTimeStratumPast k]
      (strictPrefixHermitianOccupation i j F ω start s k) := by
  apply StronglyMeasurable.add
  · apply StronglyMeasurable.add
    · exact stronglyMeasurable_completedJumpHermitianCovariation_realTimePast
        i j F ω start k
    · have heq : (fun z : QuenchedSpace => ∑ l ∈ Finset.range k,
          (2 * (z.1 l - 1 / 2)) •
            completedHermitianBracketDensity i j F ω start l z) =
          ∑ l ∈ Finset.range k, fun z : QuenchedSpace =>
            (2 * (z.1 l - 1 / 2)) •
              completedHermitianBracketDensity i j F ω start l z := by
        funext z
        simp only [Finset.sum_apply]
      rw [heq]
      apply Finset.stronglyMeasurable_sum
      intro l hl
      exact ((stronglyMeasurable_rawGap_le_stratumPast
        (Finset.mem_range.mp hl)).sub stronglyMeasurable_const).const_mul 2 |>.smul
        ((stronglyMeasurable_completedHermitianBracketDensity_realTimePast
          i j F ω start l).mono (realTimeStratumPast_mono
            (Nat.le_of_lt (Finset.mem_range.mp hl))))
  · apply StronglyMeasurable.smul (stronglyMeasurable_realTimePrefixAge s k)
    exact stronglyMeasurable_const.mul
      (stronglyMeasurable_completedHermitianBracketDensity_realTimePast
        i j F ω start k)

/-- On every good count stratum the strict-prefix representative is exactly
the literal mixed occupation, with no conditional-expectation modification. -/
theorem fixedTimeHermitianOccupation_eq_strictPrefix_of_mem_goodStratum
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} {k : ℕ} {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s k) :
    fixedTimeHermitianOccupation i j F ω start s z =
      strictPrefixHermitianOccupation i j F ω start s k z := by
  have hcount : (realizedJumpClock z.1).count (s : ℝ) = k := by
    change ClockBridge.realizedCount z.1 s = k
    rw [realizedCount_eq_of_good z.1 hz.2]
    calc
      count canonicalGap s z.1 = realTimeStratifiedCount s z :=
        (realTimeStratifiedCount_eq_count_of_good hz.2).symm
      _ = k := realTimeStratifiedCount_eq_of_mem_goodStratum hz
  rw [fixedTimeHermitianOccupation_eq_explicit, hcount]
  have hH (l : ℕ) : realizedHoldingTime z.1 l = z.1 l :=
    realizedHoldingTime_of_good z.1 hz.2 l
  simp_rw [hH]
  rfl

/-- Doob--Dynkin factor of the strict-prefix mixed occupation through the
strict clock/choice prefix before jump `a+1`. -/
noncomputable def strictPrefixHermitianOccupationFactor
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (a : ℕ) : RealTimePastData a → ℂ :=
  Classical.choose
    (stronglyMeasurable_strictPrefixHermitianOccupation
      i j F ω start s (a + 1)).exists_eq_measurable_comp

lemma stronglyMeasurable_strictPrefixHermitianOccupationFactor
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (a : ℕ) :
    StronglyMeasurable (strictPrefixHermitianOccupationFactor i j F ω start s a) :=
  (Classical.choose_spec
    (stronglyMeasurable_strictPrefixHermitianOccupation
      i j F ω start s (a + 1)).exists_eq_measurable_comp).1

lemma strictPrefixHermitianOccupation_eq_factor
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (a : ℕ) :
    strictPrefixHermitianOccupation i j F ω start s (a + 1) =
      strictPrefixHermitianOccupationFactor i j F ω start s a ∘ realTimePast a :=
  (Classical.choose_spec
    (stronglyMeasurable_strictPrefixHermitianOccupation
      i j F ω start s (a + 1)).exists_eq_measurable_comp).2

/-- Constant mixed occupation on the zero-arrival stratum. -/
noncomputable def initialStratumHermitianOccupation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : ℂ :=
  (s : ℝ) • (2 * ∫ w, rawContinuousDynkinInnovation w.1 i F ω start w.2 0 *
    conj (rawContinuousDynkinInnovation w.1 j F ω start w.2 0)
    ∂dynkinQuenchedClockSkeletonLaw ω start)

lemma strictPrefixHermitianOccupation_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : QuenchedSpace) :
    strictPrefixHermitianOccupation i j F ω start s 0 z =
      initialStratumHermitianOccupation i j F ω start s := by
  simp [strictPrefixHermitianOccupation, initialStratumHermitianOccupation,
    realTimePrefixAge, hermitianOccupationDensity,
    completedJumpHermitianCovariation_zero, completedHermitianBracketDensity_zero]

/-- On a good positive-count stratum, the reconstructed mixed piece uses the
whole prefix returned by reconstruction of just one corrected coordinate. -/
noncomputable def reconstructedHermitianOccupationPiece
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice} {s : ℝ≥0}
    (R : CorrectedNaturalPrefixReconstruction r F ω start s)
    (i j : Axis) (k : ℕ) : QuenchedSpace → ℂ :=
  match k with
  | 0 => fun _ => initialStratumHermitianOccupation i j F ω start s
  | a + 1 => fun z => strictPrefixHermitianOccupationFactor i j F ω start s a
      (R.reconstruct a (correctedPastPath r F ω start s z))

lemma stronglyMeasurable_reconstructedHermitianOccupationPiece
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice} {s : ℝ≥0}
    (R : CorrectedNaturalPrefixReconstruction r F ω start s) (i j : Axis) (k : ℕ) :
    StronglyMeasurable[correctedNaturalFiltration r F ω start s]
      (reconstructedHermitianOccupationPiece R i j k) := by
  cases k with
  | zero => exact stronglyMeasurable_const
  | succ a =>
      exact (stronglyMeasurable_strictPrefixHermitianOccupationFactor
        i j F ω start s a).comp_measurable
          ((R.measurable_reconstruct a).comp
            (measurable_correctedPastPath_own r F ω start s))

lemma reconstructedHermitianOccupationPiece_eq_strictPrefix_of_mem_goodStratum
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice} {s : ℝ≥0}
    (R : CorrectedNaturalPrefixReconstruction r F ω start s) (i j : Axis)
    {k : ℕ} {z : QuenchedSpace} (hz : z ∈ goodRealTimeStratum s k) :
    reconstructedHermitianOccupationPiece R i j k z =
      strictPrefixHermitianOccupation i j F ω start s k z := by
  cases k with
  | zero => exact (strictPrefixHermitianOccupation_zero i j F ω start s z).symm
  | succ a =>
      change strictPrefixHermitianOccupationFactor i j F ω start s a
        (R.reconstruct a (correctedPastPath r F ω start s z)) = _
      rw [R.reconstruct_eq_realTimePast hz]
      exact congrFun (strictPrefixHermitianOccupation_eq_factor
        i j F ω start s a) z |>.symm

lemma exists_correctedNaturalHermitianOccupationVersion
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice} {s : ℝ≥0}
    (R : CorrectedNaturalPrefixReconstruction r F ω start s) (i j : Axis) :
    ∃ f : QuenchedSpace → ℂ,
      Measurable[correctedNaturalFiltration r F ω start s] f ∧
      ∀ k, EqOn f (reconstructedHermitianOccupationPiece R i j k)
        (goodRealTimeStratum s k) := by
  apply exists_measurable_piecewise (goodRealTimeStratum s) R.stratum_measurable
    (reconstructedHermitianOccupationPiece R i j)
    (fun k => (stronglyMeasurable_reconstructedHermitianOccupationPiece
      R i j k).measurable)
  intro a b hab z hz
  exact (Set.disjoint_left.mp (pairwise_disjoint_goodRealTimeStratum s hab)
    hz.1 hz.2).elim

/-- A one-axis-corrected-natural measurable mixed-occupation version. -/
noncomputable def correctedNaturalHermitianOccupationVersion
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice} {s : ℝ≥0}
    (R : CorrectedNaturalPrefixReconstruction r F ω start s) (i j : Axis) :
    QuenchedSpace → ℂ :=
  Classical.choose (exists_correctedNaturalHermitianOccupationVersion R i j)

lemma measurable_correctedNaturalHermitianOccupationVersion
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice} {s : ℝ≥0}
    (R : CorrectedNaturalPrefixReconstruction r F ω start s) (i j : Axis) :
    Measurable[correctedNaturalFiltration r F ω start s]
      (correctedNaturalHermitianOccupationVersion R i j) :=
  (Classical.choose_spec (exists_correctedNaturalHermitianOccupationVersion R i j)).1

lemma stronglyMeasurable_correctedNaturalHermitianOccupationVersion
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice} {s : ℝ≥0}
    (R : CorrectedNaturalPrefixReconstruction r F ω start s) (i j : Axis) :
    StronglyMeasurable[correctedNaturalFiltration r F ω start s]
      (correctedNaturalHermitianOccupationVersion R i j) :=
  (measurable_correctedNaturalHermitianOccupationVersion R i j).stronglyMeasurable

lemma correctedNaturalHermitianOccupationVersion_eq_occupation_of_mem_goodStratum
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice} {s : ℝ≥0}
    (R : CorrectedNaturalPrefixReconstruction r F ω start s) (i j : Axis)
    {k : ℕ} {z : QuenchedSpace} (hz : z ∈ goodRealTimeStratum s k) :
    correctedNaturalHermitianOccupationVersion R i j z =
      fixedTimeHermitianOccupation i j F ω start s z := by
  calc
    correctedNaturalHermitianOccupationVersion R i j z =
        reconstructedHermitianOccupationPiece R i j k z :=
      (Classical.choose_spec
        (exists_correctedNaturalHermitianOccupationVersion R i j)).2 k hz
    _ = strictPrefixHermitianOccupation i j F ω start s k z :=
      reconstructedHermitianOccupationPiece_eq_strictPrefix_of_mem_goodStratum R i j hz
    _ = fixedTimeHermitianOccupation i j F ω start s z :=
      (fixedTimeHermitianOccupation_eq_strictPrefix_of_mem_goodStratum
        i j F ω start hz).symm

/-- The reconstructed mixed version agrees with the literal occupied integral
almost surely at its prescribed deterministic time. -/
theorem correctedNaturalHermitianOccupationVersion_ae_eq_occupation
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice} {s : ℝ≥0}
    (R : CorrectedNaturalPrefixReconstruction r F ω start s) (i j : Axis) :
    correctedNaturalHermitianOccupationVersion R i j =ᵐ[independentQuenchedLaw ω start]
      fixedTimeHermitianOccupation i j F ω start s := by
  filter_upwards [ae_mem_iUnion_goodRealTimeStratum ω start s] with z hz
  obtain ⟨k, hk⟩ := mem_iUnion.mp hz
  exact correctedNaturalHermitianOccupationVersion_eq_occupation_of_mem_goodStratum
    R i j hk

/-- Transport exact strong measurability across an AE equality when the target
sigma-algebra contains every ambient null set (complex-valued form). -/
lemma stronglyMeasurable_of_ae_eq_of_null_sets_complex
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {m : MeasurableSpace Ω} {f g : Ω → ℂ}
    (hnull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[m] A)
    (hg : StronglyMeasurable[m] g) (hfg : f =ᵐ[μ] g) :
    StronglyMeasurable[m] f := by
  apply Measurable.stronglyMeasurable
  intro B hB
  let D : Set Ω := {z | f z ≠ g z}
  have hD : μ D = 0 := by
    have hEq : {z | f z = g z} ∈ ae μ := hfg
    have hcompl := mem_ae_iff.mp hEq
    change μ {z | f z = g z}ᶜ = 0
    exact hcompl
  have hsub {A : Set Ω} (hAD : A ⊆ D) : MeasurableSet[m] A :=
    hnull A (measure_mono_null hAD hD)
  have hpre : f ⁻¹' B = (g ⁻¹' B \ D) ∪ (f ⁻¹' B ∩ D) := by
    ext z
    by_cases hzD : z ∈ D
    · simp [hzD]
    · have hz : f z = g z := by simpa [D] using hzD
      simp [hzD, hz]
  rw [hpre]
  exact ((hg.measurable hB).diff (hnull D hD)).union (hsub inter_subset_right)

/-- Conditional exact one-axis-natural measurability of the literal mixed
occupation for every ordered pair of axes. -/
theorem stronglyMeasurable_fixedTimeHermitianOccupation_of_reconstruction
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice} {s : ℝ≥0}
    (R : CorrectedNaturalPrefixReconstruction r F ω start s) (i j : Axis)
    (hnull : ∀ A : Set QuenchedSpace, independentQuenchedLaw ω start A = 0 →
      MeasurableSet[correctedNaturalFiltration r F ω start s] A) :
    StronglyMeasurable[correctedNaturalFiltration r F ω start s]
      (fixedTimeHermitianOccupation i j F ω start s) :=
  stronglyMeasurable_of_ae_eq_of_null_sets_complex hnull
    (stronglyMeasurable_correctedNaturalHermitianOccupationVersion R i j)
    (correctedNaturalHermitianOccupationVersion_ae_eq_occupation R i j).symm

/-- One-axis prefix reconstruction and null visibility make the literal mixed
occupation jointly natural adapted for *all* axes, including cross axes. -/
theorem stronglyAdapted_fixedTimeHermitianOccupation_of_reconstruction
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction r F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration r F ω start s] A) (i j : Axis) :
    StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
      (fixedTimeHermitianOccupation i j F ω start) := by
  intro s
  exact (stronglyMeasurable_fixedTimeHermitianOccupation_of_reconstruction
    (R s) i j (hnull s)).mono
      (correctedPastSigma_le_jointCorrectedPastSigma r F ω start s)

/-- The common literal mixed occupation is strongly predictable on the actual
joint corrected-natural filtration. -/
theorem isStronglyPredictable_fixedTimeHermitianOccupation_of_reconstruction
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction r F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration r F ω start s] A) (i j : Axis) :
    IsStronglyPredictable (jointCorrectedNaturalFiltration F ω start)
      (fixedTimeHermitianOccupation i j F ω start) :=
  isStronglyPredictable_fixedTimeHermitianOccupation_of_adapted i j F ω start
    (stronglyAdapted_fixedTimeHermitianOccupation_of_reconstruction R hnull i j)

/-- Under `R, hnull`, the fixed-time projection has the common literal mixed
occupation itself as its version, for every ordered pair of axes. -/
theorem jointNaturalHermitianOccupationProjection_eq_fixedTime_of_reconstruction
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction r F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration r F ω start s] A)
    (i j : Axis) (t : ℝ≥0) :
    jointNaturalHermitianOccupationProjection i j F ω start t =ᵐ[
      independentQuenchedLaw ω start] fixedTimeHermitianOccupation i j F ω start t := by
  unfold jointNaturalHermitianOccupationProjection
  exact ae_of_all _ fun z => congrFun
    (condExp_of_stronglyMeasurable
      ((jointCorrectedNaturalFiltration F ω start).le t)
      (stronglyAdapted_fixedTimeHermitianOccupation_of_reconstruction R hnull i j t)
      (integrable_fixedTimeHermitianOccupation i j F ω start t)) z

/-- The actual mixed Hermitian product minus the common literal occupation is
a joint-natural martingale for every ordered pair of axes. -/
theorem martingale_hermitianProduct_sub_fixedTimeOccupation_of_reconstruction
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction r F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration r F ω start s] A) (i j : Axis) :
    Martingale (fun (t : ℝ≥0) z => realizedCorrectedVectorProcess F ω start t z i *
      conj (realizedCorrectedVectorProcess F ω start t z j) -
      fixedTimeHermitianOccupation i j F ω start t z)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start) :=
  martingale_hermitianProduct_sub_occupation i j F ω start
    (stronglyAdapted_fixedTimeHermitianOccupation_of_reconstruction R hnull i j)

/-- The full all-count product decomposition is retained on one common event:
no signed remaining-current occupation, unfinished self/cross residue or
completed/holding residual is deleted. -/
theorem ae_realizedHermitianProduct_decomposition
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ s : ℝ≥0,
      realizedCorrectedVectorProcess F ω start s z i *
        conj (realizedCorrectedVectorProcess F ω start s z j) =
      fixedTimeHermitianOccupation i j F ω start s z +
        hermitianCurrentResidueCorrection i j F ω start s z +
        hermitianCompletedHoldingResidual i j F ω start s z := by
  filter_upwards [ae_cadlag_and_realizedHermitianProduct_decomposition i j F ω start]
    with z hz
  exact hz.2

/-- Normalized finite-grid law using the same common literal occupation. The
conditional increments still include every unfinished-current and completed/
holding contribution through the all-count compensation theorem. -/
theorem normalizedContinuousWindowGridCovariation_eq_sum_occupation_of_reconstruction
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction r F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration r F ω start s] A)
    (a : ℝ) (i j : Axis) (s δ : ℝ≥0) (n : ℕ) :
    normalizedContinuousWindowGridCovariation a i j F ω start s δ n =ᵐ[
      independentQuenchedLaw ω start] fun z => ∑ k ∈ Finset.range n,
        (a ^ 2)⁻¹ • (independentQuenchedLaw ω start)[fun w =>
          fixedTimeHermitianOccupation i j F ω start (correctedGridTime s δ (k + 1)) w -
          fixedTimeHermitianOccupation i j F ω start (correctedGridTime s δ k) w |
          jointCorrectedNaturalFiltration F ω start (correctedGridTime s δ k)] z :=
  normalizedContinuousWindowGridCovariation_eq_sum_condExp_occupation
    a i j F ω start
      (stronglyAdapted_fixedTimeHermitianOccupation_of_reconstruction R hnull i j) s δ n

/-- Exact initial mixed raw-innovation moment. The spatial cross term and the
shared rate-two holding variance are both retained. -/
theorem integral_initialRawContinuousDynkinInnovation_mul_conj
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    (∫ z, rawContinuousDynkinInnovation z.1 i F ω start z.2 0 *
      conj (rawContinuousDynkinInnovation z.1 j F ω start z.2 0)
      ∂dynkinQuenchedClockSkeletonLaw ω start) =
    (∫ c, initialCorrectedChoiceIncrement i F ω start c *
      conj (initialCorrectedChoiceIncrement j F ω start c)
      ∂(choicePMF ω start).toMeasure) +
    ((1 / 4 : ℝ) : ℂ) *
      (drift i (translate start ω) +
        complexEnvironmentGenerator F.toFun (translate start ω)) *
      conj (drift j (translate start ω) +
        complexEnvironmentGenerator F.toFun (translate start ω)) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let μ : Measure ℝ := expMeasure (2 : ℝ)
  let ν : Measure Choice := (choicePMF ω start).toMeasure
  let Q := μ.prod ν
  let X := fun z : (ℕ → ℝ) × (ℕ → Choice) => (z.1 0, z.2 0)
  let Ji := initialCorrectedChoiceIncrement i F ω start
  let Jj := initialCorrectedChoiceIncrement j F ω start
  let di : ℂ := drift i (translate start ω) +
    complexEnvironmentGenerator F.toFun (translate start ω)
  let dj : ℂ := drift j (translate start ω) +
    complexEnvironmentGenerator F.toFun (translate start ω)
  let H : ℝ × Choice → ℂ := fun y =>
    (Ji y.2 + rateTwoCenteredValue y.1 * di) *
      conj (Jj y.2 + rateTwoCenteredValue y.1 * dj)
  have hHm : StronglyMeasurable H := by
    apply StronglyMeasurable.mul
    · apply StronglyMeasurable.add
      · exact ((measurable_of_countable Ji).comp measurable_snd).stronglyMeasurable
      · exact (Complex.measurable_ofReal.comp
          (measurable_const.sub measurable_fst)).stronglyMeasurable.mul stronglyMeasurable_const
    · apply Complex.continuous_conj.comp_stronglyMeasurable
      apply StronglyMeasurable.add
      · exact ((measurable_of_countable Jj).comp measurable_snd).stronglyMeasurable
      · exact (Complex.measurable_ofReal.comp
          (measurable_const.sub measurable_fst)).stronglyMeasurable.mul stronglyMeasurable_const
  have htransport := (hasLaw_initialHoldingChoice ω start).integral_comp
    (f := H) hHm.aestronglyMeasurable
  have hraw : (∫ z, rawContinuousDynkinInnovation z.1 i F ω start z.2 0 *
      conj (rawContinuousDynkinInnovation z.1 j F ω start z.2 0) ∂P) =
      ∫ y, H y ∂Q := by
    calc
      _ = ∫ z, (H ∘ X) z ∂P := by
        apply integral_congr_ae
        filter_upwards with z
        simp only [Function.comp_apply, H, X, Ji, Jj, di, dj]
        have hrawi : rawContinuousDynkinInnovation z.1 i F ω start z.2 0 =
            initialCorrectedChoiceIncrement i F ω start (z.2 0) +
              rateTwoCenteredValue (z.1 0) * di := by
          simp [rawContinuousDynkinInnovation, correctedSkeletonInnovation_zero_eq_initial,
            rateTwoCenteredHolding, rateTwoCenteredValue, continuousCorrectedDrift,
            environmentSeen, di]
        have hrawj : rawContinuousDynkinInnovation z.1 j F ω start z.2 0 =
            initialCorrectedChoiceIncrement j F ω start (z.2 0) +
              rateTwoCenteredValue (z.1 0) * dj := by
          simp [rawContinuousDynkinInnovation, correctedSkeletonInnovation_zero_eq_initial,
            rateTwoCenteredHolding, rateTwoCenteredValue, continuousCorrectedDrift,
            environmentSeen, dj]
        rw [hrawi, hrawj]
      _ = _ := by simpa only [P, Q, μ, ν, X] using htransport
  change (∫ z, rawContinuousDynkinInnovation z.1 i F ω start z.2 0 *
    conj (rawContinuousDynkinInnovation z.1 j F ω start z.2 0) ∂P) = _
  rw [hraw]
  change (∫ y, H y ∂μ.prod ν) = _
  have hJJ : Integrable (fun y : ℝ × Choice => Ji y.2 * conj (Jj y.2)) (μ.prod ν) :=
    (Integrable.of_finite : Integrable (fun c => Ji c * conj (Jj c)) ν).comp_snd μ
  have hH : Integrable (fun y : ℝ × Choice =>
      Complex.normSq (rateTwoCenteredValue y.1) * (di * conj dj)) (μ.prod ν) :=
    ((integrable_normSq_rateTwoCenteredValue.comp_fst ν).ofReal).mul_const
      (di * conj dj)
  have hC1 : Integrable (fun y : ℝ × Choice =>
      rateTwoCenteredValue y.1 * (Ji y.2 * conj dj)) (μ.prod ν) :=
    integrable_rateTwoCenteredValue.mul_prod
      (Integrable.of_finite : Integrable (fun c => Ji c * conj dj) ν)
  have hC2 : Integrable (fun y : ℝ × Choice =>
      rateTwoCenteredValue y.1 * (di * conj (Jj y.2))) (μ.prod ν) := by
    exact integrable_rateTwoCenteredValue.mul_prod
      (Integrable.of_finite : Integrable (fun c => di * conj (Jj c)) ν)
  have hpoint (y : ℝ × Choice) :
      (Ji y.2 + rateTwoCenteredValue y.1 * di) *
          conj (Jj y.2 + rateTwoCenteredValue y.1 * dj) =
        Ji y.2 * conj (Jj y.2) +
          Complex.normSq (rateTwoCenteredValue y.1) * (di * conj dj) +
          rateTwoCenteredValue y.1 * (Ji y.2 * conj dj) +
          rateTwoCenteredValue y.1 * (di * conj (Jj y.2)) := by
    simp only [map_add, map_mul, rateTwoCenteredValue, Complex.conj_ofReal,
      Complex.normSq_ofReal]
    push_cast
    ring
  change (∫ y : ℝ × Choice, (Ji y.2 + rateTwoCenteredValue y.1 * di) *
    conj (Jj y.2 + rateTwoCenteredValue y.1 * dj) ∂μ.prod ν) = _
  simp_rw [hpoint]
  erw [integral_add ((hJJ.add hH).add hC1) hC2]
  erw [integral_add (hJJ.add hH) hC1]
  erw [integral_add hJJ hH]
  have hC1zero : (∫ y : ℝ × Choice,
      rateTwoCenteredValue y.1 * (Ji y.2 * conj dj) ∂μ.prod ν) = 0 := by
    calc
      _ = (∫ r, rateTwoCenteredValue r ∂μ) * ∫ c, (Ji c * conj dj) ∂ν :=
        integral_prod_mul rateTwoCenteredValue (fun c => Ji c * conj dj)
      _ = 0 := by rw [integral_rateTwoCenteredValue, zero_mul]
  have hC2zero : (∫ y : ℝ × Choice,
      rateTwoCenteredValue y.1 * (di * conj (Jj y.2)) ∂μ.prod ν) = 0 := by
    calc
      _ = (∫ r, rateTwoCenteredValue r ∂μ) * ∫ c, (di * conj (Jj c)) ∂ν :=
        integral_prod_mul rateTwoCenteredValue (fun c => di * conj (Jj c))
      _ = 0 := by rw [integral_rateTwoCenteredValue, zero_mul]
  rw [hC1zero, hC2zero]
  have hnorm : (∫ r, (Complex.normSq (rateTwoCenteredValue r) : ℂ) ∂μ) =
      ((1 / 4 : ℝ) : ℂ) := by
    calc
      _ = ((∫ r, Complex.normSq (rateTwoCenteredValue r) ∂μ : ℝ) : ℂ) :=
        integral_complex_ofReal
      _ = _ := by rw [integral_normSq_rateTwoCenteredValue]
  have hHint : (∫ y : ℝ × Choice,
      Complex.normSq (rateTwoCenteredValue y.1) * (di * conj dj) ∂μ.prod ν) =
      ((1 / 4 : ℝ) : ℂ) * (di * conj dj) := by
    calc
      _ = (∫ r, (Complex.normSq (rateTwoCenteredValue r) : ℂ) ∂μ) *
          ∫ _c : Choice, (di * conj dj) ∂ν :=
        integral_prod_mul (fun r => (Complex.normSq (rateTwoCenteredValue r) : ℂ))
          (fun _ => di * conj dj)
      _ = _ := by
        rw [hnorm]
        simp only [integral_const, probReal_univ, one_smul]
  rw [hHint]
  have hJJint : (∫ y : ℝ × Choice, Ji y.2 * conj (Jj y.2) ∂μ.prod ν) =
      ∫ c, Ji c * conj (Jj c) ∂ν := by
    calc
      _ = μ.real Set.univ • ∫ c, Ji c * conj (Jj c) ∂ν :=
        integral_fun_snd (fun c => Ji c * conj (Jj c))
      _ = _ := by rw [probReal_univ, one_smul]
  rw [hJJint]
  dsimp [Ji, Jj, di, dj, ν]
  ring

/-- Evaluated initial mixed occupation with both spatial and holding terms. -/
theorem initialStratumHermitianOccupation_eq
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    initialStratumHermitianOccupation i j F ω start s =
      (s : ℝ) • (2 * ((∫ c, initialCorrectedChoiceIncrement i F ω start c *
        conj (initialCorrectedChoiceIncrement j F ω start c)
        ∂(choicePMF ω start).toMeasure) +
      ((1 / 4 : ℝ) : ℂ) *
        (drift i (translate start ω) +
          complexEnvironmentGenerator F.toFun (translate start ω)) *
        conj (drift j (translate start ω) +
          complexEnvironmentGenerator F.toFun (translate start ω)))) := by
  unfold initialStratumHermitianOccupation
  rw [integral_initialRawContinuousDynkinInnovation_mul_conj]

/-- A finite pathwise Lipschitz constant through time `b`: only the arrival
indices up to `count b` contribute on `[0,b]`. There is no probability event
or uniform-in-fibre energy cap in this definition. -/
noncomputable def hermitianOccupationPathBound
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (b : ℝ≥0) (z : QuenchedSpace) : ℝ≥0 :=
  Real.toNNReal (∑ k ∈ Finset.range ((realizedJumpClock z.1).count (b : ℝ) + 1),
    ‖hermitianOccupationDensity i j F ω start k z‖)

/-- Ordered local path estimate on the real interval `[0,b]`. -/
lemma norm_fixedTimeHermitianOccupationReal_sub_le_of_mem_Icc
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (b : ℝ≥0) (z : QuenchedSpace) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (b : ℝ)) (ht : t ∈ Set.Icc (0 : ℝ) (b : ℝ))
    (hst : s ≤ t) :
    ‖fixedTimeHermitianOccupationReal i j F ω start t z -
      fixedTimeHermitianOccupationReal i j F ω start s z‖ ≤
      (hermitianOccupationPathBound i j F ω start b z : ℝ) * (t - s) := by
  let c := realizedJumpClock z.1
  let C : ℝ := ∑ k ∈ Finset.range (c.count (b : ℝ) + 1),
    ‖hermitianOccupationDensity i j F ω start k z‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hnorm : ‖∫ u in s..t, hermitianOccupationDensity i j F ω start
      (c.count u) z‖ ≤ C * |t - s| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le hst] at hu
    have huc : c.count u ≤ c.count (b : ℝ) :=
      c.monotone_count (hu.2.trans ht.2)
    exact Finset.single_le_sum
      (f := fun l => ‖hermitianOccupationDensity i j F ω start l z‖)
      (fun l _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le huc))
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hnorm
  change ‖fixedTimeHermitianOccupation i j F ω start (Real.toNNReal t) z -
    fixedTimeHermitianOccupation i j F ω start (Real.toNNReal s) z‖ ≤ _
  rw [Real.toNNReal_of_nonneg ht.1, Real.toNNReal_of_nonneg hs.1,
    fixedTimeHermitianOccupation_sub]
  change _ ≤ (Real.toNNReal C : ℝ) * (t - s)
  rw [Real.coe_toNNReal _ hC]
  exact hnorm

/-- The real-line extension is locally Lipschitz on every nonnegative compact
interval, separately on every clock/choice fibre. -/
theorem lipschitzOnWith_fixedTimeHermitianOccupationReal
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (b : ℝ≥0) (z : QuenchedSpace) :
    LipschitzOnWith (hermitianOccupationPathBound i j F ω start b z)
      (fun t : ℝ => fixedTimeHermitianOccupationReal i j F ω start t z)
      (Set.Icc (0 : ℝ) (b : ℝ)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · have h := norm_fixedTimeHermitianOccupationReal_sub_le_of_mem_Icc
      i j F ω start b z hx hy hxy
    rw [dist_comm (fixedTimeHermitianOccupationReal i j F ω start x z),
      dist_eq_norm, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy)]
    simpa only [neg_sub] using h
  · have h := norm_fixedTimeHermitianOccupationReal_sub_le_of_mem_Icc
      i j F ω start b z hy hx hyx
    rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h

/-- Every mixed-occupation path has locally bounded variation. Unlike the
older common-AE energy-cap result, this statement holds on every fibre and
therefore matches the pathwise covariation interface. -/
theorem locallyBoundedVariationOn_fixedTimeHermitianOccupation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) :
    LocallyBoundedVariationOn
      (fun t : ℝ≥0 => fixedTimeHermitianOccupation i j F ω start t z) Set.univ := by
  have hcoe : LocallyBoundedVariationOn (fun t : ℝ≥0 => (t : ℝ)) Set.univ :=
    ((show Monotone (fun t : ℝ≥0 => (t : ℝ)) from
      fun _ _ h => by exact_mod_cast h).monotoneOn Set.univ).locallyBoundedVariationOn
  intro a b ha hb
  have hlip0 := lipschitzOnWith_fixedTimeHermitianOccupationReal
    i j F ω start b z
  have hlip : LipschitzOnWith (hermitianOccupationPathBound i j F ω start b z)
      (fun t : ℝ => fixedTimeHermitianOccupationReal i j F ω start t z)
      (Set.Icc (a : ℝ) (b : ℝ)) :=
    hlip0.mono (Set.Icc_subset_Icc a.coe_nonneg le_rfl)
  have hmaps : MapsTo (fun t : ℝ≥0 => (t : ℝ))
      (Set.univ ∩ Set.Icc a b) (Set.Icc (a : ℝ) (b : ℝ)) := by
    intro t ht
    exact ⟨ht.2.1, ht.2.2⟩
  have hcomp := hlip.comp_boundedVariationOn hmaps (hcoe a b ha hb)
  simpa only [Function.comp_def, fixedTimeHermitianOccupationReal,
    Real.toNNReal_coe] using hcomp

/-- Common all-axis regular compensator package under exactly the retained
one-axis reconstruction and null-visibility inputs. -/
theorem hermitianOccupation_regularCompensator_package
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction r F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration r F ω start s] A) :
    ∀ i j : Axis,
      IsStronglyPredictable (jointCorrectedNaturalFiltration F ω start)
        (fixedTimeHermitianOccupation i j F ω start) ∧
      (∀ t, Integrable (fixedTimeHermitianOccupation i j F ω start t)
        (independentQuenchedLaw ω start)) ∧
      (∀ z, Continuous (fun t => fixedTimeHermitianOccupation i j F ω start t z)) ∧
      (∀ z, LocallyBoundedVariationOn
        (fun t => fixedTimeHermitianOccupation i j F ω start t z) Set.univ) ∧
      (∀ z, fixedTimeHermitianOccupation i j F ω start 0 z = 0) ∧
      (∀ t, jointNaturalHermitianOccupationProjection i j F ω start t =ᵐ[
        independentQuenchedLaw ω start] fixedTimeHermitianOccupation i j F ω start t) ∧
      Martingale (fun (t : ℝ≥0) z => realizedCorrectedVectorProcess F ω start t z i *
        conj (realizedCorrectedVectorProcess F ω start t z j) -
        fixedTimeHermitianOccupation i j F ω start t z)
        (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start) := by
  intro i j
  exact ⟨isStronglyPredictable_fixedTimeHermitianOccupation_of_reconstruction
      R hnull i j,
    integrable_fixedTimeHermitianOccupation i j F ω start,
    continuous_fixedTimeHermitianOccupation i j F ω start,
    locallyBoundedVariationOn_fixedTimeHermitianOccupation i j F ω start,
    fixedTimeHermitianOccupation_zero i j F ω start,
    jointNaturalHermitianOccupationProjection_eq_fixedTime_of_reconstruction R hnull i j,
    martingale_hermitianProduct_sub_fixedTimeOccupation_of_reconstruction R hnull i j⟩

end

end SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationAdaptation
