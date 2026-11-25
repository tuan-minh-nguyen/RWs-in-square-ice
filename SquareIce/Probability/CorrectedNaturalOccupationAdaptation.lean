import SquareIce.Probability.PhysicalNaturalPrefixOccupation
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Reconstruction interface for corrected-natural physical occupation

The strict clock/choice prefix represented by `realTimePast` is larger than the
corrected-path past.  This file isolates the reverse reconstruction needed for
natural adaptation.  On each good count stratum, the reconstruction returns
exactly the strict prefix used by `PhysicalNaturalPrefixOccupation`, as a
measurable function of the actual corrected past path.

From that input we construct one corrected-natural measurable occupation
version.  It agrees with the literal fixed-time physical occupation on every
good stratum, hence almost surely.  The literal occupation itself is proved
strongly adapted only when the same natural sigma-algebra contains every
ambient null set.  This second premise is separate from prefix reconstruction
and handles the explicit regular-clock fallback without changing its value.

No reverse reconstruction or null completion is asserted for the square-ice
model here.  Consequently this is not an unconditional adaptation theorem, a
predictability theorem, or a covariation/compensator result.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.DeterministicTimePredictableOccupation
open SquareIce.FullPlaneWalk.PhysicalNaturalPrefixOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov

/-- Exact reverse reconstruction of strict clock/choice prefixes from the
literal corrected path through a fixed time `s`.

The first field makes every good count stratum visible in the corrected
natural past.  The remaining fields reconstruct the actual `RealTimePastData`
on each positive-count stratum.  No condition on occupation or predictability
is hidden in this structure. -/
structure CorrectedNaturalPrefixReconstruction
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) where
  stratum_measurable (k : ℕ) :
    MeasurableSet[correctedNaturalFiltration i F ω start s]
      (goodRealTimeStratum s k)
  reconstruct (a : ℕ) : (Set.Iic s → ℂ) → RealTimePastData a
  measurable_reconstruct (a : ℕ) : Measurable (reconstruct a)
  reconstruct_eq_realTimePast {a : ℕ} {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s (a + 1)) :
    reconstruct a (correctedPastPath i F ω start s z) = realTimePast a z

/-- Doob--Dynkin factor of the actual strict-prefix occupation through the
strict clock/choice prefix before jump `a+1`. -/
noncomputable def strictPrefixOccupationFactor
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (a : ℕ) : RealTimePastData a → ℝ :=
  Classical.choose
    (stronglyMeasurable_strictPrefixPhysicalOccupation
      i F ω start s (a + 1)).exists_eq_measurable_comp

lemma stronglyMeasurable_strictPrefixOccupationFactor
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (a : ℕ) :
    StronglyMeasurable (strictPrefixOccupationFactor i F ω start s a) :=
  (Classical.choose_spec
    (stronglyMeasurable_strictPrefixPhysicalOccupation
      i F ω start s (a + 1)).exists_eq_measurable_comp).1

lemma strictPrefixPhysicalOccupation_eq_factor
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (a : ℕ) :
    strictPrefixPhysicalOccupation i F ω start s (a + 1) =
      strictPrefixOccupationFactor i F ω start s a ∘ realTimePast a :=
  (Classical.choose_spec
    (stronglyMeasurable_strictPrefixPhysicalOccupation
      i F ω start s (a + 1)).exists_eq_measurable_comp).2

/-- The constant occupation on the zero-arrival stratum. -/
noncomputable def initialStratumPhysicalOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : ℝ :=
  (s : ℝ) * (2 * initialPhysicalJumpSecondMoment i F ω start)

lemma strictPrefixPhysicalOccupation_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : QuenchedSpace) :
    strictPrefixPhysicalOccupation i F ω start s 0 z =
      initialStratumPhysicalOccupation i F ω start s := by
  simp [strictPrefixPhysicalOccupation, realTimePrefixAge,
    completedJumpCumulativeBracket, physicalJumpBracketDensity,
    initialStratumPhysicalOccupation]

/-- On each good stratum, this piece is the strict-prefix occupation composed
with the hypothesized reconstruction of its prefix. -/
noncomputable def reconstructedOccupationPiece
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    {s : ℝ≥0} (R : CorrectedNaturalPrefixReconstruction i F ω start s) (k : ℕ) :
    QuenchedSpace → ℝ :=
  match k with
  | 0 => fun _ => initialStratumPhysicalOccupation i F ω start s
  | a + 1 => fun z => strictPrefixOccupationFactor i F ω start s a
      (R.reconstruct a (correctedPastPath i F ω start s z))

lemma stronglyMeasurable_reconstructedOccupationPiece
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    {s : ℝ≥0} (R : CorrectedNaturalPrefixReconstruction i F ω start s) (k : ℕ) :
    StronglyMeasurable[correctedNaturalFiltration i F ω start s]
      (reconstructedOccupationPiece R k) := by
  cases k with
  | zero => exact stronglyMeasurable_const
  | succ a =>
      exact (stronglyMeasurable_strictPrefixOccupationFactor
        i F ω start s a).comp_measurable
          ((R.measurable_reconstruct a).comp
            (measurable_correctedPastPath_own i F ω start s))

lemma reconstructedOccupationPiece_eq_strictPrefix_of_mem_goodStratum
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    {s : ℝ≥0} (R : CorrectedNaturalPrefixReconstruction i F ω start s)
    {k : ℕ} {z : QuenchedSpace} (hz : z ∈ goodRealTimeStratum s k) :
    reconstructedOccupationPiece R k z = strictPrefixPhysicalOccupation i F ω start s k z := by
  cases k with
  | zero => exact (strictPrefixPhysicalOccupation_zero i F ω start s z).symm
  | succ a =>
      change strictPrefixOccupationFactor i F ω start s a
        (R.reconstruct a (correctedPastPath i F ω start s z)) = _
      rw [R.reconstruct_eq_realTimePast hz]
      exact congrFun (strictPrefixPhysicalOccupation_eq_factor
        i F ω start s a) z |>.symm

/-- There is a corrected-natural measurable function agreeing with every
reconstructed stratum piece.  Empty and overlapping strata need no artificial
pointwise values: the good strata are pairwise disjoint. -/
lemma exists_correctedNaturalOccupationVersion
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    {s : ℝ≥0} (R : CorrectedNaturalPrefixReconstruction i F ω start s) :
    ∃ f : QuenchedSpace → ℝ,
      Measurable[correctedNaturalFiltration i F ω start s] f ∧
      ∀ k, EqOn f (reconstructedOccupationPiece R k) (goodRealTimeStratum s k) := by
  apply exists_measurable_piecewise (goodRealTimeStratum s) R.stratum_measurable
    (reconstructedOccupationPiece R)
    (fun k => (stronglyMeasurable_reconstructedOccupationPiece R k).measurable)
  intro a b hab z hz
  exact (Set.disjoint_left.mp (pairwise_disjoint_goodRealTimeStratum s hab)
    hz.1 hz.2).elim

/-- A globally defined corrected-natural measurable occupation version.  Its
values on the null complement of the good strata are immaterial and are not
used to alter the literal occupation. -/
noncomputable def correctedNaturalOccupationVersion
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    {s : ℝ≥0} (R : CorrectedNaturalPrefixReconstruction i F ω start s) :
    QuenchedSpace → ℝ :=
  Classical.choose (exists_correctedNaturalOccupationVersion R)

lemma measurable_correctedNaturalOccupationVersion
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    {s : ℝ≥0} (R : CorrectedNaturalPrefixReconstruction i F ω start s) :
    Measurable[correctedNaturalFiltration i F ω start s]
      (correctedNaturalOccupationVersion R) :=
  (Classical.choose_spec (exists_correctedNaturalOccupationVersion R)).1

lemma stronglyMeasurable_correctedNaturalOccupationVersion
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    {s : ℝ≥0} (R : CorrectedNaturalPrefixReconstruction i F ω start s) :
    StronglyMeasurable[correctedNaturalFiltration i F ω start s]
      (correctedNaturalOccupationVersion R) :=
  (measurable_correctedNaturalOccupationVersion R).stronglyMeasurable

lemma correctedNaturalOccupationVersion_eq_occupation_of_mem_goodStratum
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    {s : ℝ≥0} (R : CorrectedNaturalPrefixReconstruction i F ω start s)
    {k : ℕ} {z : QuenchedSpace} (hz : z ∈ goodRealTimeStratum s k) :
    correctedNaturalOccupationVersion R z =
      fixedTimePhysicalBracketOccupation i F ω start s z := by
  calc
    correctedNaturalOccupationVersion R z = reconstructedOccupationPiece R k z :=
      (Classical.choose_spec (exists_correctedNaturalOccupationVersion R)).2 k hz
    _ = strictPrefixPhysicalOccupation i F ω start s k z :=
      reconstructedOccupationPiece_eq_strictPrefix_of_mem_goodStratum R hz
    _ = fixedTimePhysicalBracketOccupation i F ω start s z :=
      (fixedTimePhysicalBracketOccupation_eq_strictPrefix_of_mem_goodStratum
        i F ω start hz).symm

/-- The reconstructed version has exactly the literal occupied integral on the
actual independent quenched law, up to a null set. -/
theorem correctedNaturalOccupationVersion_ae_eq_occupation
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    {s : ℝ≥0} (R : CorrectedNaturalPrefixReconstruction i F ω start s) :
    correctedNaturalOccupationVersion R =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start s := by
  filter_upwards [ae_mem_iUnion_goodRealTimeStratum ω start s] with z hz
  obtain ⟨k, hk⟩ := mem_iUnion.mp hz
  exact correctedNaturalOccupationVersion_eq_occupation_of_mem_goodStratum R hk

/-- Transport exact strong measurability across an almost-everywhere equality
when the target sigma-algebra contains every ambient null set.  The target
sigma-algebra need not be the ambient one, and no null set is discarded from
the function's values. -/
lemma stronglyMeasurable_of_ae_eq_of_null_sets
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {m : MeasurableSpace Ω} {f g : Ω → ℝ}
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

/-- **Conditional exact natural measurability of the literal occupation.**
The conclusion concerns the unmodified `fixedTimePhysicalBracketOccupation` on
the actual corrected natural sigma-algebra. -/
theorem stronglyMeasurable_fixedTimePhysicalBracketOccupation_of_reconstruction
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    {s : ℝ≥0} (R : CorrectedNaturalPrefixReconstruction i F ω start s)
    (hnull : ∀ A : Set QuenchedSpace, independentQuenchedLaw ω start A = 0 →
      MeasurableSet[correctedNaturalFiltration i F ω start s] A) :
    StronglyMeasurable[correctedNaturalFiltration i F ω start s]
      (fixedTimePhysicalBracketOccupation i F ω start s) :=
  stronglyMeasurable_of_ae_eq_of_null_sets hnull
    (stronglyMeasurable_correctedNaturalOccupationVersion R)
    (correctedNaturalOccupationVersion_ae_eq_occupation R).symm

/-- The reconstructed occupation versions form a strongly adapted process on
the actual corrected natural filtration, without any null-completion premise. -/
noncomputable def correctedNaturalOccupationVersionProcess
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s) :
    ℝ≥0 → QuenchedSpace → ℝ :=
  fun s => correctedNaturalOccupationVersion (R s)

theorem stronglyAdapted_correctedNaturalOccupationVersionProcess
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s) :
    StronglyAdapted (correctedNaturalFiltration i F ω start)
      (correctedNaturalOccupationVersionProcess R) :=
  fun s => stronglyMeasurable_correctedNaturalOccupationVersion (R s)

/-- **Conditional exact `StronglyAdapted` for the literal physical occupation.**
At every time, the prefix reconstruction and null-completion premises are
both stated on the same actual corrected natural filtration. -/
theorem stronglyAdapted_fixedTimePhysicalBracketOccupation_of_reconstruction
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
      MeasurableSet[correctedNaturalFiltration i F ω start s] A) :
    StronglyAdapted (correctedNaturalFiltration i F ω start)
      (fixedTimePhysicalBracketOccupation i F ω start) :=
  fun s => stronglyMeasurable_fixedTimePhysicalBracketOccupation_of_reconstruction
    (R s) (hnull s)

end

end SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
