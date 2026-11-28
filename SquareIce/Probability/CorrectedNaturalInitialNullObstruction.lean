/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalTiledRealCovariation

/-!
# Initial null visibility of the corrected-natural filtration

The native quenched law has a nonempty proper null fibre: clocks for which not
all gaps form a good arrival sequence.  At time zero, however, either corrected
natural past is bottom.  Consequently the all-time null-visibility premise in
the literal occupation and real-covariation interfaces is false for every
bounded observable, environment and starting point.  This is an obstruction to
that exact premise, not to an almost-everywhere occupation version or to the
path continuity and local-variation results.
-/

open Filter MeasurableSpace MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SquareIce.FullPlaneWalk.CorrectedNaturalInitialNullObstruction

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

set_option autoImplicit false

/-- The null bad-clock fibre is not measurable in the bottom initial
corrected-natural past.  The two explicit clocks separate it from both the
empty set and the whole quenched space. -/
theorem badClockFibre_not_measurable_initial_correctedNatural
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ¬ MeasurableSet[correctedNaturalFiltration i F ω start 0]
      {z : QuenchedSpace | ¬ GoodRateTwoGaps z.1} := by
  intro h
  rw [correctedNaturalFiltration_zero, MeasurableSpace.measurableSet_bot_iff] at h
  let zbad : QuenchedSpace :=
    ((fun _ : ℕ => (0 : ℝ)), (fun _ : ℕ => ((0 : Axis), false)))
  let zgood : QuenchedSpace :=
    ((fun _ : ℕ => (1 : ℝ)), (fun _ : ℕ => ((0 : Axis), false)))
  have hbad : zbad ∈ {z : QuenchedSpace | ¬ GoodRateTwoGaps z.1} := by
    change ¬ GoodRateTwoGaps (fun _ : ℕ => (0 : ℝ))
    intro hg
    exact (lt_irrefl (0 : ℝ)) (hg.positive 0)
  have hgood : zgood ∉ {z : QuenchedSpace | ¬ GoodRateTwoGaps z.1} := by
    change ¬ ¬ GoodRateTwoGaps (fun _ : ℕ => (1 : ℝ))
    exact not_not_intro goodRateTwoGaps_one
  rcases h with hempty | huniv
  · rw [hempty] at hbad
    exact hbad
  · rw [huniv] at hgood
    exact hgood (Set.mem_univ zgood)

/-- The same bad-clock fibre is null under the actual independent quenched
law.  Hence it is a counterexample to null visibility, not merely to ambient
Borel measurability. -/
theorem badClockFibre_null
    (ω : Environment) (start : Lattice) :
    independentQuenchedLaw ω start {z : QuenchedSpace | ¬ GoodRateTwoGaps z.1} = 0 := by
  exact mem_ae_iff.mp
    (Measure.quasiMeasurePreserving_fst.ae ClockBridge.ae_goodRateTwoGaps :
      ∀ᵐ z ∂independentQuenchedLaw ω start, GoodRateTwoGaps z.1)

/-- The all-time coordinate corrected-natural null-visibility premise used by
the literal real-covariation interface is impossible on the native quenched
law, already at time zero. -/
theorem no_allTime_correctedNatural_nullVisibility
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ¬ (∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration i F ω start s] A) := by
  intro hnull
  exact badClockFibre_not_measurable_initial_correctedNatural i F ω start
    (hnull 0 _ (badClockFibre_null ω start))

/-- The all-time joint-natural analogue is equally impossible. -/
theorem badClockFibre_not_measurable_initial_jointCorrectedNatural
    (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ¬ MeasurableSet[jointCorrectedNaturalFiltration F ω start 0]
      {z : QuenchedSpace | ¬ GoodRateTwoGaps z.1} := by
  intro h
  rw [jointCorrectedNaturalFiltration_zero, MeasurableSpace.measurableSet_bot_iff] at h
  let zbad : QuenchedSpace :=
    ((fun _ : ℕ => (0 : ℝ)), (fun _ : ℕ => ((0 : Axis), false)))
  let zgood : QuenchedSpace :=
    ((fun _ : ℕ => (1 : ℝ)), (fun _ : ℕ => ((0 : Axis), false)))
  have hbad : zbad ∈ {z : QuenchedSpace | ¬ GoodRateTwoGaps z.1} := by
    change ¬ GoodRateTwoGaps (fun _ : ℕ => (0 : ℝ))
    intro hg
    exact (lt_irrefl (0 : ℝ)) (hg.positive 0)
  have hgood : zgood ∉ {z : QuenchedSpace | ¬ GoodRateTwoGaps z.1} := by
    change ¬ ¬ GoodRateTwoGaps (fun _ : ℕ => (1 : ℝ))
    exact not_not_intro goodRateTwoGaps_one
  rcases h with hempty | huniv
  · rw [hempty] at hbad
    exact hbad
  · rw [huniv] at hgood
    exact hgood (Set.mem_univ zgood)

/-- In particular, the joint-natural null-completion premise cannot be used
as an unconditional source of a projected-residue right version. -/
theorem no_allTime_jointCorrectedNatural_nullVisibility
    (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ¬ (∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[jointCorrectedNaturalFiltration F ω start s] A) := by
  intro hnull
  exact badClockFibre_not_measurable_initial_jointCorrectedNatural F ω start
    (hnull 0 _ (badClockFibre_null ω start))

end SquareIce.FullPlaneWalk.CorrectedNaturalInitialNullObstruction
