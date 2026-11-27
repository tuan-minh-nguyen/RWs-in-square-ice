/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.CorrectedNaturalProjectedHermitianCompensator
import SquareIce.Probability.CorrectedNaturalHermitianOccupationRegularity
import Mathlib.MeasureTheory.Function.UniformIntegrable

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Fixed-time moments of the projected Hermitian occupation

The common energy estimate for the literal mixed occupation contracts under
conditional expectation. Thus every fixed-time joint-natural projected
occupation has an explicit essential-supremum bound, and hence belongs to
every `L^p`. More generally, on each bounded deterministic time horizon the
whole family of fixed-time projections is uniformly integrable at every
finite exponent `p ≥ 1`.

These are deterministic-time moment statements. The conditioning filtration
changes with time, so no path continuity, path local bounded variation,
predictability, common modification, stopping-time UI, or mesh limit is
inferred. In particular no prefix reconstruction or null visibility is used.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalProjectedOccupationMoments

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationRegularity

/-- The literal mixed occupation has the two-axis linear energy cap at every
fixed deterministic time, on one common event that also works for every time. -/
theorem ae_norm_fixedTimeHermitianOccupation_le_two_energy_add_mul
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ t : ℝ≥0,
      ‖fixedTimeHermitianOccupation i j F ω start t z‖ ≤
        2 * (completedJumpEnergyCap i F ω start +
          completedJumpEnergyCap j F ω start) * (t : ℝ) := by
  filter_upwards [ae_norm_fixedTimeHermitianOccupation_sub_le i j F ω start]
    with z hz
  intro t
  simpa only [fixedTimeHermitianOccupation_zero, sub_zero, NNReal.coe_zero] using
    hz (s := 0) (t := t) bot_le

/-- Conditional expectation contracts the actual mixed-occupation energy cap.
The bound is for the selected fixed-time projection, not for a path supremum. -/
theorem ae_norm_jointNaturalHermitianOccupationProjection_le_two_energy_add_mul
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    ∀ᵐ z ∂independentQuenchedLaw ω start,
      ‖jointNaturalHermitianOccupationProjection i j F ω start t z‖ ≤
        2 * (completedJumpEnergyCap i F ω start +
          completedJumpEnergyCap j F ω start) * (t : ℝ) := by
  unfold jointNaturalHermitianOccupationProjection
  exact ae_bdd_norm_condExp_of_ae_bdd_norm
    ((ae_norm_fixedTimeHermitianOccupation_le_two_energy_add_mul i j F ω start).mono
      (fun z hz => hz t))

/-- Every fixed-time projected mixed occupation belongs to every `L^p`,
including `L∞`. No additional integrability hypothesis is retained. -/
theorem memLp_jointNaturalHermitianOccupationProjection
    (p : ℝ≥0∞) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (t : ℝ≥0) :
    MemLp (jointNaturalHermitianOccupationProjection i j F ω start t) p
      (independentQuenchedLaw ω start) := by
  exact MemLp.of_bound
    ((stronglyAdapted_jointNaturalHermitianOccupationProjection
      i j F ω start t).mono
        ((jointCorrectedNaturalFiltration F ω start).le t)).aestronglyMeasurable _
    (ae_norm_jointNaturalHermitianOccupationProjection_le_two_energy_add_mul
      i j F ω start t)

/-- The first absolute moment has the same explicit linear energy cap. -/
theorem integral_norm_jointNaturalHermitianOccupationProjection_le
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    (∫ z, ‖jointNaturalHermitianOccupationProjection i j F ω start t z‖
      ∂independentQuenchedLaw ω start) ≤
      2 * (completedJumpEnergyCap i F ω start +
        completedJumpEnergyCap j F ω start) * (t : ℝ) := by
  let P := independentQuenchedLaw ω start
  calc
    _ ≤ ∫ _z, 2 * (completedJumpEnergyCap i F ω start +
        completedJumpEnergyCap j F ω start) * (t : ℝ) ∂P :=
      integral_mono_ae (integrable_jointNaturalHermitianOccupationProjection
        i j F ω start t).norm (integrable_const _)
        (ae_norm_jointNaturalHermitianOccupationProjection_le_two_energy_add_mul
          i j F ω start t)
    _ = _ := by simp

/-- A family with one AE constant norm bound is uniformly integrable at every
finite exponent at least one. The bounds may use a different null set for
each index; no common path event is required. -/
private lemma uniformIntegrable_of_ae_norm_bounded
    {ι Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (f : ι → Ω → E) (K : ℝ)
    (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hfg : ∀ j, ∀ᵐ x ∂μ, ‖f j x‖ ≤ K) : UniformIntegrable f p μ := by
  have hg : MemLp (fun _ : Ω => K) p μ := memLp_const K
  have hu : UniformIntegrable (fun _ : ι => fun _ : Ω => K) p μ :=
    uniformIntegrable_const hp hp' hg
  have hnorm : ∀ j, ∀ᵐ x ∂μ, ‖f j x‖ ≤ ‖(fun _ : Ω => K) x‖ := by
    intro j
    filter_upwards [hfg j] with x hx
    have hK : 0 ≤ K := (norm_nonneg (f j x)).trans hx
    simpa only [Real.norm_of_nonneg hK] using hx
  refine ⟨hf, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hu.unifIntegrable hε
    refine ⟨δ, hδ, fun j s hs hμs => ?_⟩
    calc
      eLpNorm (s.indicator (f j)) p μ ≤
          eLpNorm (s.indicator (fun _ : Ω => K)) p μ := by
        apply eLpNorm_mono_ae
        filter_upwards [hnorm j] with x hx
        by_cases hxs : x ∈ s
        · simpa only [Set.indicator_of_mem hxs] using hx
        · simp [Set.indicator_of_notMem hxs]
      _ ≤ ENNReal.ofReal ε := hbound j s hs hμs
  · obtain ⟨C, hC⟩ := hu.2.2
    exact ⟨C, fun j => (eLpNorm_mono_ae (hnorm j)).trans (hC j)⟩

/-- On every bounded deterministic horizon, the complete mixed projected-
occupation family is uniformly integrable at each finite `p ≥ 1`. The index
is uncountable; the proof uses only one essential bound per fixed time and
asserts neither a common continuous version nor stopped-process UI. -/
theorem uniformIntegrable_jointNaturalHermitianOccupationProjection_bounded
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) :
    UniformIntegrable
      (fun t : {t : ℝ≥0 // t ≤ T} =>
        jointNaturalHermitianOccupationProjection i j F ω start t.1) p
      (independentQuenchedLaw ω start) := by
  apply uniformIntegrable_of_ae_norm_bounded hp hp' _
    (2 * (completedJumpEnergyCap i F ω start +
      completedJumpEnergyCap j F ω start) * (T : ℝ))
  · intro t
    exact ((stronglyAdapted_jointNaturalHermitianOccupationProjection
      i j F ω start t.1).mono
        ((jointCorrectedNaturalFiltration F ω start).le t.1)).aestronglyMeasurable
  · intro t
    filter_upwards [
      ae_norm_jointNaturalHermitianOccupationProjection_le_two_energy_add_mul
        i j F ω start t.1] with z hz
    exact hz.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast t.2)
      (mul_nonneg (by norm_num) (add_nonneg
        (completedJumpEnergyCap_nonneg i F ω start)
        (completedJumpEnergyCap_nonneg j F ω start))))

end

end SquareIce.FullPlaneWalk.CorrectedNaturalProjectedOccupationMoments
