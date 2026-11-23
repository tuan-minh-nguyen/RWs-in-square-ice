import SquareIce.TorusLimit.WiredRadiusArmMoment
import SquareIce.TorusLimit.ArmCompactActualBand

/-!
# Eventual-volume arm bounds at a fixed radius

For each fixed outer radius `L`, it is enough to control the first cut-arm
probability eventually along a weakly convergent sequence of wired tori.
The volume is allowed to grow after `L` has been fixed.  This is strictly the
correct quantifier shape in view of the fixed-volume non-decay calibration:
no bound uniform over arbitrarily large `L` on one fixed torus is required.

The geometric inclusion `radius > L ⊆ K ≥ 1` and the openness of the full
component-radius tail are reused from the existing development.  This file
does not assert the DKKLM arm estimate in finite volume or construct a Gibbs
measure.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter
open SquareIce Environment Environment.Torus

namespace SquareIce.ComponentBandBridge

open InfiniteVolume Set TopologicalSpace

noncomputable section

/-- Eventual-in-index tail bounds pass to a weak limit.  Unlike the existing
uniform version, the bound is required only after the real radius `L` has
been fixed. -/
theorem measure_componentRadiusTop_gt_le_of_tendsto_of_eventual_bound
    {ι : Type*} {l : Filter ι} [NeBot l]
    {μ : ProbabilityMeasure Environment} {μs : ι → ProbabilityMeasure Environment}
    (hlim : Tendsto μs l (𝓝 μ)) (seed : Lattice) (hseed : OddFace seed)
    (L : ℝ) (q : ℝ≥0∞)
    (hbound : ∀ᶠ i in l, (μs i : Measure Environment)
      {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤ q) :
    (μ : Measure Environment) {ω | ENNReal.ofReal L <
      componentRadiusTop (normalizedHeight ω) seed} ≤ q := by
  apply (measure_componentRadiusTop_gt_le_liminf hlim seed hseed L).trans
  exact Filter.liminf_le_of_frequently_le hbound.frequently

/-- A vanishing large-radius bound needed only eventually in the approximating
index proves almost-sure finiteness in the weak limit. -/
theorem ae_finiteComponent_of_tendsto_of_eventually_eventual_vanishing_tail_bound
    {ι : Type*} {l : Filter ι} [NeBot l]
    {μ : ProbabilityMeasure Environment} {μs : ι → ProbabilityMeasure Environment}
    (hlim : Tendsto μs l (𝓝 μ)) (seed : Lattice) (hseed : OddFace seed)
    (q : ℝ → ℝ≥0∞) (hq : Tendsto q atTop (𝓝 0))
    (hbound : ∀ᶠ L : ℝ in atTop, ∀ᶠ i in l, (μs i : Measure Environment)
      {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤ q L) :
    ∀ᵐ ω ∂(μ : Measure Environment), FiniteComponentAt seed ω := by
  rw [ae_iff]
  have htail : ∀ᶠ L : ℝ in atTop,
      (μ : Measure Environment) {ω | ¬ FiniteComponentAt seed ω} ≤ q L := by
    filter_upwards [hbound] with L hL
    calc
      (μ : Measure Environment) {ω | ¬ FiniteComponentAt seed ω} ≤
          (μ : Measure Environment) {ω | ENNReal.ofReal L <
            componentRadiusTop (normalizedHeight ω) seed} := by
        apply measure_mono
        intro ω hω
        change ¬ FiniteComponentAt seed ω at hω
        change ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed
        rw [componentRadiusTop_of_infinite hω]
        exact ENNReal.ofReal_lt_top
      _ ≤ q L := measure_componentRadiusTop_gt_le_of_tendsto_of_eventual_bound
        hlim seed hseed L (q L) hL
  have hzero : (μ : Measure Environment) {ω | ¬ FiniteComponentAt seed ω} ≤ 0 :=
    ge_of_tendsto hq htail
  exact le_antisymm hzero bot_le

end
end SquareIce.ComponentBandBridge

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge Set TopologicalSpace

noncomputable section

local instance eventualArmLimitPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The actual full-plane pushforward of a positively wired zero-winding
finite-torus law, packaged as a probability measure for weak convergence. -/
noncomputable def positiveBoundaryFiniteVolumeProbabilityMeasure
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] :
    ProbabilityMeasure Environment :=
  ⟨positiveBoundaryFiniteVolumeMeasure n B, inferInstance⟩

@[simp] lemma coe_positiveBoundaryFiniteVolumeProbabilityMeasure
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] :
    (positiveBoundaryFiniteVolumeProbabilityMeasure n B : Measure Environment) =
      positiveBoundaryFiniteVolumeMeasure n B := rfl

/-- **Eventual-volume arm control gives the literal full-plane radius tail.**
At a fixed `L ≥ 64`, only an eventual bound along the convergent family of
wired tori is assumed.  The conclusion concerns `componentRadiusTop` on the
full plane, including its value `⊤` on an infinite component. -/
theorem measure_componentRadiusTop_gt_le_of_tendsto_wired_of_eventual_arm_bound
    {ι : Type*} {l : Filter ι} [NeBot l]
    (n : ι → ℕ) [∀ i, NeZero (n i)]
    (B : ∀ i, Set (Vertex (n i)))
    [∀ i, Nonempty (PositiveBoundaryZeroWindingEnvironment (n i) (B i))]
    (μ : ProbabilityMeasure Environment)
    (hlim : Tendsto
      (fun i => positiveBoundaryFiniteVolumeProbabilityMeasure (n i) (B i)) l (𝓝 μ))
    (seed : Lattice) (hseed : OddFace seed) {L : ℝ} (hL : 64 ≤ L) (q : ℝ)
    (hbound : ∀ᶠ i in l,
      (∫ ω, (if AbsoluteCutArmTail seed (L / 8) 4 1
          (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
        ∂positiveBoundaryZeroWindingMeasure (n i) (B i)) ≤ q) :
    (μ : Measure Environment) {ω | ENNReal.ofReal L <
      componentRadiusTop (normalizedHeight ω) seed} ≤ ENNReal.ofReal q := by
  apply measure_componentRadiusTop_gt_le_of_tendsto_of_eventual_bound
    hlim seed hseed L (ENNReal.ofReal q)
  filter_upwards [hbound] with i hi
  have hr := (finiteVolume_radiusTail_le_wiredArmTail (n i) (B i) seed hL).trans hi
  have he := ENNReal.ofReal_le_ofReal hr
  rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  exact he

/-- Vanishing eventual-volume arm bounds at all sufficiently large radii
prove almost-sure finiteness of the actual full-plane component. -/
theorem ae_finiteComponent_of_tendsto_wired_of_eventual_vanishing_arm_bound
    {ι : Type*} {l : Filter ι} [NeBot l]
    (n : ι → ℕ) [∀ i, NeZero (n i)]
    (B : ∀ i, Set (Vertex (n i)))
    [∀ i, Nonempty (PositiveBoundaryZeroWindingEnvironment (n i) (B i))]
    (μ : ProbabilityMeasure Environment)
    (hlim : Tendsto
      (fun i => positiveBoundaryFiniteVolumeProbabilityMeasure (n i) (B i)) l (𝓝 μ))
    (seed : Lattice) (hseed : OddFace seed)
    (q : ℝ → ℝ) (hq : Tendsto (fun L => ENNReal.ofReal (q L)) atTop (𝓝 0))
    (hbound : ∀ᶠ L : ℝ in atTop, ∀ᶠ i in l,
      (∫ ω, (if AbsoluteCutArmTail seed (L / 8) 4 1
          (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
        ∂positiveBoundaryZeroWindingMeasure (n i) (B i)) ≤ q L) :
    ∀ᵐ ω ∂(μ : Measure Environment), FiniteComponentAt seed ω := by
  apply ae_finiteComponent_of_tendsto_of_eventually_eventual_vanishing_tail_bound
    hlim seed hseed (fun L => ENNReal.ofReal (q L)) hq
  filter_upwards [hbound, eventually_ge_atTop (64 : ℝ)] with L hL hL64
  filter_upwards [hL] with i hi
  have hr := (finiteVolume_radiusTail_le_wiredArmTail (n i) (B i) seed hL64).trans hi
  have he := ENNReal.ofReal_le_ofReal hr
  rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  exact he

/-- The exact paper constant, still conditional on the explicitly stated
finite-volume arm input.  This is `2 * (32 / L) ^ β`, not a mass- or
volume-dependent surrogate. -/
theorem measure_componentRadiusTop_gt_le_DKKLM_of_tendsto_wired_of_eventual_arm_bound
    {ι : Type*} {l : Filter ι} [NeBot l]
    (n : ι → ℕ) [∀ i, NeZero (n i)]
    (B : ∀ i, Set (Vertex (n i)))
    [∀ i, Nonempty (PositiveBoundaryZeroWindingEnvironment (n i) (B i))]
    (μ : ProbabilityMeasure Environment)
    (hlim : Tendsto
      (fun i => positiveBoundaryFiniteVolumeProbabilityMeasure (n i) (B i)) l (𝓝 μ))
    (seed : Lattice) (hseed : OddFace seed) {L : ℝ} (hL : 64 ≤ L) (β : ℝ)
    (hbound : ∀ᶠ i in l,
      (∫ ω, (if AbsoluteCutArmTail seed (L / 8) 4 1
          (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
        ∂positiveBoundaryZeroWindingMeasure (n i) (B i)) ≤ 2 * (32 / L) ^ β) :
    (μ : Measure Environment) {ω | ENNReal.ofReal L <
      componentRadiusTop (normalizedHeight ω) seed} ≤
        ENNReal.ofReal (2 * (32 / L) ^ β) :=
  measure_componentRadiusTop_gt_le_of_tendsto_wired_of_eventual_arm_bound
    n B μ hlim seed hseed hL (2 * (32 / L) ^ β) hbound

end
end SquareIce.TorusLimit
