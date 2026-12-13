import SquareIce.Probability.J1.Annealing
import SquareIce.Probability.Martingale.ContinuousCorrectedNaturalFiltration

/-!
# Evaluation measurability of the literal scaled square-ice paths

This module proves the ambient measurable structure available before the
bounded-horizon `J₁` Borel problem is solved. The realized-clock fallback is
included, so no almost-everywhere restriction is needed. The results concern
ordinary coordinates and the product sigma-algebra on trajectories, not the
`J₁`-valued strong measurability premise used by quenched-to-annealed mixing.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology ProbabilityTheory BoundedContinuousFunction

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

/-- At a nonnegative deterministic real time, the actual continuous state is
the skeleton evaluated at the measurable realized-clock count, including the
regular-clock fallback. -/
lemma quenchedContinuousPath_eq_walkState_realizedCount_of_nonneg
    (start : Lattice) (z : RateTwoClockSpace × (ℕ → Choice))
    {s : ℝ} (hs : 0 ≤ s) :
    quenchedContinuousPath start z s =
      walkState start z.2 (ClockBridge.realizedCount z.1 (Real.toNNReal s)) := by
  rw [quenchedContinuousPath, ClockBridge.realizedCount, Real.coe_toNNReal s hs]

/-- Every nonnegative deterministic evaluation of the actual continuous path
is measurable on the whole clock-times-skeleton space. -/
theorem measurable_quenchedContinuousPath_of_nonneg
    (start : Lattice) {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      quenchedContinuousPath start z s) := by
  have hcount : Measurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      ClockBridge.realizedCount z.1 (Real.toNNReal s)) :=
    (measurable_realizedCount (Real.toNNReal s)).comp measurable_fst
  have hpair : Measurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      (z.2, ClockBridge.realizedCount z.1 (Real.toNNReal s))) :=
    measurable_snd.prodMk hcount
  have heval : Measurable (fun q : (ℕ → Choice) × ℕ =>
      walkState start q.1 q.2) := by
    apply measurable_from_prod_countable_left
    intro n
    exact measurable_walkState start n
  rw [show (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      quenchedContinuousPath start z s) =
    (fun q : (ℕ → Choice) × ℕ => walkState start q.1 q.2) ∘
      (fun z => (z.2, ClockBridge.realizedCount z.1 (Real.toNNReal s))) by
    funext z
    exact quenchedContinuousPath_eq_walkState_realizedCount_of_nonneg start z hs]
  exact heval.comp hpair

/-- Every coordinate of the literal bounded-horizon scaled path is
measurable, uniformly in its fixed horizon, acceleration, scale and start. -/
theorem measurable_scaledSquareIcePath_apply
    (U T : ℝ≥0) (a : ℝ) (start : Lattice) (t : Horizon U) :
    Measurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      scaledSquareIcePath U T a start z t) := by
  by_cases hT : T = 0
  · subst T
    simp only [scaledSquareIcePath_apply_zero]
    exact measurable_const
  · have ht : 0 ≤ (T : ℝ) * t.1 := mul_nonneg T.2 t.2.1
    have hstate := measurable_quenchedContinuousPath_of_nonneg start ht
    have heuclidean : Measurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
        SquareIce.euclideanEmbed (quenchedContinuousPath start z ((T : ℝ) * t.1))) :=
      (measurable_of_countable SquareIce.euclideanEmbed).comp hstate
    simpa only [scaledSquareIcePath_apply_of_ne_zero hT, Function.comp_def] using
      (continuous_const_smul a⁻¹).measurable.comp heuclidean

/-- Coordinates are strongly measurable in the ordinary Euclidean topology.
This is not an assertion about the `J₁` path-valued map. -/
theorem stronglyMeasurable_scaledSquareIcePath_apply
    (U T : ℝ≥0) (a : ℝ) (start : Lattice) (t : Horizon U) :
    StronglyMeasurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      scaledSquareIcePath U T a start z t) :=
  (measurable_scaledSquareIcePath_apply U T a start t).stronglyMeasurable

/-- The underlying trajectory obtained by forgetting the càdlàg witness. -/
def scaledSquareIceProductTrajectory
    (U T : ℝ≥0) (a : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) : Horizon U → WithLp 2 (ℝ × ℝ) :=
  fun t => scaledSquareIcePath U T a start z t

@[simp] lemma scaledSquareIceProductTrajectory_apply
    (U T : ℝ≥0) (a : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) (t : Horizon U) :
    scaledSquareIceProductTrajectory U T a start z t =
      scaledSquareIcePath U T a start z t := rfl

/-- The complete scaled trajectory is measurable for the product
sigma-algebra on all time coordinates. Its codomain here is deliberately
not `CadlagInterval`: no `J₁` Borel identification is being assumed. -/
theorem measurable_scaledSquareIceProductTrajectory
    (U T : ℝ≥0) (a : ℝ) (start : Lattice) :
    Measurable (scaledSquareIceProductTrajectory U T a start) := by
  exact measurable_pi_lambda _ (measurable_scaledSquareIcePath_apply U T a start)

end
end SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume

noncomputable section

/-- A vector of evaluations of the literal scaled path at a supplied finite
time family. -/
def scaledSquareIceEvaluation {ι : Type*} (U T : ℝ≥0) (t : ι → Horizon U)
    (a : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) : ι → WithLp 2 (ℝ × ℝ) :=
  fun i => scaledSquareIcePath U T a start z (t i)

@[simp] lemma scaledSquareIceEvaluation_apply {ι : Type*} (U T : ℝ≥0)
    (t : ι → Horizon U) (a : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) (i : ι) :
    scaledSquareIceEvaluation U T t a start z i =
      scaledSquareIcePath U T a start z (t i) := rfl

/-- Every explicitly indexed evaluation vector is measurable. -/
theorem measurable_scaledSquareIceEvaluation {ι : Type*} (U T : ℝ≥0)
    (t : ι → Horizon U) (a : ℝ) (start : Lattice) :
    Measurable (scaledSquareIceEvaluation U T t a start) := by
  exact measurable_pi_lambda _ (fun i =>
    measurable_scaledSquareIcePath_apply U T a start (t i))

/-- The exact environment-mixture formula holds without any `J₁`
measurability premise for bounded continuous tests of a finite evaluation
vector. These finite-dimensional statistics are not artificially identified
with continuous functionals for the Skorokhod topology. -/
theorem integral_annealed_scaledEvaluation_test {ι : Type*} [Fintype ι]
    (D : StationaryModel) (sbar : ℝ → ℝ) (U T : ℝ≥0) (t : ι → Horizon U)
    (f : (ι → WithLp 2 (ℝ × ℝ)) →ᵇ ℝ) :
    (∫ z, f (scaledSquareIceEvaluation U T t (paperSpatialScale sbar T) 0
        (dropAnnealedEnvironment z)) ∂independentAnnealedLaw D 0) =
      ∫ ω, ∫ z, f (scaledSquareIceEvaluation U T t
        (paperSpatialScale sbar T) 0 z) ∂independentQuenchedLaw ω 0 ∂D.π := by
  let Φ : RateTwoClockSpace × (ℕ → Choice) → ℝ := fun z =>
    f (scaledSquareIceEvaluation U T t (paperSpatialScale sbar T) 0 z)
  have hΦ : StronglyMeasurable Φ :=
    f.continuous.stronglyMeasurable.comp_measurable
      (measurable_scaledSquareIceEvaluation U T t (paperSpatialScale sbar T) 0)
  have hInt (μ : Measure (RateTwoClockSpace × (ℕ → Choice)))
      [IsFiniteMeasure μ] : Integrable Φ μ :=
    Integrable.of_bound hΦ.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun z => f.norm_coe_le_norm _)
  change (∫ z, Φ (dropAnnealedEnvironment z) ∂independentAnnealedLaw D 0) = _
  rw [← integral_map measurable_dropAnnealedEnvironment.aemeasurable
    hΦ.aestronglyMeasurable]
  rw [map_dropAnnealedEnvironment_independentAnnealedLaw]
  rw [Measure.comp_eq_comp_const_apply]
  rw [Kernel.integral_comp (hInt _)]
  simp only [Kernel.const_apply, quenchedClockSkeletonKernel_apply, Φ]

end
end SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume

noncomputable section

/-- At acceleration parameter zero, the literal `J₁`-valued map is the
constant zero path and hence is strongly measurable without any extra
functional-space identification. -/
theorem stronglyMeasurable_scaledSquareIcePath_time_zero
    (U : ℝ≥0) (a : ℝ) (start : Lattice) :
    StronglyMeasurable (scaledSquareIcePath U 0 a start) := by
  have hpath : scaledSquareIcePath U 0 a start = fun _ =>
      CadlagInterval.ofContinuous U (fun _ => 0) continuous_const := by
    funext z
    simp [scaledSquareIcePath]
  rw [hpath]
  exact stronglyMeasurable_const

/-- On a zero horizon, every literal scaled path is also constant in the
clock/skeleton variable: its only coordinate is time zero, whose state is the
starting vertex. This proves the `U = 0` case of the pathwise premise for
every acceleration parameter. -/
theorem stronglyMeasurable_scaledSquareIcePath_horizon_zero
    (T : ℝ≥0) (a : ℝ) (start : Lattice) :
    StronglyMeasurable (scaledSquareIcePath 0 T a start) := by
  by_cases hT : T = 0
  · subst T
    exact stronglyMeasurable_scaledSquareIcePath_time_zero 0 a start
  · let x : CadlagInterval 0 (WithLp 2 (ℝ × ℝ)) :=
      CadlagInterval.ofContinuous 0
        (fun _ => a⁻¹ • SquareIce.euclideanEmbed start) continuous_const
    have hpath : scaledSquareIcePath 0 T a start = fun _ => x := by
      funext z
      apply Subtype.ext
      funext t
      have ht : t.1 = 0 := le_antisymm (by simpa using t.2.2) t.2.1
      change scaledSquareIcePath 0 T a start z t =
        a⁻¹ • SquareIce.euclideanEmbed start
      rw [scaledSquareIcePath_apply_of_ne_zero hT, ht, mul_zero,
        quenchedContinuousPath_zero]
    rw [hpath]
    exact stronglyMeasurable_const

end
end SquareIce.FullPlaneWalk.QuenchedJ1
