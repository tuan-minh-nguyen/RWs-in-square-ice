import SquareIce.Probability.ClockSubordinatedContinuousDrift
import SquareIce.Probability.WhittCorrectedBrownianApplication

/-!
# Strong `J₁` measurability of the actual corrected Whitt path

The accelerated continuous corrected path is identified with a measurable
clock-subordinated holding sequence plus its fixed continuous compensator.
Thus the finite-arrival theorem applies to the actual path, not merely to a
finite-knot approximation.  The corrector must be measurable; the compensator
must be continuous and acceleration must be positive.  No convergence,
vanishing-corrector or global second-countability assumption is made.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.FullPlaneWalk.WhittCorrectedContinuousJump
open RealizedTrajectory RealizedTrajectory.Canonical

/-- The centered, normalized corrected holding value after `n` arrivals. -/
noncomputable def normalizedCorrectedHoldingValue
    (u : Environment → WithLp 2 (ℝ × ℝ)) (a : ℝ) (ω : Environment) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) (n : ℕ) : WithLp 2 (ℝ × ℝ) :=
  a⁻¹ • (continuousCorrectedVectorState u ω start z.2 n -
    u (environmentSeen ω start z.2 0))

/-- The normalized continuous compensator on a bounded accelerated horizon. -/
noncomputable def normalizedContinuousCompensator (U : ℝ≥0)
    (H : ℝ → WithLp 2 (ℝ × ℝ)) (T a : ℝ) : Horizon U → WithLp 2 (ℝ × ℝ) :=
  fun t => a⁻¹ • H (T * t.1)

/-- Continuity of the physical compensator is retained after acceleration and
spatial normalization. -/
theorem continuous_normalizedContinuousCompensator (U : ℝ≥0)
    {H : ℝ → WithLp 2 (ℝ × ℝ)} (hH : Continuous H) (T a : ℝ) :
    Continuous (normalizedContinuousCompensator U H T a) := by
  exact (continuous_const_smul a⁻¹).comp
    (hH.comp (continuous_const.mul continuous_subtype_val))

/-- Measurable corrector fields make every actual corrected holding value
measurable on the clock/skeleton product. -/
theorem measurable_normalizedCorrectedHoldingValue
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (a : ℝ) (ω : Environment) (start : Lattice) (n : ℕ) :
    Measurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      normalizedCorrectedHoldingValue u a ω start z n) := by
  have hd : Measurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      displacement start z.2 n) := (measurable_displacement start n).comp measurable_snd
  have he : Measurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      SquareIce.euclideanEmbed (displacement start z.2 n)) :=
    (measurable_of_countable SquareIce.euclideanEmbed).comp hd
  have hun : Measurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      u (environmentSeen ω start z.2 n)) :=
    hu.comp ((measurable_environmentSeen ω start n).comp measurable_snd)
  have hu0 : Measurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      u (environmentSeen ω start z.2 0)) :=
    hu.comp ((measurable_environmentSeen ω start 0).comp measurable_snd)
  exact (continuous_const_smul a⁻¹).measurable.comp ((he.add hun).sub hu0)

/-- Exact decomposition of the actual bounded corrected path into its
measurable arrival skeleton and continuous compensator. -/
theorem normalizedAcceleratedCorrectedBoundedPath_eq_scaledSubordinatedPathWithDrift
    (U : ℝ≥0) (u : Environment → WithLp 2 (ℝ × ℝ))
    (H : ℝ → WithLp 2 (ℝ × ℝ)) {T : ℝ} (hT : 0 < T) (a : ℝ)
    {Hcont : Continuous H} (ω : Environment) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    let Tnn : ℝ≥0 := ⟨T, hT.le⟩
    normalizedAcceleratedCorrectedBoundedPath U u H hT a (Hcont := Hcont) ω start z =
      scaledSubordinatedPathWithDrift U Tnn hT
        (normalizedCorrectedHoldingValue u a ω start)
        (normalizedContinuousCompensator U H T a)
        (continuous_normalizedContinuousCompensator U Hcont T a) z := by
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  have hpoint := scaledSubordinatedPathWithDrift_apply U Tnn hT
    (normalizedCorrectedHoldingValue u a ω start)
    (normalizedContinuousCompensator U H T a)
    (continuous_normalizedContinuousCompensator U Hcont T a) z
  have hTnn : (Tnn : ℝ) = T := rfl
  rw [hTnn] at hpoint
  apply Subtype.ext
  funext t
  specialize hpoint t
  change a⁻¹ • continuousCorrectedVectorPath u H (realizedJumpClock z.1) ω start z.2
      (T * t.1) = _
  rw [hpoint]
  simp only [continuousCorrectedVectorPath, normalizedCorrectedHoldingValue,
    normalizedContinuousCompensator, smul_add, smul_sub]

/-- **Strong `J₁` measurability of the actual normalized accelerated corrected
bounded path.**  This includes the continuous compensator between arrivals,
terminal arrivals, the realized-clock fallback and the zero horizon. -/
theorem stronglyMeasurable_normalizedAcceleratedCorrectedBoundedPath
    (U : ℝ≥0) {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (H : ℝ → WithLp 2 (ℝ × ℝ)) {T : ℝ} (hT : 0 < T) (a : ℝ)
    {Hcont : Continuous H} (ω : Environment) (start : Lattice) :
    StronglyMeasurable (normalizedAcceleratedCorrectedBoundedPath U u H hT a
      (Hcont := Hcont) ω start) := by
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  let V := normalizedCorrectedHoldingValue u a ω start
  let g := normalizedContinuousCompensator U H T a
  let hg := continuous_normalizedContinuousCompensator U Hcont T a
  have hV : ∀ n, Measurable (fun z => V z n) := fun n =>
    measurable_normalizedCorrectedHoldingValue hu a ω start n
  have hsm := stronglyMeasurable_scaledSubordinatedPathWithDrift U Tnn hT V hV g hg
  rw [show normalizedAcceleratedCorrectedBoundedPath U u H hT a
      (Hcont := Hcont) ω start = scaledSubordinatedPathWithDrift U Tnn hT V g hg by
    funext z
    exact normalizedAcceleratedCorrectedBoundedPath_eq_scaledSubordinatedPathWithDrift
      U u H hT a ω start z]
  exact hsm

/-- The almost-everywhere strong measurability premise required by the strong
corrector-removal theorem, for the actual quenched law. -/
theorem aestronglyMeasurable_normalizedAcceleratedCorrectedBoundedPath
    (U : ℝ≥0) {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (H : ℝ → WithLp 2 (ℝ × ℝ)) {T : ℝ} (hT : 0 < T) (a : ℝ)
    {Hcont : Continuous H} (ω : Environment) (start : Lattice) :
    AEStronglyMeasurable (normalizedAcceleratedCorrectedBoundedPath U u H hT a
      (Hcont := Hcont) ω start) (independentQuenchedLaw ω start) :=
  (stronglyMeasurable_normalizedAcceleratedCorrectedBoundedPath
    U hu H hT a ω start).aestronglyMeasurable

/-- A concrete actual-path client with a nonzero continuous compensator. -/
theorem stronglyMeasurable_concreteNonzeroCompensatorPath (ω : Environment) :
    StronglyMeasurable (normalizedAcceleratedCorrectedBoundedPath 1
      (fun _ => (0 : WithLp 2 (ℝ × ℝ)))
      (fun t => t • (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))))
      (by norm_num : (0 : ℝ) < 1) 1
      (Hcont := by fun_prop) ω 0) := by
  apply stronglyMeasurable_normalizedAcceleratedCorrectedBoundedPath
  exact measurable_const

/-- The concrete client's compensator is genuinely nonzero at time one. -/
theorem concreteNonzeroCompensator_at_one :
    normalizedContinuousCompensator 1 (fun t => t • (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))) 1 1
      ⟨1, by norm_num, by norm_num⟩ ≠ 0 := by
  intro h
  have h' := congrArg (fun v : WithLp 2 (ℝ × ℝ) => (WithLp.ofLp v).1) h
  norm_num [normalizedContinuousCompensator] at h'

end
end SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
