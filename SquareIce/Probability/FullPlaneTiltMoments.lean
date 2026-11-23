/-
Tilt derivatives and raw coordinate moments of the actual full-plane walk.

The characteristic function below is integrated against the independent
rate-two Poisson clock and the Ionescu--Tulcea full-plane skeleton constructed
in `Probability/FullPlaneWalk`. Dominated differentiation takes place on that
product space, with integrable clock dominants `N` and `N^2`; it does not use a
finite-torus limit or a contraction-semigroup assertion.
-/
import SquareIce.Analysis.PathCalculus
import SquareIce.Probability.FullPlaneWalk
import Mathlib.Probability.ProbabilityMassFunction.Integrals

set_option maxHeartbeats 800000

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open SquareIce.Environment.Torus

/-- The exact phase-charged law of the Poisson clock and full-plane skeleton.
This is a characteristic function of the constructed walk by
`timeCharacteristic_eq_integral_timeDisplacementLaw` below. -/
noncomputable def timeCharacteristic (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (p : Fin 2 → ℝ) : ℂ :=
  ∫ q : ℕ × (ℕ → Choice),
    displacementPhase p (displacement start q.2 q.1)
      ∂jointClockSkeletonLaw ω start t ht

/-- The same characteristic function as an integral over the actual
continuous-time displacement law. -/
theorem timeCharacteristic_eq_integral_timeDisplacementLaw
    (ω : Environment) (start : Lattice) (t : ℝ) (ht : 0 ≤ t) (p : Fin 2 → ℝ) :
    timeCharacteristic ω start t ht p =
      ∫ z, displacementPhase p z ∂timeDisplacementLaw ω start t ht := by
  unfold timeCharacteristic timeDisplacementLaw
  rw [integral_map (measurable_subordinatedDisplacement start).aemeasurable
    (measurable_of_countable (displacementPhase p)).aestronglyMeasurable]

lemma integrable_displacementPhase_timeDisplacementLaw
    (ω : Environment) (start : Lattice) (t : ℝ) (ht : 0 ≤ t) (p : Fin 2 → ℝ) :
    Integrable (displacementPhase p) (timeDisplacementLaw ω start t ht) := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
  filter_upwards with z
  exact (norm_fourier _).le

/-- Poisson/environment-kernel expansion of the phase-charged full-plane walk. -/
theorem timeCharacteristic_eq_poisson_mixture
    (ω : Environment) (start : Lattice) (t : ℝ) (ht : 0 ≤ t) (p : Fin 2 → ℝ) :
    timeCharacteristic ω start t ht p =
      ∑' k : ℕ, rateTwoPoissonWeight t k •
        ∫ C, displacementPhase p (displacement start C k) ∂skeletonLaw ω start := by
  rw [timeCharacteristic_eq_integral_timeDisplacementLaw]
  exact integral_timeDisplacementLaw ω start t ht (displacementPhase p)
    (integrable_displacementPhase_timeDisplacementLaw ω start t ht p)

/-- First coordinate derivative of the exact clock/skeleton characteristic. -/
noncomputable def timePhaseFirst (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (p : Fin 2 → ℝ) (i : Fin 2) : ℂ :=
  ∫ q : ℕ × (ℕ → Choice),
    (displacementCoordinate i (displacement start q.2 q.1) : ℂ) * Complex.I *
      displacementPhase p (displacement start q.2 q.1)
      ∂jointClockSkeletonLaw ω start t ht

/-- Second coordinate derivative of the exact clock/skeleton characteristic. -/
noncomputable def timePhaseSecond (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (p : Fin 2 → ℝ) (i : Fin 2) : ℂ :=
  ∫ q : ℕ × (ℕ → Choice),
    ((displacementCoordinate i (displacement start q.2 q.1) : ℂ) * Complex.I) *
      ((displacementCoordinate i (displacement start q.2 q.1) : ℂ) * Complex.I) *
      displacementPhase p (displacement start q.2 q.1)
      ∂jointClockSkeletonLaw ω start t ht

lemma measurable_jointPhase (start : Lattice) (p : Fin 2 → ℝ) :
    Measurable (fun q : ℕ × (ℕ → Choice) =>
      displacementPhase p (displacement start q.2 q.1)) :=
  (measurable_of_countable (displacementPhase p)).comp
    (measurable_subordinatedDisplacement start)

lemma measurable_jointPhaseFirst (start : Lattice) (p : Fin 2 → ℝ) (i : Fin 2) :
    Measurable (fun q : ℕ × (ℕ → Choice) =>
      (displacementCoordinate i (displacement start q.2 q.1) : ℂ) * Complex.I *
        displacementPhase p (displacement start q.2 q.1)) :=
  (measurable_of_countable (fun z : Lattice =>
    (displacementCoordinate i z : ℂ) * Complex.I * displacementPhase p z)).comp
      (measurable_subordinatedDisplacement start)

lemma measurable_jointPhaseSecond (start : Lattice) (p : Fin 2 → ℝ) (i : Fin 2) :
    Measurable (fun q : ℕ × (ℕ → Choice) =>
      ((displacementCoordinate i (displacement start q.2 q.1) : ℂ) * Complex.I) *
        ((displacementCoordinate i (displacement start q.2 q.1) : ℂ) * Complex.I) *
        displacementPhase p (displacement start q.2 q.1)) :=
  (measurable_of_countable (fun z : Lattice =>
    ((displacementCoordinate i z : ℂ) * Complex.I) *
      ((displacementCoordinate i z : ℂ) * Complex.I) * displacementPhase p z)).comp
        (measurable_subordinatedDisplacement start)

lemma abs_subordinatedCoordinate_le (i : Fin 2) (start : Lattice)
    (q : ℕ × (ℕ → Choice)) :
    |(displacementCoordinate i (displacement start q.2 q.1) : ℝ)| ≤ (q.1 : ℝ) := by
  apply abs_le_of_sq_le_sq _ (Nat.cast_nonneg _)
  exact (sq_cast_displacementCoordinate_le_sqNorm i _).trans
    (sqNorm_subordinated_le start q)

lemma integrable_nat_clock (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun k : ℕ => (k : ℝ)) Po(clockRate t ht) := by
  rw [ProbabilityTheory.integrable_poissonMeasure_iff]
  apply (summable_nat_mul_rateTwoPoissonWeight t).congr
  intro k
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  simp only [rateTwoPoissonWeight, coe_clockRate]
  ring

lemma integrable_clock_fst (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun q : ℕ × (ℕ → Choice) => (q.1 : ℝ))
      (jointClockSkeletonLaw ω start t ht) := by
  rw [jointClockSkeletonLaw]
  exact (integrable_nat_clock t ht).comp_fst (skeletonLaw ω start)

lemma integrable_jointPhase (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (p : Fin 2 → ℝ) :
    Integrable (fun q : ℕ × (ℕ → Choice) =>
      displacementPhase p (displacement start q.2 q.1))
      (jointClockSkeletonLaw ω start t ht) := by
  apply Integrable.of_bound (measurable_jointPhase start p).aestronglyMeasurable 1
  filter_upwards with q
  exact (norm_fourier _).le

lemma integrable_jointPhaseFirst (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (p : Fin 2 → ℝ) (i : Fin 2) :
    Integrable (fun q : ℕ × (ℕ → Choice) =>
      (displacementCoordinate i (displacement start q.2 q.1) : ℂ) * Complex.I *
        displacementPhase p (displacement start q.2 q.1))
      (jointClockSkeletonLaw ω start t ht) := by
  refine (integrable_clock_fst ω start t ht).mono'
    (measurable_jointPhaseFirst start p i).aestronglyMeasurable ?_
  filter_upwards with q
  rw [norm_mul, norm_mul]
  have hp : ‖displacementPhase p (displacement start q.2 q.1)‖ = 1 := norm_fourier _
  rw [hp, mul_one, Complex.norm_intCast, Complex.norm_I, mul_one]
  exact abs_subordinatedCoordinate_le i start q

lemma integrable_jointPhaseSecond (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (p : Fin 2 → ℝ) (i : Fin 2) :
    Integrable (fun q : ℕ × (ℕ → Choice) =>
      ((displacementCoordinate i (displacement start q.2 q.1) : ℂ) * Complex.I) *
        ((displacementCoordinate i (displacement start q.2 q.1) : ℂ) * Complex.I) *
        displacementPhase p (displacement start q.2 q.1))
      (jointClockSkeletonLaw ω start t ht) := by
  have hdom : Integrable (fun q : ℕ × (ℕ → Choice) => (q.1 : ℝ) ^ 2)
      (jointClockSkeletonLaw ω start t ht) := by
    rw [jointClockSkeletonLaw]
    exact (integrable_nat_sq_clock t ht).comp_fst (skeletonLaw ω start)
  refine hdom.mono' (measurable_jointPhaseSecond start p i).aestronglyMeasurable ?_
  filter_upwards with q
  rw [norm_mul, norm_mul, norm_mul]
  have hp : ‖displacementPhase p (displacement start q.2 q.1)‖ = 1 := norm_fourier _
  rw [hp, mul_one, Complex.norm_intCast, Complex.norm_I, mul_one]
  have h := abs_subordinatedCoordinate_le i start q
  simpa only [pow_two, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

lemma hasDerivAt_timeCharacteristic_update (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (p : Fin 2 → ℝ) (i : Fin 2) (u : ℝ) :
    HasDerivAt (fun s : ℝ => timeCharacteristic ω start t ht (Function.update p i s))
      (timePhaseFirst ω start t ht (Function.update p i u) i) u := by
  let F : ℝ → (ℕ × (ℕ → Choice)) → ℂ := fun s q =>
    displacementPhase (Function.update p i s) (displacement start q.2 q.1)
  let F' : ℝ → (ℕ × (ℕ → Choice)) → ℂ := fun s q =>
    (displacementCoordinate i (displacement start q.2 q.1) : ℂ) * Complex.I *
      displacementPhase (Function.update p i s) (displacement start q.2 q.1)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := jointClockSkeletonLaw ω start t ht) (F := F) (F' := F')
    (bound := fun q : ℕ × (ℕ → Choice) => (q.1 : ℝ))
    (s := Set.univ) (x₀ := u) (isOpen_univ.mem_nhds (Set.mem_univ u))
  · specialize h (by
      filter_upwards with s
      exact (measurable_jointPhase start (Function.update p i s)).aestronglyMeasurable)
    specialize h (integrable_jointPhase ω start t ht (Function.update p i u))
    specialize h (integrable_jointPhaseFirst ω start t ht (Function.update p i u) i).1
    specialize h (by
      filter_upwards with q
      intro s _
      dsimp [F']
      rw [norm_mul, norm_mul]
      have hp : ‖displacementPhase (Function.update p i s)
          (displacement start q.2 q.1)‖ = 1 := norm_fourier _
      rw [hp, mul_one, Complex.norm_intCast, Complex.norm_I, mul_one]
      exact abs_subordinatedCoordinate_le i start q)
    specialize h (integrable_clock_fst ω start t ht)
    specialize h (by
      filter_upwards with q
      intro s _
      exact hasDerivAt_displacementPhase_update p i (displacement start q.2 q.1) s)
    exact h.2

lemma hasDerivAt_timePhaseFirst_update (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (p : Fin 2 → ℝ) (i : Fin 2) (u : ℝ) :
    HasDerivAt (fun s : ℝ => timePhaseFirst ω start t ht (Function.update p i s) i)
      (timePhaseSecond ω start t ht (Function.update p i u) i) u := by
  let F : ℝ → (ℕ × (ℕ → Choice)) → ℂ := fun s q =>
    (displacementCoordinate i (displacement start q.2 q.1) : ℂ) * Complex.I *
      displacementPhase (Function.update p i s) (displacement start q.2 q.1)
  let F' : ℝ → (ℕ × (ℕ → Choice)) → ℂ := fun s q =>
    ((displacementCoordinate i (displacement start q.2 q.1) : ℂ) * Complex.I) *
      ((displacementCoordinate i (displacement start q.2 q.1) : ℂ) * Complex.I) *
      displacementPhase (Function.update p i s) (displacement start q.2 q.1)
  have hdom : Integrable (fun q : ℕ × (ℕ → Choice) => (q.1 : ℝ) ^ 2)
      (jointClockSkeletonLaw ω start t ht) := by
    rw [jointClockSkeletonLaw]
    exact (integrable_nat_sq_clock t ht).comp_fst (skeletonLaw ω start)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := jointClockSkeletonLaw ω start t ht) (F := F) (F' := F')
    (bound := fun q : ℕ × (ℕ → Choice) => (q.1 : ℝ) ^ 2)
    (s := Set.univ) (x₀ := u) (isOpen_univ.mem_nhds (Set.mem_univ u))
  · specialize h (by
      filter_upwards with s
      exact (integrable_jointPhaseFirst ω start t ht (Function.update p i s) i).1)
    specialize h (integrable_jointPhaseFirst ω start t ht (Function.update p i u) i)
    specialize h (integrable_jointPhaseSecond ω start t ht (Function.update p i u) i).1
    specialize h (by
      filter_upwards with q
      intro s _
      dsimp [F']
      rw [norm_mul, norm_mul, norm_mul]
      have hp : ‖displacementPhase (Function.update p i s)
          (displacement start q.2 q.1)‖ = 1 := norm_fourier _
      rw [hp, mul_one, Complex.norm_intCast, Complex.norm_I, mul_one]
      have hle := abs_subordinatedCoordinate_le i start q
      simpa only [pow_two, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2)
    specialize h hdom
    specialize h (by
      filter_upwards with q
      intro s _
      have hd := hasDerivAt_displacementPhase_update p i (displacement start q.2 q.1) s
      have hc := hd.const_mul
        ((displacementCoordinate i (displacement start q.2 q.1) : ℂ) * Complex.I)
      simpa only [F, F', mul_assoc] using hc)
    exact h.2

lemma hasDerivAt_deriv_timeCharacteristic (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (p : Fin 2 → ℝ) (i : Fin 2) (u : ℝ) :
    HasDerivAt (deriv fun s : ℝ => timeCharacteristic ω start t ht (Function.update p i s))
      (timePhaseSecond ω start t ht (Function.update p i u) i) u := by
  apply (hasDerivAt_timePhaseFirst_update ω start t ht p i u).congr_of_eventuallyEq
  filter_upwards with s
  exact (hasDerivAt_timeCharacteristic_update ω start t ht p i s).deriv

/-- **Raw coordinate moment from the actual full-plane continuous-time
characteristic function.** The second tilt derivative at zero is the negative
complex image of the genuine squared integer displacement under
`timeDisplacementLaw`. -/
theorem neg_deriv_deriv_timeCharacteristic_zero
    (ω : Environment) (start : Lattice) (t : ℝ) (ht : 0 ≤ t) (i : Fin 2) :
    -deriv (deriv fun u : ℝ =>
      timeCharacteristic ω start t ht (Function.update 0 i u)) 0 =
      ∫ z, (((displacementCoordinate i z : ℝ) ^ 2 : ℝ) : ℂ)
        ∂timeDisplacementLaw ω start t ht := by
  have hd := hasDerivAt_deriv_timeCharacteristic ω start t ht (0 : Fin 2 → ℝ) i 0
  have hu : Function.update (0 : Fin 2 → ℝ) i 0 = 0 := by apply Function.update_eq_self
  have hd' := hd.deriv
  rw [hu] at hd'
  rw [hd']
  unfold timePhaseSecond timeDisplacementLaw
  rw [integral_map (measurable_subordinatedDisplacement start).aemeasurable]
  · rw [← MeasureTheory.integral_neg]
    apply integral_congr_ae
    filter_upwards with q
    push_cast
    ring_nf
    have hp : displacementPhase (0 : Fin 2 → ℝ) (displacement start q.2 q.1) = 1 := by
      exact displacementPhase_zero_vector _
    rw [hp, mul_one, Complex.I_sq]
    ring
  · exact (measurable_of_countable (fun z : Lattice =>
      (((displacementCoordinate i z : ℝ) ^ 2 : ℝ) : ℂ))).aestronglyMeasurable

/-- The first tilt derivative is `I` times the signed raw coordinate
displacement under the same constructed time law. -/
theorem deriv_timeCharacteristic_zero
    (ω : Environment) (start : Lattice) (t : ℝ) (ht : 0 ≤ t) (i : Fin 2) :
    deriv (fun u : ℝ => timeCharacteristic ω start t ht (Function.update 0 i u)) 0 =
      Complex.I * ∫ z, (displacementCoordinate i z : ℂ)
        ∂timeDisplacementLaw ω start t ht := by
  have hd := hasDerivAt_timeCharacteristic_update ω start t ht (0 : Fin 2 → ℝ) i 0
  have hu : Function.update (0 : Fin 2 → ℝ) i 0 = 0 := by apply Function.update_eq_self
  have hd' := hd.deriv
  rw [hu] at hd'
  rw [hd']
  unfold timePhaseFirst timeDisplacementLaw
  rw [integral_map (measurable_subordinatedDisplacement start).aemeasurable
    (measurable_of_countable (fun z : Lattice => (displacementCoordinate i z : ℂ))
      |>.aestronglyMeasurable)]
  rw [← MeasureTheory.integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  have hp : displacementPhase (0 : Fin 2 → ℝ) (displacement start q.2 q.1) = 1 :=
    displacementPhase_zero_vector _
  rw [hp, mul_one]
  ring

lemma integrable_coordinateSq_timeDisplacementLaw
    (ω : Environment) (start : Lattice) (t : ℝ) (ht : 0 ≤ t) (i : Fin 2) :
    Integrable (fun z : Lattice => (((displacementCoordinate i z : ℝ) ^ 2 : ℝ) : ℂ))
      (timeDisplacementLaw ω start t ht) := by
  have hreal : Integrable (fun z : Lattice => (displacementCoordinate i z : ℝ) ^ 2)
      (timeDisplacementLaw ω start t ht) := by
    refine (integrable_sqNorm_timeDisplacementLaw ω start t ht).mono'
      (measurable_of_countable _).aestronglyMeasurable ?_
    filter_upwards with z
    simpa only [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sqNorm_nonneg _)] using
      sq_cast_displacementCoordinate_le_sqNorm i z
  exact hreal.ofReal

/-- Summing the two coordinate Hessians gives the actual raw Euclidean second
moment. The right side is the complex image of the real integral already
bounded by `(2*t)^2 + 2*t` in `FullPlaneWalk.quenched_sqNorm_le`. -/
theorem sum_neg_deriv_deriv_timeCharacteristic_zero
    (ω : Environment) (start : Lattice) (t : ℝ) (ht : 0 ≤ t) :
    (∑ i : Fin 2, -deriv (deriv fun u : ℝ =>
      timeCharacteristic ω start t ht (Function.update 0 i u)) 0) =
      ((∫ z, sqNorm z ∂timeDisplacementLaw ω start t ht : ℝ) : ℂ) := by
  let g : Fin 2 → Lattice → ℂ := fun i z =>
    (((displacementCoordinate i z : ℝ) ^ 2 : ℝ) : ℂ)
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      Integrable (g i) (timeDisplacementLaw ω start t ht) := by
    intro i _
    exact integrable_coordinateSq_timeDisplacementLaw ω start t ht i
  calc
    (∑ i : Fin 2, -deriv (deriv fun u : ℝ =>
        timeCharacteristic ω start t ht (Function.update 0 i u)) 0) =
        ∑ i : Fin 2, ∫ z, g i z ∂timeDisplacementLaw ω start t ht := by
      apply Finset.sum_congr rfl
      intro i _
      exact neg_deriv_deriv_timeCharacteristic_zero ω start t ht i
    _ = ∫ z, ∑ i : Fin 2, g i z ∂timeDisplacementLaw ω start t ht :=
      (MeasureTheory.integral_finsetSum Finset.univ hg).symm
    _ = ∫ z, ((sqNorm z : ℝ) : ℂ) ∂timeDisplacementLaw ω start t ht := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [g, sqNorm, Fin.sum_univ_two, displacementCoordinate_zero,
        displacementCoordinate_one]
      push_cast
      rfl
    _ = ((∫ z, sqNorm z ∂timeDisplacementLaw ω start t ht : ℝ) : ℂ) :=
      integral_ofReal

end
end SquareIce.FullPlaneWalk

#print axioms SquareIce.FullPlaneWalk.timeCharacteristic_eq_integral_timeDisplacementLaw
#print axioms SquareIce.FullPlaneWalk.timeCharacteristic_eq_poisson_mixture
#print axioms SquareIce.FullPlaneWalk.hasDerivAt_timeCharacteristic_update
#print axioms SquareIce.FullPlaneWalk.hasDerivAt_timePhaseFirst_update
#print axioms SquareIce.FullPlaneWalk.neg_deriv_deriv_timeCharacteristic_zero
#print axioms SquareIce.FullPlaneWalk.deriv_timeCharacteristic_zero
#print axioms SquareIce.FullPlaneWalk.sum_neg_deriv_deriv_timeCharacteristic_zero
